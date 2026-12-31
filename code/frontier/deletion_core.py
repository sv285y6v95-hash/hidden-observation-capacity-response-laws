"""Exact vertex recurrences for simple graphs."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from math import comb

S9 = ((0,1),(0,2),(1,5),(2,3),(3,4),(5,6),(5,8),(6,7))
S11 = ((0,6),(0,10),(1,0),(1,2),(2,3),(3,4),(3,5),(6,7),(7,8),(8,9))
SEEDS = {9:(S9,6,0),11:(S11,6,2)}
CAP = (((0,4),(0,5),(1,3),(1,4),(2,3),(2,4)),0,3)
CUBIC = (((0,4),(0,5),(1,5),(1,7),(1,9),(2,6),(2,7),(2,8),(3,6),(3,8),(3,9),(4,8),(4,9),(6,7)),0,5)
ROTOR = (((0,6),(0,9),(0,10),(1,6),(1,9),(2,7),(2,9),(2,11),(3,7),(3,11),(4,8),(4,10),(4,11),(5,8),(5,10)),1,3)
HOSTS = {'point':(1,()),'edge':(2,((0,1),)), 'triangle':(3,((0,1),(1,2),(2,0))),
         'isolates':(3,((0,1),)), 'square':(4,((0,1),(1,2),(2,3),(3,0))),
         'split':(4,((1,2),(2,3),(3,1)))}

def adjacency(n, edges):
    a = [0]*n
    for i,j in edges:
        assert i!=j and not (a[i]>>j & 1)
        a[i] |= 1<<j
        a[j] |= 1<<i
    return tuple(a)

def allbits(m):
    while m:
        u = m&-m
        yield u
        m ^= u

def evaluator(n, edges, kind, z, capacity=160000):
    """Value on an induced subgraph specified by its remaining vertices."""
    a = adjacency(n, edges)
    assert kind in ('M','I')
    @lru_cache(capacity)
    def f(m):
        if not m: return 1
        v=m&-m
        # Factor disconnected induced subgraphs before branching.
        if m.bit_count() >= 5:
            todo=seen=v
            while todo:
                b=todo&-todo
                hit=a[b.bit_length()-1]&m&~seen
                seen|=hit
                todo=(todo^b)|hit
            if seen!=m:
                return f(seen)*f(m^seen)
        rest=m^v
        h=rest&a[v.bit_length()-1]
        if kind=='I': return f(rest)+z*f(rest^h)
        return f(rest)+z*sum(f(rest^u) for u in allbits(h))
    return f

def maskdeck(n,j):
    return (sum(1<<i for i in subset) for subset in combinations(range(n),j))

def coalesce(n,edges,h,host):
    v,e=HOSTS[host] if isinstance(host,str) else host
    a=[h]+list(range(n,n+v-1))
    return n+v-1,tuple(edges)+tuple((a[i],a[j]) for i,j in e)

def joint_decks(G,k,kinds='MI',base=None,capacity=160000):
    """A base greater than 2^max(n,m) encodes every coefficient without carries."""
    n,e=G
    if base is None: base=1<<(1+max(n,len(e)))
    fs=[evaluator(n,e,w,base,capacity) for w in kinds]
    full=(1<<n)-1
    for j in range(k+1):
        deck=Counter(tuple(f(full^u) for f in fs) for u in maskdeck(n,j))
        assert sum(deck.values())==comb(n,j)
        yield deck
    for f in fs: f.cache_clear()

def marginal(deck,i):
    m=Counter()
    for t,c in deck.items(): m[t[i]]+=c
    return m

def moment(deck,i):
    return sum(c*t[i]**2 for t,c in deck.items())

def undigits(v,b):
    assert v>=0
    out=[]
    while v:
        v,u=divmod(v,b)
        out.append(u)
    return tuple(out or [0])

def at(v,b,z):
    return sum(c*z**i for i,c in enumerate(undigits(v,b)))

def tree_pair(k,seed=9):
    E,l,r=SEEDS[seed]
    A=adjacency(seed,E)
    def root_at(v,p=-1):
        return tuple(root_at(i,v) for i in range(seed) if i!=p and (A[v]>>i)&1)
    def rec(j):
        if j==1: return root_at(l),root_at(r)
        a,b=rec(j//2)
        c,d=rec(j-j//2)
        return ((a,c),(b,d)), ((a,d),(b,c))
    def graph(t):
        out=[]
        def visit(branch,v):
            for b in branch:
                w=1+len(out)
                out.append((v,w))
                visit(b,w)
        visit(t,0)
        n=len(out)+1
        assert max(map(int.bit_count,adjacency(n,out)))<=3
        return n,tuple(out)
    return tuple(graph(T) for T in rec(k))

def cap_tables(cap,kind,z):
    edges,r,s=cap
    n=1+max(max(t) for t in edges)
    f=evaluator(n,edges,kind,z)
    def entry(deleted,forced):
        if kind=='M' and deleted&forced: return 0
        return f(((1<<n)-1)^(deleted|forced))
    def one(u):
        return tuple(entry(u,w) for w in (0,1<<s,1<<r,(1<<s)|(1<<r)))
    return one(0),[one(1<<i) for i in range(n)]

def twice_H(cards):
    return tuple(sum((v[1]-v[2])*(v[i]+v[j]) for v in cards)
                 for i,j in ((0,0),(1,2),(3,3)))

C8=(((0,3),(0,4),(0,7),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7)),4,5)
