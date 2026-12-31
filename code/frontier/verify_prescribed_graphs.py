"""Whole-graph tests of the three thresholds, including the common per-layer transport."""
from collections import Counter
from itertools import combinations
from math import comb
import networkx as nx
from flint import fmpz_mat
from prescribed_thresholds import ORDER,pair,transport,first_term
from deletion_core import evaluator,undigits

def polynomial_engine(G,base):
    n,E=G
    fs=[evaluator(n,E,w,base,75000) for w in 'MI']
    full=(1<<n)-1
    def query(u):
        left=full^sum(1<<i for i in u)
        loc={i:r for r,i in enumerate(i for i in range(n) if i not in u)}
        A=fmpz_mat(len(loc),len(loc))
        for a,b in E:
            if a not in u and b not in u:A[loc[a],loc[b]]=A[loc[b],loc[a]]=1
        return (undigits(fs[0](left),base),undigits(fs[1](left),base),tuple(reversed(tuple(map(int,A.charpoly())))))
    query.clear=lambda:[f.cache_clear() for f in fs]
    return query

def lead(a,b):
    d=a.copy()
    d.subtract(b)
    shift=1+sum(abs(c)*sum(abs(x) for x in t)**2 for t,c in d.items() if c)
    bits=shift.bit_length()+1
    def val(t):
        x=0
        for i in reversed(t):x=(x<<bits)+i
        return x
    y=sum(c*val(t)**2 for t,c in d.items() if c)
    assert y
    e=((y&-y).bit_length()-1)//bits
    v=(y>>(bits*e))% (1<<bits)
    if v>(1<<(bits-1)):v-=1<<bits
    return e,v

def check(limits,host):
    A,B=pair(*limits,host=host)
    n=A[0]
    if host=='point':
        assert n==11+sum(x*y for x,y in zip((15,8,14),limits))
        for G in (A,B):
            T=nx.Graph(G[1])
            assert nx.is_biconnected(T) and max(dict(T.degree()).values())==3
    base=1<<(1+max(n,len(A[1])))
    f,g=polynomial_engine(A,base),polynomial_engine(B,base)
    gaps={}
    for j in range(max(limits)+1):
        targets=[i for i,v in enumerate(limits) if v==j]
        counts={i:(Counter(),Counter()) for i in targets}
        for u in combinations(range(n),j):
            u=frozenset(u)
            v=transport(*limits,u)
            assert transport(*limits,v)==u and len(v)==len(u)
            p,q=f(u),g(v)
            assert all(p[i]==q[i] for i,l in enumerate(limits) if l>j)
            for i in targets:
                counts[i][0][p[i]]+=1
                counts[i][1][q[i]]+=1
        for i in targets:
            a,b=counts[i]
            assert sum(a.values())==comb(n,j) and a!=b
            gaps[ORDER[i]]=lead(a,b)
            assert gaps[ORDER[i]]==first_term(ORDER[i],*limits),(limits,host,gaps)
    f.clear();g.clear()
    print('PASS direct',limits,host,'order',n,'(degree, coefficient)',gaps,flush=True)
if __name__=='__main__':
    for limits in [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,1),(2,0,1),(0,1,2),(1,2,0),(0,3,1),(1,2,1),(2,1,2)]:
        check(limits,'point')
    check((1,1,1),'split')
    check((1,2,1),'triangle')
