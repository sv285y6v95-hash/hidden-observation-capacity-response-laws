"""Learning a graph from a list of noisy scalar observations at a controlled root.

This is a small reference implementation. K is the largest candidate mask size.
The library of masks and graphs up to K is built from estimated singleton marks.
The inverse receives neither the graph, the marks nor any of the actual masks.
"""
from fractions import Fraction as Q
from bisect import bisect_left
from itertools import combinations
from math import comb,prod,exp,log,ceil
from random import Random
from functools import cache
from collections import Counter

def possible(S):
    return tuple(combinations(S,2))

def scalar(S,E,w):
    # Hard-core vacancy at a unit root joined to every sampled vertex.
    val=Q(1)
    for k in range(1,len(S)+1):
        for T in combinations(S,k):
            if all(e not in E for e in possible(T)):
                val+=prod(w[v] for v in T)
    return val/(1+val)

def design(n,K):
    M=n**(4*K+12)
    return M,Q(1,64*(1+3**K)**2*(4*M)**K)

def encode(n,K,E,rng,runs):
    M,eps=design(n,K)
    w=tuple(1+Q(rng.randrange(1,M+1),4*M) for _ in range(n))
    def observation(S):
        signal=scalar(S,E,w)
        sign=rng.choice((-1,1))
        return signal+sign*eps
    masks=[tuple(i for i in range(n) if not rng.randrange(n)) for _ in range(runs)]
    return [observation(S) for S in masks],w,masks

def recover(n,K,samples):
    M,eps=design(n,K)
    labels=sorted({1+Q(round(4*M*(x/(1-x)-2)),4*M)
               for x in samples if Q(5,8)<x<Q(7,10)})
    if len(labels)!=n:
        raise ValueError('Singletons missing, or a numerical collision occurred.')
    table=[]
    for j in range(2,min(K,n)+1):
        for S in combinations(range(n),j):
            pairs=possible(S)
            for code in range(1<<len(pairs)):
                E=frozenset(x for j,x in enumerate(pairs) if code>>j&1)
                table.append((scalar(S,E,labels),S,E))
    table.sort(key=lambda x:x[0])
    col=[x[0] for x in table]
    if any(y-x<=2*eps for x,y in zip(col,col[1:])):
        raise ArithmeticError('A candidate collision occurred.')
    seen={}
    for y in samples:
        i=bisect_left(col,y-eps)
        if i>=len(col) or col[i]>y+eps: continue
        _,s,e=table[i]
        for u in possible(s):
            if seen.setdefault(u,u in e)!=(u in e):
                raise ArithmeticError('Inconsistent decoded sample.')
    return tuple(labels),seen

def success(n,K,E,runs,seed):
    y,t,masks=encode(n,K,E,Random(seed),runs)
    tags,decoded=recover(n,K,y)
    assert tuple(sorted(t))==tags
    def ordered(e):
        return tuple(sorted(tags.index(t[u]) for u in e))
    observed={ordered(e):(e in E) for S in masks if len(S)<=K for e in possible(S)}
    assert observed==decoded
    return len(decoded)

def coupon(n,runs):
    """Exact expectation of 2^(-number of unobserved pairs) by expansion in subgraphs."""
    pairs=possible(range(n))
    coeff=Counter()
    for code in range(1<<len(pairs)):
        E={e for i,e in enumerate(pairs) if code>>i&1}
        mass=sum((n-1)**(n-k) for k in range(n+1) for T in combinations(range(n),k)
                 if all(e not in E for e in possible(T)))
        coeff[mass]+=Q(-1,2)**len(E)
    return sum(x*Q(m,n**n)**runs for m,x in coeff.items())

def oracle(n,runs):
    """Independent dynamic program over covered edge sets, for small n only."""
    pairs=possible(range(n))
    p=Counter()
    for m in range(1<<n):
        edge_mask=sum(1<<j for j,(a,b) in enumerate(pairs) if (m>>a&1) and (m>>b&1))
        p[edge_mask]+=(n-1)**(n-m.bit_count())
    f={0:1}
    for _ in range(runs):
        g=Counter()
        for S,a in f.items():
            for T,b in p.items():
                g[S|T]+=a*b
        f=g
    return Q(sum(a*(1<<S.bit_count()) for S,a in f.items()),(1<<len(pairs))*n**(n*runs))

def main():
    for n in range(2,6):
        for r in [0,1,3,13,33]:
            a=coupon(n,r)
            assert a==oracle(n,r)
        print(f'n={n}  exact oracle check after 33 masks {float(a):.8f}')
    n=4
    P=possible(range(n))
    for code in range(1<<len(P)):
        E={x for i,x in enumerate(P) if code>>i&1}
        assert success(n,3,E,420,23079+code)==len(P)
    print('Recovered all 64 labelled four-vertex graphs, 420 scalar samples each, K=3, noise at the proved bound.')
    for n,K in ((6,4),(8,3),(12,3)):
        rng=Random(29*n)
        E={x for x in possible(range(n)) if rng.randrange(2)}
        runs=ceil(6*n*n*log(n))
        seen=success(n,K,E,runs,29*n+1)
        assert seen==comb(n,2)
        print(f'n={n}  K={K}  samples={runs}  pairs recovered={seen}  input masks hidden')
if __name__=='__main__': main()
