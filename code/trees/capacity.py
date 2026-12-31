"""Finite precision–sample calculations and a one-parity decoder.

capacity(n,r,alpha) returns an exact rational enclosure for theta/(alpha/n)^2,
or for its limit when n=None. Sample counts center the asymptotic law only.
The encoder receives the true active bits on the mask. The decoder receives
only the transmitted reports and the common defaults.
"""
import json
from itertools import combinations
from fractions import Fraction as F
from functools import cache
from math import comb,factorial,exp,ceil,log
from pathlib import Path
from random import Random
from collections import Counter

BASE=Path(__file__).resolve().parent
@cache
def rows():
    return json.loads((BASE/'examples'/'fair_graphs.json').read_text())

def expect(s,r):
    if s<=r: return F(comb(s,2),2)
    if r==2:return 1-F(1,2**comb(s,2))
    hist=rows()[s]['histograms'][r]
    return F(sum(i*v for i,v in enumerate(hist)),2**comb(s,2))

def exp_minus(a,N=100):
    assert 0<a<N+1
    t=F(1)
    u=t
    for i in range(1,N+1):
        t*=a/i
        u+=t
    return 1/(u+t*a/(N+1)/(1-a/(N+2))),1/u

def capacity(n,r,alpha=1):
    """Rigorous bounds using a monotone tail, and exact Poisson series bounds."""
    a=F(alpha)
    assert r>=2 and a>0
    if n is not None: assert n>=r and n>=a
    K=max(9,r) if r>2 else 45
    if n is not None: K=min(K,n)
    if n is None:
        L,H=exp_minus(a)
        weights=[a**s/factorial(s) for s in range(K+1)]
        scale=F(4)/(a*a)
    else:
        p=a/n
        L=H=F(1)
        weights=[comb(n,s)*p**s*(1-p)**(n-s) for s in range(K+1)]
        scale=2/(p*p*comb(n,2))
    low=expect(K,r)
    high=F(comb(r,2))
    partial=sum(x*expect(s,r) for s,x in enumerate(weights))
    mass=sum(weights)
    lo=(low+H*(partial-low*mass))*scale
    hi=(high+L*(partial-high*mass))*scale
    assert 0<lo<=hi
    return lo,min(hi,F(1))

def uniform(n,r,alpha=1):
    a=F(alpha)
    upper=comb(r,2)
    if n is None:
        L,H=exp_minus(a)
        loss=sum((upper-comb(s,2))*a**s/factorial(s) for s in range(r))
        scale=2/a**2
    else:
        L=H=F(1)
        p=a/n
        loss=sum((upper-comb(s,2))*comb(n,s)*p**s*(1-p)**(n-s) for s in range(r))
        scale=1/(comb(n,2)*p*p)
    return (upper-loss*H)*scale,(upper-loss*L)*scale

def bracket(lo,hi,digits=8):
    base=10**digits
    x=int(lo*base)
    y=ceil(hi*base)
    def fmt(t):
        i,j=divmod(t,base)
        return f'{i}.{j:0{digits}d}'
    return f'[{fmt(x)}, {fmt(y)}]'

def center(n,r,alpha=1,offset=0):
    a,b=map(float,capacity(n,r,alpha))
    m=comb(n,2)
    q=(float(alpha)/n)**2
    return ceil((log(m)+offset)/(b*q)),ceil((log(m)+offset)/(a*q))

def positions(S,d):
    return tuple(combinations(sorted(S),d))

def scores(S,d,r,active):
    """Find the maximizing r-subsets and the number of exceptions reported."""
    top,ties=-1,[]
    for A in combinations(sorted(S),min(len(S),r)):
        count=sum(e in active for e in combinations(A,d))
        if count>top: top,ties=count,[A]
        elif count==top: ties.append(A)
    return top,ties

def report(S,d,r,active,rng):
    if len(S)<d:return None
    if r==d:
        nondefault=tuple(e for e in positions(S,d) if e in active)
        return (rng.choice(nondefault),1) if nondefault else None
    if len(S)<=r:
        return S,sum(e in active for e in combinations(S,d))%2
    count,ties=scores(S,d,r,active)
    return rng.choice(ties),count%2

def decode(d,r,defaults,reports):
    exceptions=set()
    seen=set()
    data=set(reports)
    data.discard(None)
    for A,flag in data:
        if len(A)==d:
            seen.add(A)
            if flag:exceptions.add(A)
    direct=set(exceptions)
    for A,flag in data:
        if len(A)<=d: continue
        ps=positions(A,d)
        missing=[e for e in ps if e not in seen]
        if len(missing)==1:
            if (flag+sum(e in direct for e in ps))%2: exceptions.add(missing[0])
    return defaults^exceptions

def census(n,d,r):
    """Enumerate all activation arrays and every possible mask, including ties."""
    V=range(n)
    P=positions(V,d)
    sums=[0]*(n+1)
    cases=0
    for code in range(1<<len(P)):
        X=set(e for i,e in enumerate(P) if code>>i&1)
        for s in range(d,n+1):
            for S in combinations(V,s):
                top,ties=scores(S,d,r,X)
                sums[s]+=top
                for A in ties:
                    cells=set(positions(A,d))
                    # For every possible uniquely unresolved coordinate the
                    # one-parity rule recovers the true flag using only reports.
                    if r>d and s>d:
                        for miss in cells:
                            messages=[(e,int(e in X)) for e in cells if e!=miss]
                            messages.append((A,top%2))
                            assert decode(d,r,set(),messages)==X&cells
                            cases+=1
                    elif r==d:
                        got=decode(d,r,set(),[(A,1) if top else None])
                        assert got==X&cells
                        cases+=1
                    else:
                        assert top==int(A in X)
                        cases+=1
    E=[F(b,comb(n,s)*(1<<len(P))) for s,b in enumerate(sums)]
    if d==2: assert E==[expect(s,r) for s in range(n+1)]
    print('census',n,d,r,'tested',cases,'E M(s)',','.join(map(str,E[d:])))

def experiment(n,d,r,alpha,runs,seed):
    rng=Random(seed)
    V=range(n)
    P=positions(V,d)
    G={e for e in P if rng.randrange(2)}
    defaults={e for e in P if rng.randrange(2)}
    active=defaults^G
    records=[]
    for _ in range(runs):
        S=tuple(sorted(rng.sample(V,rng.binomialvariate(n,alpha/n))))
        records.append(report(S,d,r,active,rng))
    rng.shuffle(records)
    got=decode(d,r,defaults,records)
    assert not ((got^defaults)-active)
    return len(got^G)

if __name__=='__main__':
    for r in (2,3,4):census(5,2,r)
    for r in (3,4):census(5,3,r)
    for alpha in (1,2):
        for r in (2,3,4,5,6):
            lo,hi=capacity(None,r,alpha)
            u,v=uniform(None,r,alpha)
            print('alpha',alpha,'r',r,'efficiency',bracket(lo,hi),'uniform',bracket(u,v),
                  'reduction',bracket(1-v/lo,1-u/hi))
    for n,d,r in ((32,2,2),(48,2,3),(48,2,4),(18,3,4),(25,3,3)):
        N=ceil((log(comb(n,d))+8)*n**d)
        err=experiment(n,d,r,1,N,927777*n+17*r)
        print(f'one parity: n={n}, d={d}, r={r}, N={N}, wrong bits={err}')
