"""An O(n²)-level scalar instrument based on the Erdős–Turán Sidon construction.

Names of sampled vertices are discarded. Only the public n, and a histogram of
the integer readings, enter recover. The activity assignment may be arbitrarily
permuted. The output uses the order of the known activity alphabet.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations
from math import log,ceil,comb,log1p,floor
from random import Random
from time import monotonic
from sparse_code import next_prime

@dataclass(frozen=True)
class Probe:
    n: int
    p: int
    D: int
    Q: int
    c: tuple

def probe(n):
    assert n>=2
    p=next_prime(n)
    D=8*p*n
    Q=128*D
    c=tuple(2*p*i+(i*i)%p for i in range(n))
    return Probe(n,p,D,Q,c)

def nearest(a,b):
    return (2*a+b)//(2*b)

def measure(d,mask,G,assignment,error=0):
    """G is an adjacency-bitset vector. This evaluates the full partition function."""
    def Z(s):
        if not s:return 1
        bit=s&-s
        i=bit.bit_length()-1
        t=s^bit
        nbr=G[i]&t
        return d.D*Z(t)+(d.D+d.c[assignment[i]])*(d.D**nbr.bit_count())*Z(t^nbr)
    a=Z(mask)
    w=nearest(d.Q*a,a+d.D**mask.bit_count())
    assert abs(error)<=1
    return min(d.Q,max(0,w+error))

def recover(n,hist):
    """Ignore all sample order and all frequencies except the presence of a bin."""
    d=probe(n)
    if any(v<0 or v>d.Q or c<=0 for v,c in hist.items()):
        raise ValueError('Invalid histogram.')
    out=set()
    for i,j in combinations(range(n),2):
        v=3*d.D+d.c[i]+d.c[j]
        # Test the whole admissible uncertainty interval in integer arithmetic.
        q=nearest(d.Q*v,d.D+v)
        if any(w in hist and 2*abs(w*(d.D+v)-d.Q*v)<=3*(d.D+v)
               for w in range(q-2,q+3)):
            out.add((i,j))
    return out

def budget(n,delta=0.01):
    p=2/n
    prob=p**2*(1-p)**(n-2)
    return ceil(log(comb(n,2)/delta)/prob)

def experiment(n,seed):
    rng=Random(seed)
    d=probe(n)
    pi=list(range(n))
    rng.shuffle(pi)
    G=[0]*n
    truth=set()
    for a,b in combinations(range(n),2):
        if rng.getrandbits(1):
            G[a]|=1<<b
            G[b]|=1<<a
            truth.add(tuple(sorted([pi[a],pi[b]])))
    rng=Random(seed+77777)
    hist=Counter()
    B=budget(n)
    first_full=None
    missing=set(truth)
    base=log1p(-2/n)
    for i in range(B):
        s=0
        k=-1
        while True:
            k+=1+floor(log1p(-rng.random())/base)
            if k>=n: break
            s|=1<<k
        q=measure(d,s,G,pi,(-1,0,1)[i%3])
        hist[q]+=1
        if s.bit_count()==2:
            a=(s&-s).bit_length()-1
            b=s.bit_length()-1
            missing.discard(tuple(sorted([pi[a],pi[b]])))
            if not missing and first_full is None:first_full=i+1
    recovered=recover(n,hist)
    assert recovered==truth-missing
    return dict(n=n,bits=d.Q.bit_length(),samples=B,histogram_bins=len(hist),edges=len(truth),
                recovered=len(recovered),first_full=first_full,missing=len(missing))

def small():
    n=5
    d=probe(n)
    pairs=tuple(combinations(range(n),2))
    pi=(1,3,4,0,2)
    for code in range(1<<len(pairs)):
        E=set()
        G=[0]*n
        for k,(i,j) in enumerate(pairs):
            if code>>k&1:
                E.add(tuple(sorted([pi[i],pi[j]])))
                G[i]|=1<<j
                G[j]|=1<<i
        for s in range(1<<n):
            goal={tuple(sorted(pi[i] for i in range(n) if s>>i&1))}&E
            for noise in [-1,0,1]:
                w=measure(d,s,G,pi,noise)
                assert recover(n,{w:1})==goal
    print('All 1024 labelled order-five graphs × 32 masks × three noise offsets passed.')

def main():
    small()
    for n in [48,128,256]:
        start=monotonic()
        v=experiment(n,20261231+n)
        print(v,'seconds',round(monotonic()-start,3),flush=True)
if __name__=='__main__':main()
