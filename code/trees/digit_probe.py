"""One scalar, many small alphabets.

Reference integer implementation of the polynomial-time decoder in digits.md.
The decoder receives (n, K, optional block count) and a histogram of readings.
It has no access to masks, vertex order, marks, or the unknown graph. All
operations used for decoding are exact. Large-mask sensing is kept separate.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations
from functools import cache
from math import comb, ceil, log
from random import Random
from fractions import Fraction
from sparse_code import next_prime, newton
from sparse import possible, scalar

@dataclass(frozen=True)
class Design:
    n:int
    K:int
    blocks:int
    radix:int
    P:int
    J:int
    D:int
    M:int
    Q:int
    U:int
    H:int

@cache
def design(n,K,blocks=None):
    assert 2<=K<=n
    blocks=K*K if blocks is None else blocks
    assert blocks>=1
    lo,hi=1,n
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**blocks>=n: hi=mid
        else: lo=mid
    radix=hi
    P=next_prime(max(K,radix))
    J=K*P+1
    D=64*K*J**K
    M=n**6
    Q=4096*M*K*D**(blocks+2)*(16*D**3)**K
    U=64*K*M
    H=D**(blocks+2)*U
    return Design(n,K,blocks,radix,P,J,D,M,Q,U,H)

@cache
def digit_code(d,x):
    return sum(pow(x,j,d.P)*d.J**(j-1) for j in range(1,d.K+1))

def identifier(d,i):
    numerator=d.D**d.blocks
    for j in range(1,d.blocks+1):
        numerator+=digit_code(d,i%d.radix)*d.D**(d.blocks-j)
        i//=d.radix
    assert i==0
    return numerator*d.U

def marks(d,t):
    """The activity of i is the integer stored here divided by d.H."""
    assert len(t)==d.n and all(1<=v<=d.M for v in t)
    return [identifier(d,i)+v for i,v in enumerate(t)]

@cache
def shape(s,code):
    adj=[0]*s
    for j,(a,b) in enumerate(possible(range(s))):
        if code>>j&1:
            adj[a]|=1<<b
            adj[b]|=1<<a
    return tuple(adj)

def induced(S,E):
    return sum(1<<j for j,(a,b) in enumerate(possible(S))
               if (min(a,b),max(a,b)) in E)

def value(adj,X,H):
    """The exact numerator of Z, with common denominator H**len(X)."""
    def rec(mask):
        if not mask: return 1
        bit=mask&-mask
        i=bit.bit_length()-1
        rest=mask^bit
        nb=rest&adj[i]
        return H*rec(rest)+X[i]*H**nb.bit_count()*rec(rest^nb)
    return rec((1<<len(X))-1)

def nearest(a,b):
    return (2*a+b)//(2*b)

def read(d,S,E,X,noise=0):
    assert noise in (-1,0,1)
    num=value(shape(len(S),induced(S,E)),[X[i] for i in S],d.H)
    return min(d.Q-1,max(0,nearest(d.Q*num,d.H**len(S)+num)+noise))

def classify(d,y):
    if not 0<=y<d.Q or 10*y>=7*d.Q: return None
    s=nearest((2*y-d.Q)*d.D**2,d.Q-y)
    return s if 0<=s<=d.K else None

def singleton_table(d,hist):
    xs=set()
    for y in hist:
        if classify(d,y)==1:
            xs.add(nearest(d.H*(2*y-d.Q),d.Q-y))
    if len(xs)!=d.n: raise ValueError('Missing singleton or inconsistent readings.')
    known=sorted(xs)
    base_order=sorted(range(d.n),key=lambda i:identifier(d,i))
    X=[0]*d.n
    for i,x in zip(base_order,known):
        if not 1<=x-identifier(d,i)<=d.M:
            raise ArithmeticError('Incorrect singleton prefix.')
        X[i]=x
    return tuple(X)

@cache
def digit_perms(d,s,c):
    """Enumerate assignments by factoring the Newton polynomial over F_P."""
    if not 0<=c<d.J**d.K: return ()
    powers=[]
    for _ in range(s):
        c,j=divmod(c,d.J)
        powers.append(j%d.P)
    coeff=newton(powers,d.P)
    vals=[]
    for v in range(d.radix):
        while len(coeff)>1:
            q=[coeff[0]]
            for t in coeff[1:]:
                q.append((q[-1]*v+t)%d.P)
            if q[-1]: break
            vals.append(v)
            coeff=q[:-1]
        if len(coeff)==1: break
    if len(vals)!=s:
        return ()
    return tuple(sorted(set(permutations(vals))))

@cache
def assignments(d,s,total):
    return tuple(a for a in digit_perms(d,s,total)
                 if sum(digit_code(d,v) for v in a)==total)

def candidates(d,y,X,cap=2):
    """Return at most cap distinct pairs (mask, edge set), or all if cap=None."""
    s=classify(d,y)
    if s is None: return set()
    if s==0: return {((),())}
    if s==1: return {((X.index(nearest(d.H*(2*y-d.Q),d.Q-y)),),())}
    den=d.H**s
    den1=d.H**(s-1)
    a=y*den
    b=d.Q-y
    ids0=(0,)*s
    prefix0=(d.U*d.D**d.blocks,)*s
    out=set()
    for code in range(1<<comb(s,2)):
        adj=shape(s,code)
        frontier=[(ids0,prefix0)]
        for j in range(d.blocks):
            if not frontier: break
            fac=d.U*d.D**(d.blocks-j-1)
            unit=d.radix**j
            next_rows=[]
            for ids,x in frontier:
                total=nearest(a-b*value(adj,x,d.H),b*den1*fac)
                for v in assignments(d,s,total):
                    z=tuple(i+unit*digit for i,digit in zip(ids,v))
                    if max(z)>=d.n: continue
                    w=tuple(t+fac*digit_code(d,digit) for t,digit in zip(x,v))
                    next_rows.append((z,w))
            frontier=next_rows
        for ids,_ in frontier:
            if len(set(ids))!=s: continue
            z=value(adj,[X[i] for i in ids],d.H)
            if abs(a-b*z)*d.Q>32*b*den: continue
            E=tuple(sorted((min(r,v),max(r,v)) for j,(r,v) in enumerate(possible(ids))
                           if code>>j&1))
            out.add((tuple(sorted(ids)),E))
            if cap is not None and len(out)>=cap: return out
    return out

def recover(d,samples):
    hist=Counter(samples)
    X=singleton_table(d,hist)
    data={}
    ambiguous=0
    for y,freq in hist.items():
        if (classify(d,y) or 0)<2: continue
        options=candidates(d,y,X)
        if not options: raise ArithmeticError('No candidate is consistent with a small reading.')
        if len(options)>1:
            ambiguous+=freq
            continue
        ids,E=options.pop()
        for e in possible(ids):
            if data.setdefault(e,e in E)!=(e in E):
                raise ArithmeticError('Contradictory readings.')
    return X,data,ambiguous

def finite_test(n,K,blocks=None):
    d=design(n,K,blocks)
    rng=Random(79371+n)
    X=marks(d,[rng.randrange(1,d.M+1) for _ in range(n)])
    R=[Fraction(t,d.H) for t in X]
    tested=0
    skipped=0
    # Direct scalar calculation and all graph types on each possible mask.
    for s in range(n+1):
        for S in combinations(range(n),s):
            P=possible(S)
            for code in range(1<<len(P)):
                E={e for j,e in enumerate(P) if code>>j&1}
                actual=scalar(S,E,R)
                for err in (-1,0,1):
                    y=read(d,S,E,X,err)
                    assert y==nearest(actual.numerator*d.Q,actual.denominator)+err
                    assert classify(d,y)==(s if s<=K else None)
                    if s<=K:
                        got=candidates(d,y,tuple(X),cap=None)
                        assert (S,tuple(sorted(E))) in got
                        skipped+=len(got)>1
                    tested+=1
    print(f'n={n} K={K} B={d.blocks} Q_bits={(d.Q-1).bit_length()} '
          f'direct graph-mask-noise cases={tested} ambiguous={skipped}')

def sampling(n,K,blocks=None):
    d=design(n,K,blocks)
    rng=Random(12440+n)
    X=marks(d,[rng.randrange(1,d.M+1) for _ in range(n)])
    E={e for e in possible(range(n)) if rng.randrange(2)}
    perm=list(range(n))
    rng.shuffle(perm)
    display=[X[i] for i in perm]
    runs=ceil(7*n*n*log(n))
    samples=[]
    used=set()
    for _ in range(runs):
        S=tuple(i for i in range(n) if not rng.randrange(n))
        samples.append(read(d,S,E,display,rng.randrange(-1,2)))
        if len(S)<=K:
            used.update(tuple(sorted((perm[i],perm[j]))) for i,j in possible(S))
    rng.shuffle(samples)
    labels,known,bad=recover(d,samples)
    assert tuple(X)==labels
    assert set(known)<=used
    if not bad: assert set(known)==used
    target={tuple(sorted((perm[i],perm[j]))) for i,j in E}
    assert all(value==(e in target) for e,value in known.items())
    print(f'n={n} K={K} B={d.blocks} Q_bits={(d.Q-1).bit_length()} '
          f'distinct scalar readings={len(set(samples))} samples={runs} '
          f'covered={len(used)} recovered={len(known)} of {comb(n,2)} ambiguous={bad}')
    assert len(known)==comb(n,2)

if __name__=='__main__':
    finite_test(4,3)
    finite_test(4,4,2)
    for nk in [(5,3),(8,3),(12,3),(24,3),(9,4,3)]: sampling(*nk)
