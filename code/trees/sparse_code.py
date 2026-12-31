"""Polynomial-time decoder at the sparse root-probe threshold.

Only the finite list of integer readings and public n,K enter recover.
Each vertex gets two persistent random integers. The first identifies a small
subset from its power sums. The second gives one checksum for induced edges.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import isqrt,ceil,log,comb,prod
from random import Random
from sparse import possible

@cache
def next_prime(a):
    # These are small public parameters chosen solely for Newton identities.
    q=a+1
    while any(q%k==0 for k in range(2,isqrt(q)+1)): q+=1
    return q

@dataclass(frozen=True)
class Design:
    n:int
    K:int
    P:int
    M:int
    L:int
    D:int
    H:int
    B:int
    scale:int

@cache
def design(n,K):
    assert 2<=K<=n
    P=next_prime(n**3)
    M=n**6
    L=2*n*n*M*M
    D=n*P+1
    H=L*D**(K+1)
    B=64*(n*H)**3
    return Design(n,K,P,M,L,D,H,B,128*B*B)

def mark(d,u,t):
    z=t+d.L*(1+sum(pow(u,j,d.P)*d.D**j for j in range(1,d.K+1)))
    assert 0<z<d.H
    return z

def reading(d,S,E,h,err=0):
    """Compute the actual weighted partition function on S before quantizing."""
    z=[0]*(len(S)+1)
    for k in range(len(z)):
        z[k]=sum(prod(h[v] for v in T) for T in combinations(S,k)
                 if all(e not in E for e in possible(T)))
    num=0
    for a in z: num=d.B*num+a
    den=num+d.B**len(S)
    assert -1<=err<=1
    return round(Q(num*d.scale,den))+err

def unpack(d,q):
    if not 0<q<d.scale: raise ArithmeticError('Reading outside its range')
    rounded=round(Q(d.B*d.B*(2*q-d.scale),d.scale-q))
    A,C=divmod(rounded,d.B)
    powers,t=divmod(A,d.L)
    size=powers%d.D
    if not (0<=size<=d.n): raise ArithmeticError('Size digit not recovered')
    if size>d.K: return None
    ids=[]
    for j in range(1,size+1):
        powers//=d.D
        ids.append(powers%d.D%d.P)
    return tuple(ids),t,C%d.L

def newton(pows,P):
    """Coefficients of the monic polynomial whose roots have these power sums."""
    c=[1]
    for j in range(1,len(pows)+1):
        c.append((-sum(c[j-i]*pows[i-1] for i in range(1,j+1))*pow(j,-1,P))%P)
    return c

def evaluate(c,x,P):
    y=0
    for a in c: y=(y*x+a)%P
    return y

def recover(n,K,samples):
    d=design(n,K)
    packed=Counter(v for x in samples if (v:=unpack(d,x)) is not None)
    tags={v[0]:t for v,t,_ in packed if len(v)==1}
    if len(tags)!=n: raise ValueError('A singleton is missing or two labels collided.')
    known={}
    for s,t,C in packed:
        if len(s)<2:continue
        poly=newton(s,d.P)
        active=tuple(i for i,u in enumerate(sorted(tags)) if not evaluate(poly,u,d.P))
        if len(active)!=len(s): raise ArithmeticError('Inconsistent power sums.')
        u=sorted(tags)
        if sum(tags[u[x]] for x in active)!=t: raise ArithmeticError('Inconsistent subset.')
        pairs=possible(active)
        costs=[tags[u[i]]*tags[u[j]] for i,j in pairs]
        # Enumerate only graphs on the observed small set. Checksum is for nonedges.
        values=[0]
        for b in costs: values += [q+b for q in values]
        if values.count(C)!=1: raise ArithmeticError('An ambiguous induced graph.')
        code=values.index(C)
        for i,e in enumerate(pairs):
            edge=not (code>>i&1)
            if known.setdefault(e,edge)!=edge: raise ArithmeticError('Conflicting samples.')
    return sorted(tags),known

def check(n,K,runs,seed,requested=None):
    rng=Random(seed)
    d=design(n,K)
    E={e for e in possible(range(n)) if rng.randrange(2)} if requested is None else requested
    U=[rng.randrange(d.P) for _ in range(n)]
    T=[rng.randrange(1,d.M+1) for _ in U]
    if len(set(U))<n:return None
    h=[mark(d,u,t) for u,t in zip(U,T)]
    S=[tuple(i for i in range(n) if not rng.randrange(n)) for _ in range(runs)]
    # Include both signs of a one-unit error. The decoder is given no masks.
    vals=[reading(d,A,E,h,rng.choice((-1,0,1))) for A in S]
    names,recovered=recover(n,K,vals)
    assert names==sorted(U)
    def key(e):return tuple(sorted(names.index(U[v]) for v in e))
    actual={key(e):e in E for A in S if len(A)<=K for e in possible(A)}
    assert actual==recovered
    return len(recovered),d.scale.bit_length()

def main():
    for n,K in [(4,3),(8,3),(12,4),(24,5),(48,5)]:
        B=ceil(6*n*n*log(n))
        for i in range(200):
            res=check(n,K,B,913*n+i)
            if res is not None:break
        print(f'n={n} K={K} trials={B} pairs={res[0]}/{comb(n,2)} bits={res[1]} label retries={i}')
        assert res[0]==comb(n,2)
    n=4
    masks=[tuple(i for i in range(n) if m>>i&1) for m in range(1<<n)]
    d=design(n,4)
    # Deterministic distinct labels with distinct subset checksums.
    h=[mark(d,3*i+1,t) for i,t in enumerate([1,3,13,197])]
    pairs=possible(range(n))
    for a in range(64):
        E={e for i,e in enumerate(pairs) if a>>i&1}
        data=[reading(d,S,E,h,r) for S in masks for r in (-1,0,1)]
        names,g=recover(n,4,data)
        assert names==[1,4,7,10] and {e for e,b in g.items() if b}==E and len(g)==6
    print('All 64 four-vertex graphs and all 16 masks at three error offsets passed.')
if __name__=='__main__': main()
