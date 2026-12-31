"""Exact local channel law for the degree-nine circulants (p=d=2).

A cut between layers -1 and 0 sees four layers indexed -2,-1,0,1.
Crossing edges are long (-2,0),(-1,1) and short (-1,0).
The base short forbidden increment is 3. Long edges have odd increment.
All values are exact rational numbers. No graph trace simulator is needed.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter,defaultdict
from functools import lru_cache
from math import comb

def spin_observation(mask,offset):
    out=[]
    for i,j in ((0,2),(1,3),(1,2)):
        for a in range(4):
            if not (mask>>(4*i+a)&1):continue
            for b in range(4):
                if not (mask>>(4*j+b)&1):continue
                dx=(b-a-offset)%4
                out.append(int(dx==3) if j==i+1 else dx%2)
    return tuple(out)

def one_direct():
    """Enumerate every mask with the true offset 0. Rotate each posterior
    set so that it contains the true value. Covariance makes this sufficient."""
    hist=Counter()
    for m in range(1<<16):
        f=spin_observation(m,0)
        S=sum(1<<b for b in range(4) if spin_observation(m,b)==f)
        hist[m.bit_count(),S]+=1
    return hist

@lru_cache(None)
def diffs(B,C):
    return {(v-u-3)%4 for u in range(4) for v in range(4) if B>>u&1 and C>>v&1}

def one_fast():
    hist=Counter()
    for A,B,C,D in product(range(16),repeat=4):
        long=(A and C) or (B and D)
        tests=diffs(B,C)
        S=1 if 0 in tests else sum(1<<t for t in range(4) if t not in tests and (not long or t%2==0))
        k=sum(x.bit_count() for x in (A,B,C,D))
        hist[k,S]+=1
    return hist

def law(hist,p,s):
    table=Counter()
    for (k,S),v in hist.items():table[S]+=v*p**k*(1-p)**(16-k)
    acc=Counter({15:Q(1)})
    for _ in range(s):
        nxt=Counter()
        for a,f in acc.items():
            for b,g in table.items():nxt[a&b]+=f*g
        acc=nxt
    assert sum(acc.values())==1
    return acc

def energy(support,j):
    """Squared modulus for the character i^(jx)."""
    a,b,c,d=[int(support>>v&1) for v in range(4)]
    u=(a-b+c-d)**2 if j==2 else (a-c)**2+(b-d)**2
    return Q(u,(a+b+c+d)**2)

def energy_law(supports,j):
    d=Counter()
    for S,f in supports.items():d[energy(S,j)]+=f
    return d

def product_top(dist,m,r):
    """Expected product of the m-r largest iid coordinates. At the first
    value where the trimming budget is used up, integrate larger factors."""
    if r>=m:return Q(1)
    ans=Q(0)
    for t,b in dist.items():
        a=sum(f for v,f in dist.items() if v<t)
        c=sum(v*f for v,f in dist.items() if v>t)
        for i in range(r+1):
            for j in range(r-i+1,m-i+1):
                ans+=comb(m,i)*comb(m-i,j)*a**i*b**j*t**(i+j-r)*c**(m-i-j)
    return ans

def brute(dist,m,r):
    from math import prod
    return sum(prod(dist[x] for x in tup)*prod(sorted(tup)[r:]) for tup in product(dist,repeat=m))

def verify():
    P=one_direct()
    assert P==one_fast() and sum(P.values())==2**16
    print('PASS all 65536 masks, two independent observation maps')
    for p,s in product((Q(1,2),Q(2,3)),(1,2,3)):
        A=law(P,p,s)
        print('p',p,'s',s,'law',[(k,str(A[k])) for k in sorted(A)])
        for j in (1,2):
            d=energy_law(A,j)
            mean=sum(x*y for x,y in d.items())
            print('  character',j,'energy',mean,float(mean),'defect',1-d[1])
            assert product_top(d,5,0)==mean**5
            for t in range(4):
                assert product_top(d,3,t)==brute(d,3,t)
    print('PASS trimmed products and intersections for repeated masks')
if __name__=='__main__':verify()

def constants(p):
    a=1-p
    w=a**8*(3-2*a**4)
    l=w+4*p**2*a**14
    x=w+8*p**2*a**13
    y=(2*a**2-a**4)**2
    return w,l,x,y

def closed(p,s):
    w,l,x,y=constants(p)
    w,l,x,y=w**s,l**s,x**s,y**s
    triple=l-w
    f=x-2*l+w
    g=y-2*l+w
    masses={1:1-w-3*triple-2*f-g,3:f,5:g,7:triple,9:f,11:triple,13:triple,15:w}
    assert g>=2*f>=0 and min(masses.values())>=0
    return Counter(masses)

def rate(p,s):
    w,l,x,y=constants(p)
    return 1-2*x**s+(4*l**s-w**s)/3

def trimmed(p,s,m,r):
    """Closed multinomial moment for adapting r neighbourhood requests."""
    w,l,x,_=constants(p)
    a=2*x**s-4*l**s+3*w**s
    b=3*(l**s-w**s)
    return sum(comb(m,i)*comb(m-i,j)*a**i*b**j*(1-a-b)**(m-i-j)*Q(1,9)**max(0,i+j-r)
               for i in range(min(r,m)+1) for j in range(m-i+1))

def verify_closed():
    P=one_fast()
    for p in [Q(i,19) for i in range(1,19)]+[Q(1,2)]:
        w,l,x,y=constants(p)
        assert y-x>=x-l>0 and 0<w<l
        for s in range(1,6):
            S=law(P,p,s)
            assert S==closed(p,s)
            for j in [1,2]:
                d=energy_law(S,j)
                mu=sum(t*b for t,b in d.items())
                assert mu==rate(p,s)-(y**s-x**s if j==1 else 0)
            if s<=3:
                for r in range(4):
                    a=trimmed(p,s,5,r)
                    assert a==product_top(energy_law(S,2),5,r)
                    assert a>=product_top(energy_law(S,1),5,r)
    print('PASS 19 retention probabilities x 5 batch lengths and optimal trimmed moment')
    print('half retention W,L,X,Y',*constants(Q(1,2)))
    print('half retention one-mask exact rate',rate(Q(1,2),1))
if __name__=='__main__':verify_closed()
