"""Calibrated testing bounds for the degree-nine four-layer channel.

For a finite problem, optimal risk can be strictly smaller than the risk
of observing parity alone. The last check solves the *full* four-valued
adaptive Bayes decision problem for small instances. The rate formula and
the risk of the limiting binary experiment do not call the decision solver.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial, prod
from cyclic_channel import closed, trimmed, energy_law, product_top, constants, rate

def shape(p,s):
    w,l,x,y=constants(p)
    w,l,x,y=w**s,l**s,x**s,y**s
    return 2*x-4*l+3*w,3*(l-w),2*x-l,y-x

def bias_moment(p,s,m,r,k=2):
    """E[R^k]. Retention p may be a Fraction for exact computation."""
    z,t,delta,_=shape(p,s)
    if r==0:return (1-delta+t/3**k)**m
    if r>=m:return Q(1)
    # Multinomial formula with no quadratic sum: condition on Z and split T at r-Z.
    scale=3**k
    ans=0
    good=1-delta
    for i in range(min(m,r)+1):
        # Add the untruncated generating function, then undo its first r-i terms.
        inc=scale**(r-i)*(good+t/scale)**(m-i)
        for j in range(r-i):
            inc-=comb(m-i,j)*(scale**(r-i-j)-1)*t**j*good**(m-i-j)
        ans+=comb(m,i)*z**i*inc
    return ans

def vectors(p,s):
    """Distribution of supports with uniform input, before conditioning on the sum."""
    p0=closed(p,s)
    prob=Counter()
    for mask,q in p0.items():
        for t in range(4):
            v=tuple(sorted((i+t)%4 for i in range(4) if mask>>i&1))
            prob[v]+=q/4
    assert sum(prob.values())==1
    return prob

@lru_cache(None)
def count(shapes):
    """Counts of completions at the four possible sums."""
    if not shapes:return 1,0,0,0
    u=count(shapes[1:])
    return tuple(sum(u[(j-i)%4] for i in shapes[0]) for j in range(4))

def all_charts(p,s,m):
    prob=vectors(p,s)
    for row in combinations_with_replacement(sorted(prob),m):
        mult=factorial(m)//prod(factorial(x) for x in Counter(row).values())
        weight=mult*prod(prob[x] for x in row)
        yield row,weight

def exact_single(p,s,m,r):
    """Minimum equal-prior error. Minimize *after* each answer, allowing adaptive queries."""
    @lru_cache(None)
    def value(sets,offset,budget):
        n=count(sets)
        best=min(n[(-offset)%4],n[(1-offset)%4])
        if not budget or not best:return best
        for i,a in enumerate(sets):
            if len(a)==1 or (i and a==sets[i-1]):continue
            remaining=sets[:i]+sets[i+1:]
            best=min(best,sum(value(remaining,(offset+x)%4,budget-1) for x in a))
            if best==0:break
        return best
    result=0
    for row,w in all_charts(p,s,m):
        result+=2*w*value(row,0,r)/prod(map(len,row))
    return result

def binary_single(p,s,m,r):
    return (1-bias_moment(p,s,m,r,1))/2

def check():
    for p in (Q(1,2),Q(3,5),Q(1,4)):
        for s in range(1,4):
            z,t,d,gap=shape(p,s)
            assert z+t==d and gap>0
            mass=closed(p,s)
            assert energy_law(mass,2)=={0:z,Q(1,9):t,1:1-d}
            for m in range(1,7):
                for r in range(m+1):
                    eta=bias_moment(p,s,m,r)
                    assert eta==trimmed(p,s,m,r)
                    eta1=product_top(energy_law(mass,1),m,r)
                    assert eta>=eta1
                    if r==0:assert eta==rate(p,s)**m
                if m<=3:
                    for r in range(m+1):
                        truth=exact_single(p,s,m,r)
                        binary=binary_single(p,s,m,r)
                        eps=product_top(energy_law(mass,1),m,r)
                        assert 0<=truth<=binary and (binary-truth)**2<=eps
                        if p==Q(1,2) and s==1:print('m',m,'r',r,'Bayes',truth,'parity',binary)
    print('PASS all small-instance decision trees, trimmed moments and Bayes inequalities')
    # Probe critical windows in the two independent sampling parameters.
    p=Q(1,2)
    for m in (8,32,128,512,2048):
        v=rate(p,1)**m
        ratio=bias_moment(p,1,m,0,3)/v
        print('m',m,'E[R^2]',float(v),'E[R^3]/E[R^2]',float(ratio))
if __name__=='__main__':check()
