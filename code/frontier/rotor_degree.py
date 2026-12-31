"""Adjacency, Laplacian and signless Laplacian from one two-boundary determinant."""
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from functools import lru_cache
from itertools import product
from rotor_chain import BLOCK,CAP10
from rotor_lift import lift,D,S,P

d=D.col_join(sp.zeros(1,1))
s=sp.diag(S,1)
p=sp.diag(P,1)

def degree_table(E,term,z,alpha,mass=1):
    n=1+max(max(e) for e in E)
    def one(deleted):
        A=mass*sp.eye(n)
        for a,b in E:
            if (deleted>>a)&1 or (deleted>>b)&1:continue
            A[a,b]=A[b,a]=-z
            A[a,a]+=alpha*z
            A[b,b]+=alpha*z
        for a in term:A[a,a]+=alpha*z
        @lru_cache(None)
        def det(r,c):
            B=A.extract([i for i in range(n) if not r>>i&1],[i for i in range(n) if not c>>i&1])
            dm=DomainMatrix.from_Matrix(B)
            return dm.domain.to_sympy(dm.det())
        def entry(x,y=0):
            m=deleted
            off=[]
            fac=1
            for i,v in enumerate([x,y] if len(term)==4 else [x]):
                a,b=term[2*i:2*i+2]
                force=(0,1<<b,1<<a,(1<<a)|(1<<b),(1<<a)|(1<<b))[v]
                if force&deleted:
                    if v==4 or alpha==0:return 0
                    # A missing port is a dummy with recorded diagonal inverse alpha/z.
                    fac*=sp.sympify(alpha)/z
                if v==4:off.append((a,b))
                else:m|=force
            if not off:return fac*det(m,m)
            val=0
            for choices in product((0,1),repeat=len(off)):
                r=c=m
                sign=1
                for (a,b),turn in zip(off,choices):
                    if turn:a,b=b,a
                    sign*=(-1)**(a+b-(r&((1<<a)-1)).bit_count()-(c&((1<<b)-1)).bit_count())
                    r|=1<<a
                    c|=1<<b
                val+=sign*det(r,c)
            return fac*val/sp.Integer(2**len(off))
        if len(term)==2:return sp.Matrix([entry(i) for i in range(5)])
        return sp.Matrix(5,5,entry)
    return one(0),[one(1<<v) for v in range(n)]

def boundary(x,y,z,alpha,mass=1):
    a,b,c,e=x;i,j,k,l=y
    q=mass+3*alpha*z
    return ((q*q*a-2*z*z*q*b+z**4*c)*i+(-2*z*z*q*a+2*z**4*b)*j+z**4*a*k-2*z**4*e*l,
            -2*z*z*q*a*i+2*z**4*((b-e)*i+(j-l)*a))

def degree_system(z,alpha,cap=CAP10,mass=1,weighted=False):
    a,vs=degree_table(*BLOCK,z,alpha,mass)
    b,cs=degree_table(cap[0],cap[1:],z,alpha,mass)
    assert all(sp.expand(v)==0 for v in a*d) and all(sp.expand(v)==0 for v in d.T*a)
    assert sp.expand((d.T*b)[0])==0
    if weighted:
        def correct(mats,edges,term):
            degree=[int(i in term)+sum(i in edge for edge in edges) for i in range(len(mats))]
            assert max(degree)<=3
            return [v*(1-z**2)**(3-g) for v,g in zip(mats,degree)]
        vs=correct(vs,*BLOCK)
        cs=correct(cs,cap[0],cap[1:])
    H=sum(((d.T*c)[0]*p*c for c in cs),sp.zeros(4,1)).applyfunc(sp.expand)
    q=mass+2*alpha*z
    L0=sp.diag(1,-z**2,-z**2,z**4,-2*z**2)
    L=sp.Matrix([[q*q,-q*z**2,-q*z**2,z**4,0],[-q*z**2,0,z**4,0,0],[-q*z**2,z**4,0,0,0],[z**4,0,0,0,0],[0,0,0,0,-2*z**4]])
    K=lift([v*L for v in vs],d,s,p)
    B=lift([L0.inv()*L],d,s,p)
    return H,K,B

def certificate(alpha):
    z=sp.symbols('u')
    x,K,B=degree_system(z,alpha)
    print(alpha,'H',[v.as_leading_term(z) for v in x],flush=True)
    print(alpha,'char',[sp.expand(i).as_leading_term(z) for i in K.charpoly().all_coeffs()],flush=True)
    y=x
    for j in range(4):
        a,b=boundary(x,B**2*y,z,alpha)
        print(alpha,j,[sp.expand(i).as_leading_term(z) for i in (a,b,a+b)],flush=True)
        y=(K*y).applyfunc(sp.expand)

if __name__=='__main__':
    for a in [0,1,-1,2]:
        certificate(a)
