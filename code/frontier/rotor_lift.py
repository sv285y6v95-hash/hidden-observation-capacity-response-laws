"""A marked two-replica transfer. Ordering of binary pairs is 00,01,10,11."""
import sympy as sp
from itertools import product
from deletion_core import adjacency,allbits,evaluator
from rotor_chain import BLOCK

D=sp.Matrix([0,1,-1,0])
S=sp.Matrix([[1,0,0],[0,1,0],[0,1,0],[0,0,1]])
P=sp.diag(1,sp.Rational(1,2),1)*S.T

def lift(ts,d=D,S=S,P=P):
    # Left and right spaces need not be given in an orthonormal basis.
    K=sp.zeros(S.cols,S.cols)
    for T in ts:
        K+=((d.T*T*d)[0]*P*T*S+(P*T*d)*(d.T*T*S))/2
    return K.applyfunc(sp.expand)

def mi_blocks(block,w,z):
    E,(a,b,c,e)=block
    n=1+max(max(s) for s in E)
    full=(1<<n)-1
    A=adjacency(n,E)
    f=evaluator(n,E,w,z)
    def one(deleted):
        mat=sp.zeros(4,4)
        for i,u in enumerate((0,1<<b,1<<a,(1<<a)|(1<<b))):
            for j,v in enumerate((0,1<<e,1<<c,(1<<c)|(1<<e))):
                if w=='M':
                    if (u|v)&deleted:continue
                    m=deleted|u|v
                else:
                    if v&deleted:continue
                    N=0
                    for bit in allbits(v):N|=A[bit.bit_length()-1]
                    if N&v:continue
                    m=deleted|u|N|(1<<e)|(1<<c)
                mat[i,j]=f(full^m)*z**v.bit_count()
        return mat
    return one(0),[one(1<<i) for i in range(n)]

def frame_pair(x,y,w,z):
    a,b,c=x
    u,v,r=y
    if w=='M':
        return ((a+2*z*b+z**2*c)*u+(2*z*a+2*z**2*b)*v+z**2*a*r,(a+z*b)*u+z*a*v)
    return (a*u+2*z*b*v+z*z*c*r,a*u)
