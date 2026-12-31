"""Generate exact raw marked operators for the compact profile.
All matrices are normalized by a positive scalar to save space, except
where the scale is explicitly used. The odd component is never normalized
when tested for zero.
"""
from compact import *
from math import gcd,lcm
from itertools import combinations
import json

KEYS='MIDEUZPJ'
MODELS=('M','I','E','ind','cut','full')
def catalog(letter):
    if letter=='J':
        return compact_gate()
    if letter in CAPS:
        return square_module(CAPS[letter],0)[:2]
    return MODULES4[letter],HALF4[letter]

def primitive(A):
    u=lcm(*(sp.denom(v) for v in A))
    vals=[int(u*v) for v in A]
    g=gcd(*vals) or 1
    return sp.Matrix(A.rows,A.cols,[v//g for v in vals])

def vlist(Z):
    return [int(z) for z in Z]
def end_spin(w,opts):
    """Exterior states on both ends. Direct assignment on four vertices."""
    E,r,s=END
    if w in ['M','E']:
        z=sp.Rational(*opts['matching' if w=='M' else 'cover'])
        t=[]
        for i,j in product((0,1),repeat=2):
            p=0
            for bits in product((0,1),repeat=len(E)):
                deg=[0]*4;deg[r]=i;deg[s]=j
                for (a,b),v in zip(E,bits):
                    deg[a]+=v;deg[b]+=v
                if (max(deg)<=1 if w=='M' else min(deg)>0):p+=z**sum(bits)
            t.append(p)
        return sp.Matrix(t)
    x,W=opts['spin'] or WEIGHTS[w]
    return sp.Matrix([sum(x**sum(v)*W[a][v[r]]*W[b][v[s]]*
                     sp.prod(W[v[i]][v[j]] for i,j in E)
                     for v in product((0,1),repeat=4)) for a,b in product((0,1),repeat=2)])

def root(w,opts):
    end=end_spin(w,opts)
    H=(D.T*end)[0]*P*end
    assert H[0] and all(x*H[0]>0 for x in H)
    H=primitive(H*sp.sign(H[0]))
    if w=='M':
        z=sp.Rational(*opts['matching'])
        L=sp.Matrix([[1,z],[z,0]])
        F=[paired(L),z*(sp.kronecker_product(L,sp.diag(1,0))+sp.kronecker_product(sp.diag(1,0),L))]
        N=sp.Matrix([[1,z],[1,0]])
        ds=[-2*z*z,0]
    elif w=='E':
        z=sp.Rational(*opts['cover'])
        L=sp.Matrix([[0,z],[z,z*z]])
        U=sp.Matrix([[z,z*(1+z)],[z*(1+z),z*z*(1+z)]])
        F=[paired(U),paired(U)-paired(L)]
        N=sp.Matrix([[0,z],[1,z]])
        ds=[-2*z*z*(1+z),-2*z**3]
    else:
        z,W=opts['spin'] or WEIGHTS[w]
        F=[paired(sp.diag(row[0],row[1]*z)) for row in W]
        N=sp.Matrix(W)*sp.diag(1,z)
        ds=[2*z*r[0]*r[1] for r in W]
    assert [(D.T*f*D)[0] for f in F]==ds
    rows=[primitive(H.T*S.T*f*S) for f in F]
    return H,rows,lift([paired(N)]),end

def gather(w,opts,printing=False):
    H,rows,B,X=root(w,opts)
    matrices={}
    for letter in KEYS:
        data=catalog(letter)
        G,perm=data
        marked=w in FILTERS7[letter]
        # The artificial layer is removed by exact rational inversion. Corner
        # deletions have zero lift. Keeping the layer avoids any fictitious
        # state at a missing spin even during this auxiliary calculation.
        extra=letter in 'UZPJ'
        module=wrap(data,1,1)[0] if extra else G
        def one(v=()):
            return sp.Matrix(4,4,response(module,w,v,**opts))
        A=one()
        Q=sp.eye(4)-D*D.T
        assert Q*A*Q==A
        odd=(D.T*A*D)[0]/2
        assert (odd==0)==marked,(letter,w,odd)
        if marked:
            ts=[one((i,)) for i in range(len(perm))]
            assert all(Q*T*Q==ts[perm[i]] for i,T in enumerate(ts))
            if extra:
                assert all(lift([ts[i]]).is_zero_matrix for i in range(4))
            K=lift(ts)
        else:
            K=lift([A])
        if extra:
            K=B.inv()*K*B.inv()
        K=primitive(K)
        if printing:print(w,letter,signs(K),flush=True)
        matrices[letter]=vlist(K)
    return dict(H=vlist(H),L=[vlist(r) for r in rows],K=matrices,B=vlist(primitive(B)),X=[str(v) for v in X])

def options(w):
    return dict(spin=(10,((1,2),(2,1))) if w=='cut' else None,matching=(1,10),cover=(4,1))

if __name__=='__main__':
    data={}
    for w in MODELS:
        data[w]=gather(w,options(w),True)
    Path('logs/raw.json').write_text(json.dumps(data,indent=1)+'\n')
