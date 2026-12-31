"""Recompute the unpadded seven-coordinate proof using exact arithmetic.

The big integer B is used as a radix for a polynomial, not as evidence
from evaluation.  The proof of the coefficient bound is in the paper.
"""
from pathlib import Path
from collections import Counter
from itertools import product
import json
from math import gcd
from functools import reduce
import networkx as nx
import sympy as sp
from gather import catalog,KEYS,MODELS,end_spin
from compact import det_odd,first
from tensor import response
from prescribed_thresholds import END,FILTERS7,rounds,graph,HALF4,CAPS
from rotor_lift import D,S,P,lift
from verify_prescribed_square import condition
from deletion_core import cap_tables
from rotor_degree import degree_table,d as d5,s as s5,p as p5

B=1<<768
DSTATE={'M':(0,1,1),'E':(1,1,0)}
REF={
 'M':(9,4),'I':(7,-2),'E':(8,-1),'U':(18,4),'Z':(18,-4),
 'P':(20,16),'J':(18,4)}
def compact_rounds(*params):
    return rounds(*params)
def order(a,b,c,e,h,g,q):
    m=min(h,g)
    return 11+15*(a-max(h,g))+8*(b-h)+14*c+12*(e-h)+40*q+72*(m-q)+52*(h-m)+44*(g-m)
def pair(*params,host='point'):
    word=''.join(compact_rounds(*params))
    return tuple(graph(word,turn,host,modules={k:catalog(k)[0] for k in KEYS}) for turn in (False,True))

def base_options(w,T=B):
    return dict(spin={'I':(T,((1,1),(1,0))),'ind':(T,((1,1),(1,2))),
                       'full':(T,((1,2),(2,3))),'cut':(2,((1,T),(T,1)))}.get(w),
                matching=(T,1),cover=(1,T))
def low(n):
    n=int(n)
    if not n:return (10000,0)
    # Exact extraction of the lowest balanced digit.
    depth=((abs(n)&-abs(n)).bit_length()-1)//768
    return (depth,(n//B**depth+B//2)%B-B//2)
def weighted_initial(K,w):
    diag=DSTATE.get(w,(0,0,0))
    scale=(1,2,1) if w=='M' else (1,1,1)
    items=[]
    for i,j in product(range(3),repeat=2):
        t=8*K[i,j]*scale[i]/scale[j]
        assert sp.denom(t)==1
        v,a=low(t)
        items.append((v+diag[i]-diag[j],a))
    degree=min(v for v,_ in items)
    assert degree<1000
    A=sp.Matrix(3,3,[a if v==degree else 0 for v,a in items])
    assert all(x%8==0 for x in A)
    return degree,A/8

def operators(w,key):
    (edges,ports),flip=catalog(key)
    opts=base_options(w)
    target=w in FILTERS7[key]
    def one(deleted=()):
        return sp.Matrix(4,4,response((edges,ports),w,deleted,**opts))
    # Check a full undeleted transfer, separately from its one-deletion family.
    T=one()
    Q=sp.eye(4)-D*D.T
    assert Q*T*Q==T
    assert ((D.T*T*D)[0]==0)==target,(w,key)
    if target:
        core=range(4 if key in 'UZPJ' else 0,len(flip))
        vs={i:one((i,)) for i in core}
        assert all(Q*vs[i]*Q==vs[flip[i]] for i in core)
        family=list(vs.values())
    else:family=[T]
    K=lift(family)
    return weighted_initial(K,w)

def check_initial(w,k,d,A):
    if w=='M':
        v={'U':(1,-1,-4,-4),'Z':(1,-1,-4,-4),'J':(5,3,-4,-4),
           'P':(0,1,2,2)}.get(k,(1,1,0,0))
        R=sp.Matrix(2,2,v)
        a,b=next((i,j) for i,j in product(range(2),repeat=2) if R[i,j])
        lam=A[a,b]/R[a,b]
        assert lam and A[:2,:2]==lam*R and A[:,2].is_zero_matrix,(w,k,d,A)
    if w=='E':
        assert A==A[:,2]*sp.Matrix([[0,2,1]]) and 2*A[1,2]+A[2,2]!=0,(w,k,d,A)
    if w in ('I','ind','full'):
        assert A[:,1:].is_zero_matrix and A[0,0],(w,k,d,A)
    if w=='cut':
        assert A==sp.diag(A[0,0],0,A[2,2]) and abs(A[2,2])>abs(A[0,0])>0,(w,k,d,A)
def graph_checks():
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions. Omit -O.")
    spectral = {}
    for k in KEYS:
        (edges,ports),flip=catalog(k)
        g=nx.Graph(edges)
        assert nx.is_biconnected(g) and len(g)==len(flip)
        assert set(g.nodes)==set(range(len(flip)))
        assert len(edges)==len(g.edges) and nx.number_of_selfloops(g)==0
        assert len(set(ports))==4 and all(flip[i]==ports[j^1] for j,i in enumerate(ports))
        assert all(flip[flip[i]]==i and g.degree(i)+int(i in ports)<=3 for i in g)
        assert all(g.has_edge(flip[i],flip[j]) for i,j in edges)
        if k!='D':
            spectral[k] = first(det_odd((edges,ports)))
            assert spectral[k] == REF[k], (k, spectral[k])
    print('PASS geometry, involutions, and seven exact unmarked spectral terms',flush=True)
    # Work modulo no polynomial in the small determinant calculation.
    u=sp.Symbol('u')
    (edges,ports),_=catalog('D')
    T,vs=degree_table(edges,ports,u,0)
    L=sp.diag(1,-u*u,-u*u,u**4,-2*u*u)
    assert (d5.T*T*L*d5)[0].expand()==0
    K=lift([V*L for V in vs],d5,s5,p5)
    for i,j in product(range(4),repeat=2):
        assert all(sp.expand(K[i,j]).coeff(u,s)==(-6 if i<3 and j==0 and s==12 else 0) for s in range(13))
    spectral['D'] = (12, int(sp.expand(K[0,0]).coeff(u,12)))
    print('PASS spectral marked D14 term (12,-6)',flush=True)
    for k,cap in CAPS.items():
        full,ind,cut=condition(cap)
        assert (not full)==(k=='U') and (not ind)==(k!='P') and (not cut)==(k!='Z')
        t=sp.Symbol('t')
        X,_=cap_tables(cap,'M',t)
        assert sp.expand(X[1]-X[2])==0
    print('PASS bridge symmetries as formal coefficient counts',flush=True)
    # Verification at a radix large enough to separate every coefficient.
    for w in MODELS:
        X=end_spin(w,base_options(w,3))
        assert X[1]!=X[2],(w,X)
    print('PASS both end responses asymmetric in all six binary rows',flush=True)

    return spectral


def recompute(verbose=False):
    spectral = graph_checks()
    results={}
    for w in MODELS:
        results[w]={}
        for k in KEYS:
            j,A=operators(w,k)
            check_initial(w,k,j,A)
            results[w][k]=[j,[int(x) if sp.denom(x)==1 else str(x) for x in A]]
            if verbose:
                print(w,k,j,*list(A),flush=True)
    print('PASS all 48 exact binary transfer initials',flush=True)
    return results, spectral


def main():
    results, _ = recompute(verbose=True)
    Path("logs").mkdir(exist_ok=True)
    Path('logs/initials.json').write_text(json.dumps(results,indent=1)+'\n')


if __name__ == '__main__':
    main()
