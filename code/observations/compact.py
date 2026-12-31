"""Compact selector and seven-coordinate transfer checks."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'frontier'))
import networkx as nx
from prescribed_thresholds import (C8,J40,FILTERS7,HALF4,MODULES4,CAPS,square_module,END,rounds,graph)
from rotor_lift import lift,D,sp,S,P
from verify_seven import det,first
from verify_prescribed_square import step,paired
from tensor import response,WEIGHTS
from itertools import product
from functools import lru_cache

def compact_gate():
    base,flip,_=square_module(C8,0)
    edges=list(base[0])
    n=len(flip)
    assert n==40
    for a in range(4):
        edges.append((4+9*a+8,n+int(a==1 or a==2)))
    edges.extend([(n,n+2),(n+1,n+3)])
    edges.extend((a+n+2,b+n+2) for a,b in J40[0] if max(a,b)<30)
    return (tuple(edges),base[1]),flip+tuple(range(n,72))

def wrap(data, l, r):
    (edges,ports),flip=data
    edges=list(edges)
    ports=list(ports)
    flip=list(flip)
    for idx,amount in [(0,l),(2,r)]:
        for _ in range(amount):
            v=len(flip)
            flip.extend([v+1,v])
            edges.extend([(ports[idx],v),(ports[idx+1],v+1)])
            ports[idx:idx+2]=[v,v+1]
    return (tuple(edges),tuple(ports)),tuple(flip)

def det_odd(module):
    edges,(a,b,c,d)=module
    from flint import fmpz_poly
    x=fmpz_poly([0,1])
    return -x*x*(det(edges,[b,d])-det(edges,[b,c]))

def signs(K):
    return ''.join('+' if v>0 else '-' if v<0 else '0' for v in K)

def dry():
    T,flip=compact_gate()
    E,ports=T
    G=nx.Graph(E)
    assert nx.is_biconnected(G) and max(dict(G.degree()).values())==3
    assert all(G.has_edge(flip[u],flip[v]) for u,v in E)
    print('J72 spectrum',first(det_odd(T)),flush=True)
    for w in ('M','I','E','ind','cut','full'):
        # One layer on each side makes every external boundary present.
        G=wrap((T,flip),1,1)[0]
        for spin in ([WEIGHTS['cut'],(4,WEIGHTS['cut'][1]),(10,WEIGHTS['cut'][1])] if w=='cut' else [None]):
            A=sp.Matrix(4,4,response(G,w,spin=spin))
            odd=(D.T*A*D)[0]//2
            print('odd',w,spin,odd,flush=True)
            if w=='full':continue
            K=lift([sp.Matrix(4,4,response(G,w,[v],spin=spin)) for v in range(len(flip))])
            B=lift([paired(step(w) if spin is None else sp.Matrix(spin[1])*sp.diag(1,spin[0]))])
            print('lift signs',[(l,r,signs(B**(l-1)*K*B**(r-1))) for l in [0,1,2] for r in [0,1,2]],flush=True)

if __name__=='__main__':dry()
