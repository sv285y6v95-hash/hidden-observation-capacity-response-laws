"""Independent tests using induced graphs rather than transfer factors."""
from certificate import *
from verify_profiles import engine
from verify_prescribed_graphs import lead
from prescribed_thresholds import MODELS7
from itertools import combinations
from math import comb
from deletion_core import HOSTS
from time import monotonic
import sys

def transport(params):
    stages=compact_rounds(*params)
    word=''.join(stages)
    _,parts=graph(word,with_parts=True,modules={k:catalog(k)[0] for k in KEYS})
    flip={1:2,2:1}
    index={}
    i=0
    for j,stage in enumerate(stages):
        for k in stage:
            part=parts[i];i+=1
            flip.update((v,part[catalog(k)[1][a]]) for a,v in enumerate(part))
            index.update((v,j) for v in part)
    def move(D):
        hits={index[v] for v in D if v in index}
        t=next((i for i in range(len(stages)) if i not in hits),None)
        if t is None:return D
        return frozenset(flip[v] if v in (1,2) or index.get(v,t)<t else v for v in D)
    return move

def spectral_lead(params):
    a,b=8,-2
    for k in ''.join(compact_rounds(*params)):
        i,j=(12,-6) if k=='D' else REF[k]
        a+=i;b*=j
    return a,b

def check(params,host='point'):
    A,B=pair(*params,host=host)
    start=monotonic()
    n=A[0]
    assert n==B[0]==order(*params)+HOSTS[host][0]-1
    if host=='point':
        for N,E in (A,B):
            G=nx.Graph(E)
            assert len(G)==N and max(dict(G.degree()).values())<=3
            assert nx.is_biconnected(G) and G.degree(0)==2 and len(E)==G.number_of_edges()
    exp=dict(zip(MODELS7,params))
    if host=='isolates':exp['E']+=1
    av,bv=engine(A),engine(B)
    move=transport(params)
    ct=[]
    for j in range(max(exp.values())+1):
        keep={w for w,i in exp.items() if i>j}
        fail={w for w,i in exp.items() if i==j}
        decks={w:(Counter(),Counter()) for w in fail}
        for U in combinations(range(n),j):
            U=frozenset(U)
            V=move(U)
            assert move(V)==U and len(V)==len(U)
            a,b=av(U,keep|fail),bv(V,keep|fail)
            for w in keep:assert a[w]==b[w],(params,host,U,V,w)
            for w in fail:
                decks[w][0][a[w]]+=1;decks[w][1][b[w]]+=1
        for w,(x,y) in decks.items():
            assert sum(x.values())==sum(y.values())==comb(n,j) and x!=y,(params,w,host)
            if w=='D':assert lead(x,y)==spectral_lead(params),(params,lead(x,y))
            else:assert sum(f*f*count for f,count in x.items())!=sum(f*f*count for f,count in y.items())
        ct.append(comb(n,j))
    av.clear();bv.clear()
    print('PASS',params,host,''.join(compact_rounds(*params)) or 'empty',n,'cards/side',ct,round(monotonic()-start,2),'s',flush=True)

def schedules():
    n=0
    for params in product(range(4),repeat=7):
        a,b,c,e,h,g,q=params
        if h>min(a,b,e) or g>a or q>min(h,g):continue
        word=compact_rounds(*params)
        for i,w in enumerate(MODELS7):
            assert [sum(w in FILTERS7[k] for k in stage) for stage in word]==[int(j<params[i]) for j in range(len(word))]
        assert order(*params)==11+sum(len(catalog(k)[1]) for grp in word for k in grp)
        n+=1
    print('PASS all',n,'feasible schedules with entries from 0 through 3',flush=True)

if __name__=='__main__':
    schedules()
    for params in [(0,0,0,0,0,0,0),(1,1,1,1,0,0,0),(1,1,0,1,1,1,0),
                   (1,1,1,1,1,1,1),(1,1,0,1,1,0,0),(1,0,0,0,0,1,0)]:
        check(params)
    check((1,1,1,1,1,1,0),'triangle')
    check((1,1,0,1,1,1,0),'isolates')
    if '--large' in sys.argv:
        for params in [(2,2,0,2,2,2,2),(2,2,0,2,2,2,0),(2,2,0,2,2,2,1),
                       (2,1,1,1,1,2,0),(2,2,1,2,2,1,1)]:
            check(params)
