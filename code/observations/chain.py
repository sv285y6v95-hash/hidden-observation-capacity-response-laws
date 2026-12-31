"""Public construction of bounded-width, two-connected test pairs.
All vertex labels in a chain are integers starting at zero.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'frontier'))
from rotor_chain import BLOCK,CAP10,ROTATION,ROT10
from itertools import product,combinations
from collections import Counter
from math import comb
from fractions import Fraction as Q
from deletion_core import evaluator,maskdeck,HOSTS
import networkx as nx

# For each selected join, record the two disclosed pairs and the two full
# incident pieces. If h>0, extend both pairs by h vertices per strand.
def build(k,bits=(),h=0,baseflip=False):
    assert k>=4 and h>=0
    m=(k-2)//2
    bits=tuple(bits) or (0,)*m
    assert len(bits)==m and all(b in (0,1) for b in bits)
    graph=nx.Graph()
    graph.add_edges_from(((0,1),(0,2)))
    def add(data):
        E,ports=data
        i=len(graph)
        graph.add_edges_from((a+i,b+i) for a,b in E)
        return tuple(q+i for q in ports),tuple(range(i,len(graph)))
    def join(P,Q,flip=False):graph.add_edges_from(zip(P,Q[::-1] if flip else Q))
    def extend(P,step):
        for _ in range(step):
            new=(len(graph),len(graph)+1)
            join(P,new);P=new
        return P
    cap=(CAP10[0],CAP10[1:])
    left,_=add(cap)
    join(left,(1,2),baseflip)
    pieces=[add(BLOCK) for _ in range(k-2)]
    right,_=add(cap)
    join((1,2),pieces[0][0][:2])
    join(pieces[-1][0][2:],right)
    seams=[]
    for t in range(k-3):
        (A,I),(C,J)=pieces[t:t+2]
        a,b=A[2:],C[:2]
        if t%2==0:
            front=len(graph)
            a=extend(a,h)
            mid=len(graph)
            b=extend(b,h)
            seams.append((a,b,I+tuple(range(front,mid)),J+tuple(range(mid,len(graph)))))
            join(a,b,bits[t//2])
        else:join(a,b)
    assert len(graph)==12*k-1+4*m*h
    return graph,seams

def graph_value(G,dead=(),limit=5):
    """Total signless-Laplacian walk counts of orders 1,...,limit."""
    dead=set(dead)
    vertices=[v for v in G if v not in dead]
    edges=[(i,j) for i,j in G.edges() if i not in dead and j not in dead]
    x=dict.fromkeys(vertices,1)
    ans=[]
    for _ in range(limit):
        y=dict.fromkeys(vertices,0)
        for i,j in edges:
            y[i]+=x[i]+x[j]
            y[j]+=x[i]+x[j]
        x=y
        ans.append(sum(y.values()))
    return tuple(ans)

def mixed(G,u,v,limit=5):
    return [g-b-c+d for g,b,c,d in zip(*(graph_value(G,dead,limit)
                         for dead in [(),(u,),(v,),(u,v)]))]

def hidden(p,model,d=5):
    """Single-mask probability of hiding a marked join, exact for rational p."""
    q=1-p
    if model=='plain':return 2*q*q-q**4
    if model=='tube':
        assert d>0
        return 2*q*q*p**(2*d)
    if model=='moment':
        assert d>0
        return 2*q*q*p**([0,2,6,10,10][d] if d<=4 else 12)
    if model=='intermediate':return 2*q*q*p**10
    if model=='full':return 2*q*q*p**12
    raise ValueError(model)

def tv(m,c,s=1,r=0,batches=1):
    """Optimal informed total variation, with disjoint marked joins."""
    assert m>0 and s>0 and r>=0 and batches>=1 and 0<c<1
    t=c**s
    f=sum(comb(m,j)*t**j*(1-t)**(m-j) for j in range(min(r,m)+1))
    return 1-(1-f)**batches

def root_pair_check():
    from rotor_lift import sp,S,D,lift
    from rotor_spin import configs,system
    from rotor_chain import rotor_pair
    H,_,F,Fp,B=system('M')
    A,vs=configs(*BLOCK,'M')
    K=lift(vs)
    assert K==sp.Matrix([[0,348,166],[-174,0,36],[-166,-72,0]])
    assert K**3==-90700*K
    assert list(H)==[0,0,28]
    assert (H.T*Fp).is_zero_matrix
    assert [(H.T*F*K**i*H)[0] for i in range(3)]==[0,130144,9821952]
    print('PASS direct matching recurrence, initial contractions and host coefficient')
    for E,perm in ((BLOCK[0],ROTATION),(CAP10[0],ROT10)):
        assert all(tuple(sorted((perm[u],perm[v]))) in set(E) for u,v in E)
    assert all(any((w[2],w[1],w[0],w[3])==w[i:]+w[:i] for i in range(4))
        for w in product(range(2),repeat=4))
    for w in product(range(4),repeat=4):
        p=lambda z:tuple(z[a]==z[b] for a,b in combinations(range(4),2))
        assert any(p((w[2],w[1],w[0],w[3]))==p(w[i:]+w[:i]) for i in range(4))
    print('PASS rotations and all binary words and terminal partitions')
    for k,host in [(3,'point'),(3,'triangle'),(4,'point')]:
        X,Y=rotor_pair(k,host=host,cap=CAP10)
        n=X[0]
        def states(g):
            f=evaluator(*g,'M',1,capacity=700000)
            def one(j):
                return Counter(f(((1<<n)-1)^q) for q in maskdeck(n,j))
            return f,one
        f,x=states(X);g,y=states(Y)
        for j in range(k+1):
            u,v=x(j),y(j)
            assert (u==v)==(j<k)
            if j==k:
                p=evaluator(*HOSTS[host],'M',1)((1<<HOSTS[host][0])-1)
                delta=sum(a*a*b for a,b in u.items())-sum(a*a*b for a,b in v.items())
                assert delta==-2*p*p*(H.T*F*K**(k-2)*H)[0]
        f.cache_clear();g.cache_clear()
        print('PASS direct unlabelled multiset',k,host,n,'threshold cards/side',comb(n,k),'gap',delta,flush=True)

def check_witnesses():
    E=BLOCK[0]
    for f in (0,4):
        G=nx.Graph(E+((12,f),(12,13),(12,14),(15,4-f),(1,16),(8,17)))
        V=mixed(G,12,1)
        assert V==[0,0,0,8,152 if f==0 else 144]
    for h in (0,2,3,5,8):
        k=6
        for a in product((False,True),repeat=2):
            G,info=build(k,a,h)
            assert nx.is_biconnected(G) and max(dict(G.degree()).values())==3
            for idx,(u,v,X,Y) in enumerate(info):
                b=list(a);b[idx]=not b[idx]
                H,_=build(k,b,h)
                for P,R,near in ((u,Y,0),(v,X,2)):
                    dist=nx.multi_source_dijkstra_path_length(G.subgraph(R),v if P==u else u)
                    for t in P:
                        for z in R:
                            d0=dist[z]+1
                            r=h+1 if h else 5
                            first=next((j for j,(x,y) in enumerate(zip(graph_value(G,(t,z),r),graph_value(H,(t,z),r)),1) if x!=y),None)
                            if h:assert first==(d0 if d0<=r else None)
                            else:
                                axis={R[i] for i in BLOCK[1][2-near:4-near]}
                                assert first==(5 if z in axis else d0),(a,idx,t,z,d0,axis,first)
        print('PASS orientations, both sides, every opposing vertex, stub length',h,flush=True)
    for p in [Q(1,2),Q(4,5),Q(2,3)]:
        assert hidden(p,'moment',3)==hidden(p,'moment',4)==hidden(p,'intermediate')
        assert hidden(p,'moment',5)==hidden(p,'full')
        for c in [hidden(p,m) for m in ['plain','intermediate','full']]:
            assert tv(4,c,1,0)==(1-c)**4
            assert tv(4,c,3,4)==1
            assert tv(4,c,2,1)>tv(4,c,2)
    print('PASS exact probability identities')

if __name__=='__main__':
    check_witnesses()
    root_pair_check()
