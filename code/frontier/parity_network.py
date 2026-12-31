"""Subcubic parity chains. Root 0. The middle of the chain has k-2 CFI blocks."""
from deletion_core import CAP, CUBIC, ROTOR, coalesce, adjacency
from itertools import product

WORDS=tuple(a for a in product((0,1),repeat=3) if sum(a)%2==0)

def chain(k,flip=False,cap=CAP,host='point',extra=False):
    """Returns the whole graph, isolated frame with host, attachment pairs and caps."""
    assert k>=2
    edges=[(0,1),(0,2)]
    cursor=3
    blocks=[]
    pair=(1,2)
    def join(p,q):
        edges.extend(zip(p,q))
    def make_pair():
        nonlocal cursor
        cursor+=2
        return cursor-2,cursor-1
    if k==2:
        other=pair
        if extra:
            mid=make_pair()
            other=make_pair()
            join(pair,mid)
            join(mid,other)
        ports=[pair,other]
    else:
        ports=[pair]
        previous=pair
        for b in range(k-2):
            left,side,right=make_pair(),make_pair(),make_pair()
            join(previous,left)
            for w in WORDS:
                edges.extend((cursor,p[i]) for p,i in zip((left,side,right),w))
                cursor+=1
            ports.append(side)
            previous=right
        ports.append(previous)
    frame=coalesce(cursor,edges,0,host)
    groups=[]
    if cap is not None:
        E,r,s=cap
        width=1+max(max(t) for t in E)
        for i,port in enumerate(ports):
            groups.append(tuple(range(cursor,cursor+width)))
            a,b=(s,r) if flip and not i else (r,s)
            join(port,(cursor+a,cursor+b))
            edges.extend((cursor+j,cursor+l) for j,l in E)
            cursor+=width
    assert max(map(int.bit_count,adjacency(cursor,edges)))<=3
    return coalesce(cursor,edges,0,host),frame,ports,groups

def parity_pair(k,cap=CAP,host='point',extra=False):
    return tuple(chain(k,turn,cap,host,extra)[0] for turn in (False,True))
