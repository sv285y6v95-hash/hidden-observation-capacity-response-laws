"""A four-port chain. The left join is subdivided and rooted, even for k=2."""
from deletion_core import CAP, C8, ROTOR, adjacency, coalesce
BLOCK=(((7,11),(6,11),(4,11),(5,10),(3,10),(1,10),(4,9),
        (3,9),(3,8),(2,8),(2,7),(0,7),(1,6),(0,5)),(0,4,1,8))
BLOCK8=(((4,7),(3,7),(2,7),(3,6),(1,6),(2,5),(0,5),(1,4),(0,4)),(0,3,1,2))
ROTATION=(1,4,5,7,8,6,9,10,0,2,11,3)
HALF8=(3,2,1,0,7,6,5,4)

def chain(k,turn=False,host='point',cap=CAP,block=BLOCK,spaces=0,right_cap=None,initial=0):
    assert k>=2
    cursor=3
    edges=[(0,1),(0,2)]
    def join(u,v):edges.extend(zip(u,v))
    def add(E,term):
        nonlocal cursor
        ans=tuple(i+cursor for i in term)
        edges.extend((a+cursor,b+cursor) for a,b in E)
        cursor+=1+max(max(e) for e in E)
        return ans
    def spacer(pair):
        nonlocal cursor
        result=cursor,cursor+1
        cursor+=2
        join(pair,result)
        return result
    p=add(cap[0],cap[1:])
    join((1,2),p[::-1] if turn else p)
    pair=(1,2)
    for _ in range(initial):pair=spacer(pair)
    for j in range(k-2):
        a,b,c,d=add(*block)
        join(pair,(a,b))
        pair=(c,d)
        for _ in range(spaces):pair=spacer(pair)
    if right_cap is None:right_cap=cap
    join(pair,add(right_cap[0],right_cap[1:]))
    assert max(map(int.bit_count,adjacency(cursor,edges)))<=3
    return coalesce(cursor,edges,0,host)

def rotor_pair(k,**kwargs):
    return tuple(chain(k,t,**kwargs) for t in (False,True))

CAP10=(((0,4),(0,5),(0,9),(1,5),(1,6),(2,6),(2,7),(3,7),(3,8),(3,9),(4,8),(6,9)),1,4)
ROT10=(3,4,5,6,7,8,0,1,2,9)

def universal_pair(k,host='point'):
    """Orders 14*k-1 for the unextended limbs. Two extra pairs follow the rooted seam."""
    return rotor_pair(k,cap=CAP10,spaces=1,initial=2,host=host)
