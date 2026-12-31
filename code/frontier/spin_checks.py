"""Direct enumeration for polynomial cap data. Memoized spin summation on whole graphs."""
from collections import Counter
from functools import lru_cache
from itertools import product
from deletion_core import adjacency, allbits

def spin_tables(cap,x,W):
    E,r,s=cap
    n=1+max(max(e) for e in E)
    def response(d):
        S=((1<<n)-1)^d
        live=[(i,j) for i,j in E if not (d>>i&1 or d>>j&1)]
        out=[0,0,0,0]
        u=S
        while True:
            p=x**u.bit_count()
            for i,j in live:p*=W[u>>i&1][u>>j&1]
            for i,j in product((0,1),repeat=2):
                a=1 if d>>r&1 else W[i][u>>r&1]
                b=1 if d>>s&1 else W[j][u>>s&1]
                out[2*i+j]+=p*a*b
            if not u:break
            u=(u-1)&S
        return tuple(out)
    return response(0),[response(1<<v) for v in range(n)]

def cover_table(n,E,d=0):
    alive=((1<<n)-1)^d
    tab=Counter({0:1})
    for a,b in E:
        e=(1<<a)|(1<<b)
        if e&d:continue
        nex=tab.copy()
        for s,num in tab.items():nex[s|e]+=num
        tab=nex
    return lambda forced:0 if d&forced else sum(c for mask,c in tab.items() if (mask|forced)==alive)

def edge_tables(cap):
    E,r,s=cap
    n=1+max(max(e) for e in E)
    def response(d):
        f=cover_table(n,E,d)
        return tuple(f(b) for b in (0,1<<s,1<<r,(1<<s)|(1<<r)))
    return response(0),[response(1<<v) for v in range(n)]

def spin_engine(n,E,capacity=180000,cut_y=3):
    """Induced-subgraph sums of Zcut(2,cut_y), Ze(2,2) and Ze(-1,2).
    A state records which already assigned neighbors of the remaining
    set have spin 0 and spin 1. Deleted vertices carry neither label.
    """
    adj=adjacency(n,E)
    @lru_cache(capacity)
    def frontier(m):
        result=0
        for b in allbits(m):
            result|=adj[b.bit_length()-1]
        return result&~m
    def ev(m,u=0,v=0):
        if not m:return (1,1,1)
        boundary=frontier(m)
        return compute(m,u&boundary,v&boundary)
    @lru_cache(capacity)
    def compute(m,u,v):
        b=m&-m
        todo=seen=b
        while todo:
            h=todo&-todo
            add=adj[h.bit_length()-1]&m&~seen
            seen|=add
            todo=(todo^h)|add
        if seen!=m:
            return tuple(i*j for i,j in zip(ev(seen,u,v),ev(m^seen,u,v)))
        rest=m^b
        a=adj[b.bit_length()-1]
        z0=(a&u).bit_count()
        z1=(a&v).bit_count()
        l=ev(rest,u|b,v)
        r=ev(rest,u,v|b)
        return (cut_y**z1*l[0]+2*cut_y**z0*r[0],l[1]+(r[1]<<(1+z1)),l[2]-(r[2]<<z1))
    def query(m):
        a,b,c=ev(m)
        return (a,b,(-1)**m.bit_count()*c)
    query.clear=lambda:(frontier.cache_clear(),compute.cache_clear())
    return query
