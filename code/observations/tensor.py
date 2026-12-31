"""Small, exact binary factor elimination for graph responses.

Each factor is keyed by named binary variables.  Table indices are big-endian.
No numerical approximation, sampling, polynomial interpolation or graph
isomorphism heuristic is used.
"""
from functools import lru_cache
from math import prod
from itertools import product

@lru_cache(maxsize=10000)
def indices(order, scope):
    positions = [len(order)-order.index(x)-1 for x in scope]
    return tuple(sum(((mask>>j)&1)<<(len(scope)-1-i) for i,j in enumerate(positions))
                 for mask in range(1<<len(order)))

def factor(scope, fun):
    return tuple(scope), tuple(fun(*a) for a in product((0,1),repeat=len(scope)))

def join(fac, order):
    table = [1]*(1<<len(order))
    for vs,values in fac:
        table = [x*values[j] for x,j in zip(table,indices(order,vs))]
    return table

@lru_cache(maxsize=128)
def strategy(scopes, keep):
    """Minimize intermediate scope, using degree only for a tiebreak."""
    scopes = [set(s) for s in scopes]
    active = set().union(*scopes).difference(keep)
    result = []
    while active:
        def key(x):
            hits = [s for s in scopes if x in s]
            return len(set().union(*hits)),len(hits),x
        x = min(active,key=key)
        hits = [s for s in scopes if x in s]
        rest = set().union(*hits)-{x}
        scopes = [s for s in scopes if x not in s]+[rest]
        result.append((x,tuple(sorted(rest))))
        active.remove(x)
    return result

def contract(factors, keep):
    order = strategy(tuple(vs for vs,_ in factors),keep)
    for x,vs in order:
        hit = [f for f in factors if x in f[0]]
        reduced = join(hit,vs+(x,))
        factors = [f for f in factors if x not in f[0]]
        factors.append((vs,tuple(a+b for a,b in zip(reduced[::2],reduced[1::2]))))
    return join(factors,keep)

WEIGHTS = {
    'I':(1,((1,1),(1,0))),
    'ind':(2,((1,1),(1,2))),
    'cut':(2,((1,2),(2,1))),
    'full':(2,((1,2),(2,3))),
}
def response(module,w,deleted=(),spin=None,matching=(1,3),cover=(1,1),internal=False):
    """Return 16 entries. If internal, spin labels condition both pairs *inside*.
    For M entries are scaled by denominator^(number of edges+2).
    An absent right spin is encoded as 0. This only represents deletion on a
    direct join when the first row of W is neutral. Never used otherwise.
    """
    edges,ports = module
    n = max(max(e) for e in edges)+1
    dead = set(deleted)
    fs = []
    if w in ('M','E'):
        num,den = matching if w=='M' else cover
        incident=[[] for _ in range(n)]
        for i,(u,v) in enumerate(edges):
            fs.append(((i,),(den,num)))
            incident[u].append(i)
            incident[v].append(i)
        keep=tuple(range(len(edges),len(edges)+4))
        for i,v in zip(keep,ports):
            incident[v].append(i)
        for i in keep[2:]:
            fs.append(((i,),(den,num)))
        for v,inc in enumerate(incident):
            def allowed(*a):
                if v in dead:return int(sum(a)==0)
                return int(sum(a)<=1 if w=='M' else sum(a)>0)
            fs.append(factor(inc,allowed))
    else:
        x,W = WEIGHTS[w] if spin is None else spin
        for v in range(n):
            fs.append(((v,),(1,0 if v in dead else x)))
        def interaction(u,v):
            return ((u,v),(1,1,1,1) if {u,v}&dead else tuple(W[0])+tuple(W[1]))
        fs.extend(interaction(u,v) for u,v in edges)
        if internal:
            keep=tuple(ports)
        else:
            fs.extend([interaction(n,ports[0]),interaction(n+1,ports[1])])
            keep=(n,n+1,*ports[2:])
    return contract(fs,keep)

def graph_spin(n, edges, live, x,W):
    alive=set(live)
    factors=[((v,),(1,x)) for v in alive]
    factors.extend(((i,j),tuple(W[0])+tuple(W[1])) for i,j in edges if {i,j}<=alive)
    return contract(factors,())[0]
