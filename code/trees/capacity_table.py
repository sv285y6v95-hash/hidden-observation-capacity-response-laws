"""Exact fair-graph extremal tables. Optional rebuild needs python-igraph and NumPy 2.

Extend each unlabelled graph by every possible last row. Canonicalization groups
extensions, while counts track the exact multiplicity in the labelled ensemble.
An independent orbit check uses the order of every automorphism group. The small
tables in examples/ are sufficient for the figures. No graph database is needed.
"""
import argparse, json, time
from collections import Counter
from pathlib import Path
from math import comb, factorial
from itertools import combinations
from functools import cache
BASE=Path(__file__).resolve().parent
OUT=BASE/'examples'/'fair_graphs.json'

@cache
def code(s):
    return {(i,j):1<<t for t,(i,j) in enumerate(combinations(range(s),2))}

def extend(graphs,s):
    import igraph as ig
    assert all(isinstance(g,tuple) for g in graphs)
    classes=Counter()
    ids=code(s)
    rows=[tuple((i,s-1) for i in range(s-1) if (mask>>i)&1) for mask in range(1<<(s-1))]
    for g,num in graphs.items():
        for row in rows:
            raw=ig.Graph(n=s,edges=g+row)
            key=raw.permute_vertices(raw.canonical_permutation()).get_edgelist()
            classes[sum(ids[e] for e in key)]+=num
    out={}
    assert sum(classes.values())==1<<comb(s,2)
    for k,num in classes.items():
        cells=tuple(e for e,b in ids.items() if k&b)
        assert ig.Graph(n=s,edges=cells).count_automorphisms()*num==factorial(s)
        out[cells]=num
    return out

def census(graphs,s):
    import numpy as np
    import igraph as ig
    ids=code(s)
    enc=np.array([sum(ids[e] for e in E) for E in graphs],dtype=np.uint64)
    wt=np.array(list(graphs.values()),dtype=np.int64)
    L=comb(s,2)
    assert wt.sum()==1<<L
    hist=[]
    for r in range(s+1):
        count=np.zeros_like(enc,dtype=np.uint8)
        for A in combinations(range(s),r):
            subset=sum(ids[e] for e in combinations(A,2))
            np.maximum(count,np.bitwise_count(enc & np.uint64(subset)),out=count)
        out=np.zeros(comb(r,2)+1,dtype=np.int64)
        np.add.at(out,count,wt)
        assert sum(out)==1<<L
        if r==s: assert list(out)==[comb(L,t) for t in range(L+1)]
        if r==2: assert list(out)==[1,2**L-1]
        hist.append([int(x) for x in out])
    if s>=3:
        assert hist[3][0]==1
        # Number of labelled matchings, including the empty matching.
        assert sum(hist[3][:2])==sum(factorial(s)//(factorial(s-2*j)*2**j*factorial(j)) for j in range(s//2+1))
    return {'order':s,'unlabelled':len(graphs),'histograms':hist}

def generate(max_s):
    assert 1<=max_s<=9
    graphs={():1}
    table=[census(graphs,0)]
    start=time.monotonic()
    for s in range(1,max_s+1):
        graphs=extend(graphs,s)
        table.append(census(graphs,s))
        print(f'{s}: {len(graphs):,} orbits, {sum(graphs.values()):,} labelled graphs, '
              f'{time.monotonic()-start:.1f}s elapsed',flush=True)
    return table

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--order',type=int,default=9)
    parser.add_argument('--write',action='store_true')
    a=parser.parse_args()
    gen=generate(a.order)
    if a.write:
        OUT.write_text(json.dumps(gen,indent=1)+'\n')
    else:
        assert gen==json.loads(OUT.read_text())[:a.order+1]
        print('All rows agree with the stored table.')
