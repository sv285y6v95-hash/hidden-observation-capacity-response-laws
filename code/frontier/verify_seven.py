"""Seventh coordinate, evaluated over exact integers and rational numbers."""

import networkx as nx
import sympy as sp
from flint import fmpz_poly, fmpz_mat
from prescribed_thresholds import (
    P9,
    Z11,
    J40,
    END,
    CAPS,
    HALF7,
    FILTERS7,
    MODULES7,
    CORES,
    rounds,
    order,
    profile_pair,
)
from verify_prescribed_square import (
    JOBS,
    simple_transfer,
    square_transfer,
    cap_response,
)
from profile_spin import fast_cap
from functools import lru_cache


@lru_cache(None)
def local(letter, w):
    if letter == "J":
        return square_transfer(J40, w, w in FILTERS7[letter], response=fast_cap)
    if letter in CAPS:
        return square_transfer(CAPS[letter], w, w in FILTERS7[letter])
    return simple_transfer(letter, w)


def det(E, excluded):
    n = 1 + max(max(e) for e in E)
    p = {x: i for i, x in enumerate(x for x in range(n) if x not in excluded)}
    A = fmpz_mat(len(p), len(p))
    for i, j in E:
        if i in p and j in p:
            A[p[i], p[j]] = A[p[j], p[i]] = 1
    return fmpz_poly(list(reversed(list(A.charpoly()))))


def first(f):
    return next((j, int(v)) for j, v in enumerate(f) if v)


def spectral():
    E, r, s = J40
    x = fmpz_poly([0, 1])
    p = det(E, [])
    pr = det(E, [r])
    ps = det(E, [s])
    fr = p - x * x * pr
    fs = p - x * x * ps
    N2 = pr * ps - p * det(E, [r, s])
    assert first(fr - fs) == (8, 2)
    assert first(N2) == (8, 1)
    Z = x**16 * N2 * (fr**2 - fs**2)
    E, (a, b, c, d) = MODULES7["J"]
    D = -x * x * (det(E, [b, d]) - det(E, [b, c]))
    assert Z == D and first(D) == (32, 4)
    print(
        "PASS spectral via Schur complement and direct characteristic polynomials",
        first(D),
    )


def check():
    E, ports = MODULES7["J"]
    G = nx.Graph(E)
    flip = HALF7["J"]
    assert len(G) == 176 and len(G.edges) == len(E)
    assert all(flip[flip[i]] == i and G.degree(i) + int(i in ports) <= 3 for i in G)
    assert all(G.has_edge(flip[i], flip[j]) for i, j in E)
    assert [flip[i] for i in ports] == [ports[k ^ 1] for k in range(4)]
    assert nx.is_biconnected(G.subgraph(range(CORES["J"])))
    assert nx.is_biconnected(nx.Graph(J40[0]))
    spectral()
    for w in JOBS + ("full",):
        for cap in [P9, Z11]:
            assert fast_cap(cap, w) == cap_response(cap, w)
        X, _ = fast_cap(J40, w)
        assert (X[1] == X[2]) == (w != "full")
        for letter in ["J"] if w != "full" else MODULES7:
            val, K = local(letter, w)
            s = sp.sign(K[0, 0])
            assert s and all(s * x > 0 for x in K)
            assert (val == 0) == (w in FILTERS7[letter])
            print(
                "PASS",
                letter,
                w,
                "sign of odd eigenvalue",
                sp.sign(val),
                "lift all entries of sign",
                s,
                flush=True,
            )
    assert cap_response(END, "full")[0] == (9265, 14542, 14330, 22492)
    for v in [
        (1, 1, 0, 1, 1, 1, 0),
        (3, 2, 1, 1, 1, 2, 0),
        (9, 4, 5, 6, 4, 7, 2),
        (8, 8, 8, 8, 8, 8, 0),
    ]:
        blocks = rounds(*v)
        for i, w in enumerate(["M", "I", "D", "E", "ind", "cut", "full"]):
            assert [sum(w in FILTERS7[letter] for letter in g) for g in blocks] == [
                int(j < v[i]) for j in range(len(blocks))
            ]
        for n, edges in profile_pair(*v):
            assert n == order(*v)
            T = nx.Graph(edges)
            assert nx.is_biconnected(T) and max(dict(T.degree()).values()) <= 3
        print("PASS", v, blocks, n, "vertices", flush=True)


if __name__ == "__main__":
    check()
