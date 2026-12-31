"""Whole-graph, vertex-by-vertex checks of the six model construction.

The independent evaluation uses induced subgraph recurrences and a dense
integer characteristic polynomial. The local contractions separately predict
the exact second-moment differences. Nothing is randomized.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import sys
import networkx as nx
import sympy as sp
from flint import fmpz_mat
from deletion_core import HOSTS, adjacency, evaluator, allbits
from spin_checks import spin_engine, cover_table
from rotor_lift import D, P, S
from prescribed_thresholds import (
    MODELS7,
    MODELS,
    order,
    rounds,
    profile_pair,
    make_transport,
    END,
)
from verify_seven import local as local_data
from profile_spin import fast_spin
from verify_prescribed_square import (
    cap_response,
    square_transfer,
    simple_transfer,
    paired,
    ACT,
    WEIGHTS,
)


@lru_cache(None)
def local(letter, w):
    return local_data(letter, w)[1]


def predict(limits, host, w):
    n, edges = HOSTS[host]
    z = ACT[w]
    mask = (1 << n) - 1
    if w == "M":
        m = evaluator(n, edges, "M", z)
        L = sp.Matrix([[1, z], [z, 0]])
        L0 = sp.diag(1, 0)
        F = m(mask) * paired(L) + z * m(mask ^ 1) * (
            sp.kronecker_product(L, L0) + sp.kronecker_product(L0, L)
        )
    elif w == "E":
        f = cover_table(n, edges)
        F = f(1) * paired(sp.Matrix([[1, 2], [2, 2]])) - (f(1) - f(0)) * paired(
            sp.Matrix([[0, 1], [1, 1]])
        )
    else:
        W = WEIGHTS[w]
        F = sp.zeros(4)
        for u in range(mask + 1):
            y = z ** u.bit_count()
            for a, b in edges:
                y *= W[u >> a & 1][u >> b & 1]
            F += y * paired(sp.diag(W[u & 1][0], z * W[u & 1][1]))
    x = sp.Matrix(cap_response(END, w)[0])
    h = (D.T * x)[0] * P * x
    y = h
    for name in reversed("".join(rounds(*limits))):
        y = local(name, w) * y
    return (D.T * F * D)[0] * (h.T * S.T * F * S * y)[0]


def spectral_lead(limits):
    signs = {
        "M": (9, 4),
        "I": (7, -2),
        "D": (12, -6),
        "E": (8, -1),
        "U": (26, 4),
        "Z": (26, -4),
        "P": (28, 16),
        "J": (32, 4),
    }
    i, j = 8, -2
    for letter in "".join(rounds(*limits)):
        n, c = signs[letter]
        i += n
        j *= c
    return i, j


def engine(graph):
    n, E = graph
    full = (1 << n) - 1
    adj = adjacency(n, E)
    i = evaluator(n, E, "I", 1)
    spin = spin_engine(n, E, capacity=100000, cut_y=2)
    general = fast_spin(n, E, ACT["full"], WEIGHTS["full"])

    @lru_cache(100000)
    def m(u):
        if not u:
            return 1
        b = u & -u
        r = u ^ b
        if u.bit_count() > 5:
            todo = seen = b
            while todo:
                a = todo & -todo
                h = adj[a.bit_length() - 1] & r & ~seen
                seen |= h
                todo = (todo ^ a) | h
            if seen != u:
                return m(seen) * m(u ^ seen)
        return 3 * (m(r) + sum(m(r ^ t) for t in allbits(adj[b.bit_length() - 1] & r)))

    def query(deleted, active):
        u = full ^ sum(1 << a for a in deleted)
        out = {}
        if "M" in active:
            out["M"] = m(u)
        if "I" in active:
            out["I"] = i(u)
        if active & {"ind", "cut", "E"}:
            out["cut"], out["ind"], out["E"] = spin(u)
        if "full" in active:
            out["full"] = general(u)
        if "D" in active:
            p = {v: j for j, v in enumerate(a for a in range(n) if a not in deleted)}
            A = fmpz_mat(len(p), len(p))
            for a, b in E:
                if a in p and b in p:
                    A[p[a], p[b]] = A[p[b], p[a]] = 1
            out["D"] = tuple(reversed(tuple(map(int, A.charpoly()))))
        return out

    query.clear = lambda: (
        spin.clear(),
        general.clear(),
        m.cache_clear(),
        i.cache_clear(),
    )
    return query


def check(limits, host="point"):
    G, H = profile_pair(*limits, host=host)
    n = G[0]
    assert H[0] == n == order(*limits) + HOSTS[host][0] - 1
    if host == "point":
        for _, edges in (G, H):
            T = nx.Graph(edges)
            assert (
                nx.is_biconnected(T)
                and T.degree(0) == 2
                and max(dict(T.degree()).values()) <= 3
            )
    thresholds = dict(zip(MODELS7, limits))
    if host == "isolates":
        thresholds["E"] += 1
    f, g = engine(G), engine(H)
    move = make_transport(limits)
    for j in range(max(thresholds.values()) + 1):
        keep = {w for w, k in thresholds.items() if k > j}
        test = {w for w, k in thresholds.items() if k == j}
        counts = {w: (Counter(), Counter()) for w in test}
        for u in combinations(range(n), j):
            u = frozenset(u)
            v = move(u)
            assert move(v) == u and len(v) == j
            a, b = f(u, keep | test), g(v, keep | test)
            for w in keep:
                assert a[w] == b[w], (limits, j, u, v, w, a[w], b[w])
            for w in test:
                counts[w][0][a[w]] += 1
                counts[w][1][b[w]] += 1
        for w, (x, y) in counts.items():
            assert sum(x.values()) == sum(y.values()) == comb(n, j) and x != y, (
                limits,
                host,
                w,
            )
            if w == "D":
                from verify_prescribed_graphs import lead

                assert lead(x, y) == spectral_lead(limits), (
                    limits,
                    host,
                    lead(x, y),
                    spectral_lead(limits),
                )
                continue
            gap = sum(k * k * v for k, v in x.items()) - sum(
                k * k * v for k, v in y.items()
            )
            if w == "M":
                gap = sp.Rational(gap, 9 ** (n - j))
            expected = predict(
                limits, ("edge" if host == "isolates" and w == "E" else host), w
            )
            assert gap == expected and gap != 0, (limits, host, w, gap, expected)
    print(
        "PASS",
        limits,
        host,
        "word",
        "".join(rounds(*limits)) or "(empty)",
        "n",
        n,
        "card counts",
        [comb(n, j) for j in range(max(thresholds.values()) + 1)],
        len(limits),
        "gaps predicted exactly (spectral leading term)",
        flush=True,
    )
    f.clear()
    g.clear()


if __name__ == "__main__":
    if "--seven" in sys.argv:
        for v in [(1, 1, 0, 1, 1, 1, 0), (1, 1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 0)]:
            check(v)
        check((1, 1, 0, 1, 1, 1, 0), "triangle")
        raise SystemExit
    for v in [
        (0, 0, 0, 0, 0, 0),
        (0, 0, 0, 1, 0, 0),
        (1, 1, 1, 1, 0, 0),
        (1, 1, 0, 1, 1, 1),
        (1, 0, 1, 0, 0, 1),
        (1, 1, 0, 1, 1, 0),
        (1, 1, 1, 1, 1, 1),
    ]:
        check(v)
    check((1, 1, 0, 0, 0, 1), "isolates")
    check((1, 1, 1, 1, 1, 0), "triangle")
    check((1, 1, 1, 1, 1, 1), "split")
    if "--extended" in sys.argv:
        for v in [
            (2, 1, 0, 2, 1, 1),
            (2, 1, 0, 1, 1, 2),
            (2, 2, 0, 2, 2, 1),
            (2, 1, 2, 1, 1, 0),
        ]:
            check(v)
        check((1, 1, 0, 1, 1, 1), "isolates")
