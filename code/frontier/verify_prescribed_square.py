"""Finite certificates for the six-coordinate realization theorem.

Only tiny graphs are enumerated. Every sign is obtained over the rationals.
An optional independent FLINT computation checks the spectral factors on
the complete 48-, 52- and 60-vertex modules.
"""

from collections import Counter
from itertools import product
from math import prod
import sys
import sympy as sp
import networkx as nx
from deletion_core import cap_tables
from spin_checks import edge_tables, spin_tables
from prescribed_thresholds import CAPS, HALF6, CORES, FILTERS, END, MODULES4, MODULES6
from rotor_lift import lift, mi_blocks, D, P
from rotor_spin import configs

ACT = {"M": sp.Rational(1, 3), "I": 1, "E": 1, "ind": 2, "cut": 2, "full": 2}
WEIGHTS = {
    "I": ((1, 1), (1, 0)),
    "ind": ((1, 1), (1, 2)),
    "cut": ((1, 2), (2, 1)),
    "full": ((1, 2), (2, 3)),
}
JOBS = ("M", "I", "E", "ind", "cut")


def paired(A):
    return sp.kronecker_product(A, A)


def step(w):
    z = ACT[w]
    if w == "M":
        return sp.Matrix([[1, z], [1, 0]])
    if w == "E":
        return sp.Matrix([[0, 1], [1, 1]])
    return sp.Matrix(WEIGHTS[w]) * sp.diag(1, z)


def cap_response(cap, w):
    if w == "M":
        return cap_tables(cap, w, ACT[w])
    if w == "E":
        return edge_tables(cap)
    return spin_tables(cap, ACT[w], WEIGHTS[w])


def condition(cap):
    """Difference of the two one-in/one-out counts indexed by (|S|,e(S),cut(S))."""
    E, r, s = cap
    n = 1 + max(max(e) for e in E)
    C = Counter()
    for m in range(1 << n):
        sign = (m >> r & 1) - (m >> s & 1)
        if sign:
            i = sum((m >> a & m >> b) & 1 for a, b in E)
            j = sum(((m >> a) ^ (m >> b)) & 1 for a, b in E)
            C[(m.bit_count(), i, j)] += sign

    def proj(q):
        A = Counter()
        for k, v in C.items():
            A[(k[0], k[q])] += v
        return {k: v for k, v in A.items() if v}

    return {k: v for k, v in C.items() if v}, proj(1), proj(2)


def segment(cap, w, response=cap_response):
    E, r, s = cap
    last = 1 + max(max(e) for e in E)
    c, vs = response((E + ((s, last),), r, last), w)
    return sp.Matrix(2, 2, c), [sp.Matrix(2, 2, t) for t in vs]


def around_square(w, R):
    """R is the list of 2 by 2 bridge responses in row-major order."""
    z = ACT[w]
    if w in ("M", "E"):
        ok = (lambda d: int(d <= 1)) if w == "M" else (lambda d: int(d >= 1))
        Y = [
            sp.Matrix(2, 2, lambda i, j: ok(int(b + i + j)) * z ** (i + j))
            for b in range(2)
        ]
        # One contraction per corner of the cycle L0,R0,L1,R1.
        L = [Y[i] * R[0] * Y[j] * R[2].T for i, j in product([0, 1], repeat=2)]
        H = [Y[i] * R[3] * Y[j] * R[1].T for i, j in product([0, 1], repeat=2)]
        A = sp.zeros(4, 4)
        for i, k, j, l in product(range(2), repeat=4):
            A[2 * i + k, 2 * j + l] = sp.trace(L[2 * i + j] * H[2 * k + l])
        return A * sp.diag(1, z, z, z * z)
    A = sp.zeros(4, 4)
    for i, k, j, l in product(range(2), repeat=4):
        A[2 * i + k, 2 * j + l] = (
            z ** (i + k + j + l) * R[0][i, j] * R[1][i, l] * R[2][k, j] * R[3][k, l]
        )
    return paired(sp.Matrix(WEIGHTS[w])) * A


def square_transfer(cap, w, target, spacing=2, response=cap_response):
    E, r, s = cap
    a, av = segment(cap, w, response)
    b, bv = segment((E, s, r), w, response)
    R = [a, b, b, a]
    T = around_square(w, R)
    value = (D.T * T * D)[0] / 2
    assert (value == 0) == target
    if target:
        assert a == b
        # On deleting a corner the opposite pair is still independently
        # exchangeable. Its term in the odd lift is exactly zero.
        ts = [
            around_square(w, R[:i] + [c] + R[i + 1 :])
            for i, vs in enumerate([av, bv, bv, av])
            for c in vs
        ]
    else:
        ts = [T]
    B = lift([paired(step(w))]) ** spacing
    return value, B * lift(ts) * B


def simple_transfer(name, w):
    E, ports = MODULES4[name]
    if w in ("M", "I"):
        T, ts = mi_blocks((E, ports), w, ACT[w])
    elif w == "E":
        T, ts = configs(E, ports, w)
    else:
        # Sum over all spins, retaining the values at the right ports.
        x = ACT[w]
        W = WEIGHTS[w]
        T = sp.zeros(4, 4)
        a, b, c, d = ports
        n = 1 + max(max(e) for e in E)
        for mask in range(1 << n):
            v = [(mask >> i) & 1 for i in range(n)]
            T[2 * v[a] + v[b], 2 * v[c] + v[d]] += x ** sum(v) * prod(
                W[v[i]][v[j]] for i, j in E
            )
        T = paired(sp.Matrix(W)) * T
        ts = None
    value = (D.T * T * D)[0] / 2
    assert (value == 0) == (name == w)
    return value, lift(ts if name == w else [T])


def det_polynomial(E, excluded, u):
    import flint

    verts = set(range(1 + max(max(e) for e in E))) - set(excluded)
    p = {x: i for i, x in enumerate(sorted(verts))}
    A = flint.fmpz_mat(len(p), len(p))
    for i, j in E:
        if i in p and j in p:
            A[p[i], p[j]] = A[p[j], p[i]] = 1
    return sum(int(v) * u ** (len(p) - j) for j, v in enumerate(A.charpoly()))


def spectral(cap, name, independent):
    E, r, s = cap
    n = 1 + max(max(e) for e in E)
    u = sp.Symbol("u")
    A = sp.eye(n)
    for i, j in E:
        A[i, j] = A[j, i] = -u
    p = A.det(method="domain-ge")

    def f(i):
        return p - u * u * A.minor_submatrix(i, i).det(method="domain-ge")

    N = (-1) ** (r + s) * A.minor_submatrix(r, s).det(method="domain-ge")
    diff = sp.expand(f(r) - f(s))
    assert diff != 0
    core = sp.expand(u**8 * N * N * (f(r) ** 2 - f(s) ** 2))
    total = core * u**8
    if independent:
        edges, (a, b, c, d) = MODULES6[name]
        exact = (
            -u
            * u
            * (det_polynomial(edges, [b, d], u) - det_polynomial(edges, [b, c], u))
        )
        assert sp.expand(exact - total) == 0
    print(
        "spectral",
        name,
        "difference",
        sp.factor(diff),
        "N",
        sp.factor(N),
        "odd starts",
        total.as_leading_term(u),
        "direct",
        independent,
        flush=True,
    )
    return total.as_leading_term(u)


def verify(independent):
    for name, (E, ports) in MODULES6.items():
        G = nx.Graph(E)
        flip = HALF6[name]
        assert len(G) == len(flip) and len(G.edges) == len(E)
        assert all(flip[flip[v]] == v and G.degree(v) + int(v in ports) <= 3 for v in G)
        assert tuple(flip[i] for i in ports) == tuple(ports[i ^ 1] for i in range(4))
        assert all(G.has_edge(flip[i], flip[j]) for i, j in E)
        assert nx.is_biconnected(G.subgraph(range(CORES[name])))
    print("PASS graphs, free degrees, paired involutions and connectivity")
    for name, cap in CAPS.items():
        full, ind, cut = condition(cap)
        assert (not full) == (name == "U")
        assert (not ind) == ("ind" in FILTERS[name])
        assert (not cut) == ("cut" in FILTERS[name])
        print("cap", name, "nonzero coefficients (full,ind,cut)", len(full), ind, cut)
        x = sp.Symbol("t")
        table, _ = cap_tables(cap, "M", x)
        assert sp.expand(table[1] - table[2]) == 0
        spectral(cap, name, independent)
    for w in JOBS:
        x = sp.Matrix(cap_response(END, w)[0])
        H = (D.T * x)[0] * (P * x)
        assert all(v > 0 for v in x) and x[1] != x[2]
        print("model", w, "end", list(x), "H", H.T, flush=True)
        for name in MODULES6:
            target = w in FILTERS[name]
            val, K = (
                square_transfer(CAPS[name], w, target)
                if name in CAPS
                else simple_transfer(name, w)
            )
            sign = sp.sign(K[0, 0])
            assert sign and all(sign * x >= 0 for x in K), (name, w, K)
            print(
                name,
                w,
                "mark" if target else "pass",
                "odd",
                val if name in MODULES4 else sp.sign(val),
                "K sign",
                sign,
                "zeros",
                sum(int(x == 0) for x in K),
                flush=True,
            )


if __name__ == "__main__":
    verify("--independent" in sys.argv)
