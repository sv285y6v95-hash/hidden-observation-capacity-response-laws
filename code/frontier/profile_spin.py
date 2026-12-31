"""Exact partition sums on the double cap, with component splitting.

At each step u and v indicate assigned exterior sites in state 0 and 1
that can still interact with one of the remaining vertices.
"""

from functools import lru_cache
from deletion_core import allbits, adjacency, evaluator
from verify_prescribed_square import ACT, WEIGHTS


def fast_spin(n, E, x, W):
    adj = adjacency(n, E)

    @lru_cache(100000)
    def frontier(m):
        out = 0
        for b in allbits(m):
            out |= adj[b.bit_length() - 1]
        return out & ~m

    def ev(m, u=0, v=0):
        if not m:
            return 1
        b = frontier(m)
        return f(m, u & b, v & b)

    @lru_cache(100000)
    def f(m, u, v):
        b = m & -m
        todo = seen = b
        while todo:
            h = todo & -todo
            add = adj[h.bit_length() - 1] & m & ~seen
            seen |= add
            todo = (todo ^ h) | add
        if seen != m:
            return ev(seen, u, v) * ev(m ^ seen, u, v)
        rest = m ^ b
        a = adj[b.bit_length() - 1]
        p = (a & u).bit_count()
        q = (a & v).bit_count()
        return W[0][0] ** p * W[0][1] ** q * ev(rest, u | b, v) + x * W[1][0] ** p * W[
            1
        ][1] ** q * ev(rest, u, v | b)

    ev.clear = lambda: (frontier.cache_clear(), f.cache_clear())
    return ev


def fast_cap(cap, w):
    E, r, s = cap
    n = 1 + max(max(e) for e in E)
    full = (1 << n) - 1
    if w == "M" or w == "I":
        f = evaluator(n, E, w, ACT[w])

        def one(m):
            return tuple(
                0 if w == "M" and m & z else f(full ^ (m | z))
                for z in (0, 1 << s, 1 << r, (1 << r) | (1 << s))
            )

        clear = f.cache_clear
    elif w == "E":
        ev = fast_spin(n, E, -1, ((1, 1), (1, 2)))

        def e(m):
            return (-1) ** (n - m.bit_count()) * ev(full ^ m)

        def one(m):
            def v(z):
                if m & z:
                    return 0
                a = z
                y = e(m)
                while a:
                    y += e(m | a)
                    a = (a - 1) & z
                return y

            return tuple(v(z) for z in (0, 1 << s, 1 << r, (1 << r) | (1 << s)))

        clear = ev.clear
    else:
        ev = fast_spin(n + 2, E + ((r, n), (s, n + 1)), ACT[w], WEIGHTS[w])

        def one(m):
            both = 3 << n
            return tuple(ev(full ^ m, both ^ (a << n), a << n) for a in [0, 2, 1, 3])

        clear = ev.clear
    c = one(0)
    vs = [one(1 << i) for i in range(n)]
    clear()
    return c, vs
