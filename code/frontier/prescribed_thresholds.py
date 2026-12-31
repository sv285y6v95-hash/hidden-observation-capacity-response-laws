"""Biconnected subcubic graphs with independently prescribed deletion thresholds."""

from deletion_core import adjacency, coalesce, C8
from parity_network import WORDS
from rotor_chain import BLOCK8, HALF8

END = (((0, 1), (0, 2), (1, 2), (2, 3)), 0, 3)
M15 = (
    (
        (8, 14),
        (2, 14),
        (0, 14),
        (7, 13),
        (5, 13),
        (3, 13),
        (6, 12),
        (4, 12),
        (1, 12),
        (6, 11),
        (2, 11),
        (0, 11),
        (5, 10),
        (4, 10),
        (3, 9),
        (2, 9),
        (1, 8),
        (0, 7),
    ),
    (6, 7, 8, 9),
)
D14 = (
    tuple((2 * j + b, 6 + i) for i, w in enumerate(WORDS) for j, b in enumerate(w))
    + ((4, 10), (5, 13), (10, 11), (10, 12), (11, 12), (12, 13)),
    (0, 1, 2, 3),
)
MODULES = {"M": M15, "I": BLOCK8, "D": D14}
HALF = {
    "M": (11, 3, 14, 1, 5, 4, 7, 6, 9, 8, 10, 0, 13, 12, 2),
    "I": HALF8,
    "D": (1, 0, 3, 2, 4, 5, 9, 8, 7, 6, 10, 11, 12, 13),
}
ORDER = "MID"


def grouped(a, b, c):
    limits = (a, b, c)
    assert min(limits) >= 0
    return [
        "".join(w for w, n in zip(ORDER, limits) if i < n) for i in range(max(limits))
    ]


def graph(
    word, reverse=False, host="point", ends=END, with_parts=False, modules=MODULES
):
    e = [(0, 1), (0, 2)]
    cur = 3
    parts = []

    def append(E, ports):
        nonlocal cur
        size = 1 + max(max(edge) for edge in E)
        e.extend((cur + l, cur + r) for l, r in E)
        v = tuple(cur + i for i in ports)
        cur += size
        return v

    p = append(ends[0], ends[1:])
    e.extend(zip((1, 2), p[::-1] if reverse else p))
    prev = (1, 2)
    for letter in word:
        start = cur
        a, b, c, d = append(*modules[letter])
        parts.append(tuple(range(start, cur)))
        e.extend(zip(prev, (a, b)))
        prev = (c, d)
    p = append(ends[0], ends[1:])
    e.extend(zip(prev, p))
    assert max(map(int.bit_count, adjacency(cur, e))) <= 3
    G = coalesce(cur, e, 0, host)
    return (G, parts) if with_parts else G


def pair(a, b, c, host="point"):
    word = "".join(grouped(a, b, c))
    return tuple(graph(word, reverse, host) for reverse in (False, True))


def transport(a, b, c, deleted):
    """Involution preserving every card invariant whose threshold exceeds len(deleted)."""
    groups = grouped(a, b, c)
    j = len(deleted)
    if j >= len(groups):
        return frozenset(deleted)
    word = "".join(groups)
    _, parts = graph(word, with_parts=True)
    perm = {1: 2, 2: 1}
    cursor = 0
    for group in groups[: j + 1]:
        nxt = cursor + len(group)
        if all(set(deleted).isdisjoint(piece) for piece in parts[cursor:nxt]):
            return frozenset(perm.get(i, i) for i in deleted)
        for r in range(cursor, nxt):
            perm.update(zip(parts[r], (parts[r][i] for i in HALF[word[r]])))
        cursor = nxt
    raise AssertionError("j+1 groups were all hit by only j deletions")


def first_term(w, a, b, c):
    if w == "M":
        return 4 + 5 * a + 4 * b + 6 * c, -2 * (-2) ** a * 2**c
    if w == "I":
        return 5 + 5 * a + 5 * b + 6 * c, 2 * (-1) ** a
    if w == "D":
        return 8 + 9 * a + 7 * b + 12 * c, -2 * 4**a * (-2) ** b * (-6) ** c
    raise ValueError(w)


E12 = (
    (
        (5, 11),
        (3, 11),
        (2, 11),
        (6, 10),
        (4, 10),
        (3, 10),
        (4, 9),
        (2, 9),
        (3, 8),
        (1, 8),
        (2, 7),
        (0, 7),
        (1, 6),
        (0, 5),
    ),
    (4, 9, 5, 8),
)
MODULES4 = dict(MODULES, E=E12)
HALF4 = dict(HALF, E=(1, 0, 10, 11, 9, 8, 7, 6, 5, 4, 2, 3))


def rounds4(a, b, c, e):
    counts = a, b, c, e
    assert min(counts) >= 0
    return [
        "".join(w for w, n in zip("MIDE", counts) if i < n) for i in range(max(counts))
    ]


def pair4(a, b, c, e, host="point"):
    word = "".join(rounds4(a, b, c, e))
    return tuple(graph(word, rev, host, modules=MODULES4) for rev in (False, True))


def first_term4(w, a, b, c, e):
    n, s = first_term(w, a, b, c)
    return n + e * (8 if w == "D" else 4), s * (-1) ** e


# Four parallel paths between the corners of a square, with a two-terminal
# graph inserted in each path. The two extra vertices on every free strand
# lie outside the core. The core size is 8+4*len(cap vertices).

P9 = (
    (
        (0, 4),
        (0, 5),
        (0, 8),
        (1, 5),
        (1, 6),
        (1, 8),
        (2, 6),
        (2, 7),
        (3, 7),
        (3, 8),
        (4, 7),
    ),
    3,
    5,
)
Z11 = (
    (
        (0, 5),
        (0, 6),
        (1, 5),
        (1, 7),
        (2, 6),
        (2, 8),
        (3, 7),
        (3, 9),
        (4, 8),
        (4, 9),
        (4, 10),
        (5, 10),
        (6, 10),
        (7, 9),
    ),
    0,
    1,
)
CAPS = {"U": C8, "Z": Z11, "P": P9}


def square_module(cap, spacers=2):
    edges, r, s = cap
    width = 2 + max(max(e) for e in edges)
    e = []
    flip = [1, 0, 3, 2]
    for h in range(4):
        i, j = divmod(h, 2)
        start = 4 + width * h
        opposite = 4 + width * (3 - h)
        flip.extend(range(opposite, opposite + width))
        a, b = (r, s) if i == j else (s, r)
        e.extend((start + x, start + y) for x, y in edges)
        last = start + width - 1
        e.extend([(i, start + a), (start + b, last), (last, j + 2)])
    ports = (0, 1, 2, 3)
    size = len(flip)
    for _ in range(spacers):
        start = len(flip)
        nex = tuple(range(start, start + 4))
        flip.extend(start + (i ^ 1) for i in range(4))
        e.extend(zip(ports, nex))
        ports = nex
    return (tuple(e), ports), tuple(flip), size


MODULES6 = MODULES4.copy()
HALF6 = HALF4.copy()
CORES = {k: len(perm) for k, perm in HALF4.items()}
for name, cap in CAPS.items():
    MODULES6[name], HALF6[name], CORES[name] = square_module(cap)
MODELS = ("M", "I", "D", "E", "ind", "cut")
FILTERS = {
    "M": {"M"},
    "I": {"I"},
    "D": {"D"},
    "E": {"E"},
    "U": {"M", "I", "E", "ind", "cut"},
    "Z": {"M", "I", "E", "ind"},
    "P": {"M", "cut"},
}


def rounds6(a, b, c, e, h, g):
    """Thresholds for matching, independent sets, adjacency, edge covers, induced edges, cut."""
    if min(a, b, c, e, h, g) < 0 or h > min(a, b, e) or g > a:
        raise ValueError("infeasible thresholds")
    result = []
    for j in range(max(a, b, c, e, h, g)):
        word = "U" if j < min(h, g) else ("Z" if j < h else ("P" if j < g else ""))
        for w, lim in zip("MIDE", (a, b, c, e)):
            if j < lim and all(w not in FILTERS[l] for l in word):
                word += w
        assert word
        result.append(word)
    return result


def order6(a, b, c, e, h, g):
    return (
        11
        + 15 * (a - max(h, g))
        + 8 * (b - h)
        + 14 * c
        + 12 * (e - h)
        + 48 * min(h, g)
        + 60 * max(h - g, 0)
        + 52 * max(g - h, 0)
    )


def pair6(a, b, c, e, h, g, host="point"):
    word = "".join(rounds6(a, b, c, e, h, g))
    return tuple(graph(word, rev, host, modules=MODULES6) for rev in (False, True))


def make_transport(limits):
    """Compile the common deletion bijection, which fixes all host vertices.

    Host vertices do not count towards hits on modules. The returned involution
    preserves all still-required invariants, even with off-root host isolates.
    """
    groups = rounds(*limits)
    word = "".join(groups)
    _, parts = graph(word, with_parts=True, modules=MODULES7)
    index = {}
    flip = {1: 2, 2: 1}
    h = 0
    for j, group in enumerate(groups):
        for w in group:
            part = parts[h]
            flip.update(zip(part, (part[i] for i in HALF7[w])))
            index.update((v, j) for v in part)
            h += 1

    def move(u):
        u = frozenset(u)
        hits = {index[i] for i in u if i in index}
        if len(hits) == len(groups):
            return u
        t = 0
        while t in hits:
            t += 1
        return frozenset(
            flip[i] if i in (1, 2) or index.get(i, t) < t else i for i in u
        )

    return move


def double_cap():
    """Parallel composition via a CFI piece and a B8 marker."""
    edges = list(D14[0][:12])
    n = 10

    def attach(cap):
        nonlocal n
        E, a, b = cap
        edges.extend((i + n, j + n) for i, j in E)
        ports = n + a, n + b
        n += 1 + max(max(t) for t in E)
        return ports

    for i, cap in enumerate([Z11, P9]):
        edges.extend(zip((2 + 2 * i, 3 + 2 * i), attach(cap)))
    a, b = attach(C8)
    edges.extend([(0, n), (1, n + 1), (a, n), (b, n + 1)])
    assert n == 38
    return tuple(edges), n, n + 1


J40 = double_cap()
MODULES7 = MODULES6.copy()
HALF7 = HALF6.copy()
MODULES7["J"], HALF7["J"], CORES["J"] = square_module(J40)
FILTERS7 = {k: set(v) for k, v in FILTERS.items()}
FILTERS7["J"] = set(FILTERS["U"])
FILTERS7["U"].add("full")
MODELS7 = MODELS + ("full",)


def rounds(a, b, c, e, h, g, q=None):
    """Optionally prescribe a seventh threshold for the full spin polynomial."""
    if q is None:
        q = min(h, g)
    if not 0 <= q <= min(h, g):
        raise ValueError("infeasible full-spin threshold")
    seq = rounds6(a, b, c, e, h, g)
    return [w if i < q else w.replace("U", "J") for i, w in enumerate(seq)]


def order(a, b, c, e, h, g, q=None):
    if q is None:
        q = min(h, g)
    rounds(a, b, c, e, h, g, q)
    return order6(a, b, c, e, h, g) + 128 * (min(h, g) - q)


def profile_pair(a, b, c, e, h, g, q=None, host="point"):
    word = "".join(rounds(a, b, c, e, h, g, q))
    return tuple(graph(word, rev, host, modules=MODULES7) for rev in (False, True))
