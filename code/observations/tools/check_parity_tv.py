"""Exact integer regression checks for Rotor.ParityTV.

This intentionally mirrors the Lean recursion instead of using floating point.
It is a small executable companion to the kernel-checked finite identities.
"""
from itertools import product


def total_weight(a, b, f, m):
    if m == 0:
        return f(0)
    return b * total_weight(a, b, f, m - 1) + a * total_weight(
        a, b, lambda k: f(k + 1), m - 1
    )


def learn(a, b, m, r):
    return total_weight(a, b, lambda k: int(k <= r), m)


def check():
    cases = 0
    for a, b, m, r, B in product(range(4), range(1, 4), range(5), range(6), range(5)):
        total = (a + b) ** m
        hidden = learn(a, b, m, r)
        assert 0 <= hidden <= total
        assert hidden + (total - hidden) == total
        numerator = total**B - hidden**B
        assert numerator == (a + b) ** (m * B) - learn(a, b, m, r) ** B
        assert numerator >= 0
        if r == 0:
            assert hidden**B == b ** (m * B)
        if m <= B:
            assert learn(a, b, m, B) ** B == total**B
        for s in range(r, 6):
            assert learn(a, b, m, r) <= learn(a, b, m, s)
            assert total**B - learn(a, b, m, s) ** B <= numerator
        cases += 1
    print(f"PASS exact parity-TV integer checks: {cases} parameter tuples")


if __name__ == "__main__":
    check()
