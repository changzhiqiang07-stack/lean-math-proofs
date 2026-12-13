"""Finite checks for the written combinatorial argument in A403164.md.

Run with Python 3.10 or newer. No dependencies or network access required.
These checks exercise the decomposition. They do not prove the formula
for unbounded n.
"""

from bisect import bisect_left
from collections import Counter
from itertools import combinations
from math import comb


def contains_123(values: list[int | None]) -> bool:
    """Does the assigned subsequence already contain a 3-term rise?"""
    tails = []
    for value in values:
        if value is None:
            continue
        index = bisect_left(tails, value)
        if index == 2:
            return True
        if index == len(tails):
            tails.append(value)
        else:
            tails[index] = value
    return False


def enumerate_cycles(n: int) -> Counter[int]:
    """Construct every eligible permutation, grouped by 3-cycle count."""
    counts = Counter()
    values: list[int | None] = [None] * n

    def visit(unused: tuple[int, ...], triangles: int) -> None:
        if not unused:
            counts[triangles] += 1
            return
        # An increasing cycle of length at least 4 contains 123.
        # Taking the smallest unused label first avoids duplicate orders.
        for length in range(1, min(len(unused), 3) + 1):
            for tail in combinations(unused[1:], length - 1):
                cycle = (unused[0],) + tail
                for i, value in zip(cycle, cycle[1:] + cycle[:1]):
                    values[i] = value
                if not contains_123(values):
                    rest = tuple(i for i in unused if i not in cycle)
                    visit(rest, triangles + int(length == 3))
                for i in cycle:
                    values[i] = None

    visit(tuple(range(n)), 0)
    return counts


def catalan_power(degree: int, power: int) -> int:
    """Coefficient of z^degree in C(z)^power by Lagrange inversion."""
    top = 2 * degree + power
    return power * comb(top, degree) // top


def class_coefficients(n: int) -> Counter[int]:
    """Extract coefficients separately from the three derived series."""
    involutions = comb(n, n // 2)
    one_cycle = 0
    two_cycles = 0

    # (1 + t)/(1 - t) = 1 + 2t + 2t^2 + ..., t = x^2 C / (1 - x).
    for power in range((n - 3) // 2 + 1):
        choices = 1 if power == 0 else 2
        for k in range((n - 3) // 2 - power + 1):
            remainder = n - 3 - 2 * power - 2 * k
            one_cycle += (
                choices
                * comb(remainder + power + 1, power + 1)
                * catalan_power(k, power + 1)
            )

    # x^6 C^3 / ((1-x)^2 sqrt(1-4x^2)).
    for k in range((n - 6) // 2 + 1):
        for j in range((n - 6) // 2 - k + 1):
            remainder = n - 6 - 2 * (k + j)
            two_cycles += (remainder + 1) * catalan_power(k, 3) * comb(2 * j, j)
    return Counter({0: involutions, 1: one_cycle, 2: two_cycles})


def conjectured_total(n: int) -> int:
    """Extract the coefficient from the single expression on OEIS."""
    p = [1, 3, -2, -7]
    q = [1, 1, 2, -3]

    def central(index: int) -> int:
        if index < 0 or index % 2:
            return 0
        return comb(index, index // 2)

    numerator = 0
    for i in range(n + 2):
        coefficient = sum(b * central(i - j) for j, b in enumerate(p))
        if i < len(q):
            coefficient -= q[i]
        numerator += (n + 2 - i) * coefficient
    if numerator % 2:
        raise ArithmeticError("Expected an even numerator")
    return numerator // 2


if __name__ == "__main__":
    for n in range(42):
        predicted = class_coefficients(n)
        if n <= 13:
            actual = enumerate_cycles(n)
            if actual != predicted:
                raise AssertionError((n, actual, predicted))
        total = conjectured_total(n)
        if predicted.total() != total:
            raise AssertionError((n, predicted, total))
        print(n, predicted[0], predicted[1], predicted[2], total)

