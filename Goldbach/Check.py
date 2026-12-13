"""Reproduce the integer examples in this directory using Python 3.10+.

No network, third-party packages, Lean outputs or precomputed prime tables.
The infinite statements in the notes do not follow from these checks.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod


def primes_up_to(bound: int) -> list[int]:
    sieve = bytearray([1]) * (bound + 1)
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            for j in range(p * p, bound + 1, p):
                sieve[j] = 0
    return [p for p in range(2, bound + 1) if sieve[p]]


def check_suffixes(primes: set[int]) -> None:
    # The last occurrence of a minimum gives one convenient certificate.
    records = []
    best = 1025
    for n in range(1024, 3, -2):
        smaller = [p for p in range(2, n // 2 + 1) if p in primes and n - p in primes]
        if len(smaller) < best:
            best = len(smaller)
            records.append((n, best))
        if n == 992:
            print("Smaller endpoints at 992:", smaller)
    expected = [
        (12, 1), (68, 2), (128, 3), (152, 4), (188, 5), (332, 6),
        (398, 7), (488, 9), (632, 10), (692, 11), (992, 13), (998, 17),
        (1022, 18), (1024, 22),
    ]
    assert records[::-1] == expected
    print("Suffix thresholds (last start, minimum):", records[::-1])


def check_switches(primes: set[int]) -> None:
    n = 332
    original = {x: n - x for x in range(2, n - 1)}
    modified = original.copy()
    prime_pairs = [(x, y) for x, y in original.items() if x <= y and x in primes and y in primes]
    partners = [(85, 247), (145, 187), (9, 323), (111, 221), (33, 299), (115, 217)]
    for (a, b), (x, y) in zip(prime_pairs, partners, strict=True):
        assert x + y == n and gcd(x, y) == 1
        assert x not in primes and y not in primes
        modified[a], modified[y] = y, a
        modified[x], modified[b] = b, x
    assert Counter(original.values()) == Counter(modified.values())
    assert all(modified[y] == x for x, y in modified.items())
    assert [x for x, y in modified.items() if x == y] == [n // 2]
    assert not any(x in primes and y in primes for x, y in modified.items())
    assert sum(x + y != n for x, y in modified.items()) == 24

    def histogram(table: dict[int, int], d: int) -> Counter:
        view = {
            x: tuple(k for k in range(2, min(x, d + 1)) if x % k == 0 and d % k == 0)
            for x in table
        }
        return Counter((view[x], view[y]) for x, y in table.items())

    for d in range(1, 35):
        assert histogram(original, d) == histogram(modified, d)
    assert histogram(original, 35) != histogram(modified, 35)
    print("332: six unordered prime pairs, 24 changed rows, first different histogram at 35")


def check_blocks(primes: list[int]) -> None:
    n = 10**10
    lower = [3389, 293, 53, 13, 5, 3]
    upper = [100001] + lower[:-1]
    for lo, hi in zip(lower, upper):
        block = [p for p in primes if lo <= p < hi]
        passed = prod(p - (1 if n % p == 0 else 2) for p in block)
        total = prod(block)
        assert 0 < 2 * passed < total
        print(f"Block [{lo}, {hi - 1}]: {len(block)} primes, pass rate {passed / total:.8f}")
    assert prod(lower) == 10262417295 > n


def check_integral_constant() -> None:
    radius = Fraction(31, 100)
    lower = (
        8 * radius**2
        + Fraction(32, 3) * radius**4
        + 54 * (radius - Fraction(1, 6)) ** 3
    )
    assert lower == Fraction(38487109, 37500000) > Fraction(102, 100)
    print("Exact lower bound from the integrated minorant:", lower)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are checked.")
    prime_list = primes_up_to(100000)
    check_suffixes(set(prime_list))
    check_switches(set(prime_list))
    check_blocks(prime_list)
    check_integral_constant()
