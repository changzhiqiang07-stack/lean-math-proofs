"""Certified enclosures of Pareto(1/2) payment tails, without sampling.

The sum and maximum of the other losses are bounded over each box in
the unit cube. The incumbent's independent coordinate is integrated
out analytically. All endpoints and square-root roundings are rational.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt

PRECISION = 10**12


def root_floor(x):
    return isqrt(x.numerator * PRECISION**2 // x.denominator)


def loss_boxes(scale, k):
    # None denotes +infinity at the measure-zero endpoint U=0.
    numerator = scale * k**2
    return [(F(numerator, (i+1)**2), F(numerator, i**2) if i else None)
            for i in range(k)]


def enclose(incumbent, others, x, k):
    if not others or incumbent <= 0 or min(others) <= 0 or x < 0 or k < 1:
        raise ValueError("positive scales, at least one other loss and nonnegative level required")
    lower = upper = 0
    for box in product(*(loss_boxes(c, k) for c in others)):
        lows, highs = zip(*box)
        if None in highs:
            # Upper bound the probability using the smallest possible maximum.
            threshold_low = max(incumbent, *lows)
        else:
            threshold_low = max(incumbent, *lows, x-sum(highs))
            threshold_high = max(incumbent, *highs, x-sum(lows))
            lower += root_floor(F(incumbent) / threshold_high)
        upper += min(PRECISION, 1 + root_floor(F(incumbent) / threshold_low))
    denominator = PRECISION * k**len(others)
    return F(lower, denominator), F(upper, denominator)


def show(name, interval):
    # Round OUTWARD to six decimal places for display.
    lo, hi = interval
    def display(integer):
        a, b = divmod(integer, 10**6)
        return f"{a}.{b:06d}"
    print(name, "[" + display(lo*10**6 // 1) + ", " + display(-(-hi*10**6 // 1)) + "]")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    for a, b, x in [(1, 1, 4), (1, 9, 25), (9, 1, 25), (1, 9, 6), (1, 1, 100)]:
        assert x >= 2*a
        exact_square = F(a*(x-b), x*x) if x >= 2*b else F(a, 4*b)
        interval = enclose(a, [b], x, 4096)
        lo, hi = interval
        assert lo**2 <= exact_square <= hi**2
        show(f"pair a={a}, b={b}, x={x}", interval)
    # For each of three incumbents compare the whole pool against BOTH
    # possible single-entrant subpools and the original individual tail.
    for a, b, c in [(1, 4, 9), (4, 1, 9), (9, 1, 4)]:
        small = [enclose(a, [j], 25, 4096) for j in (b, c)]
        full = enclose(a, [b, c], 25, 256)
        show(f"three a={a}, others=({b},{c}), x=25", full)
        for lo, hi in small:
            assert full[1] < lo and hi**2 < F(a, 25)
    # Shared ranks shifted by 1/10: sqrt(1/2) - 1/10 > 1/2.
    assert F(1, 2) > (F(1, 2) + F(1, 10))**2
    print("PASS closed forms, six strict enlargements and the dependence example.")


if __name__ == "__main__":
    main()
