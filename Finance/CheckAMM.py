"""Exact tests for the governance examples in AMM.md. Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def gains(t, points, reported_average, outsider_average):
    honest = t * sum(points) / len(points) + (1 - t) * outsider_average
    altered = t * reported_average + (1 - t) * outsider_average
    delta = [abs(p - honest) - abs(p - altered) for p in points]
    square = [(p - honest)**2 - (p - altered)**2 for p in points]
    return min(delta), min(square), sum(square) / len(points)


def limits(t, bound):
    return 2*t*(1-t)*bound, 4*t*(1-t)**2*bound**2/(2-t)


def sharp_examples():
    count = 0
    for n in range(2, 26):
        for k in range(1, n):
            t = Q(k, n)
            for bound in [Q(1, 4), Q(1), Q(7, 3)]:
                distance, square = limits(t, bound)
                x = (2*t-1)*bound
                y = t*bound/(2-t)
                assert -bound < x < bound and 0 < y < bound
                assert gains(t, (x,), bound, -bound)[0] == distance > 0
                assert gains(t, (y,), bound, -bound)[1] == square > 0
                count += 1
    print(f"PASS {count} parameter pairs, both sharp examples per pair.")


def finite_grid():
    values = [Q(i, 2) for i in range(-2, 3)]
    count = 0
    for k in range(1, 7):
        t = Q(k, 7)
        max_gain, max_square = limits(t, Q(1))
        for points in combinations_with_replacement(values, 2):
            for reports in combinations_with_replacement(values, 2):
                for outsider in values:
                    g, s, avg = gains(t, points, sum(reports) / 2, outsider)
                    assert g <= max_gain and s <= avg <= max_square
                    count += 1
    print(f"PASS {count} collinear profiles and reports with two equal subgroups.")


def three_assets():
    # The square of a two-bloc geometric mean ratio is the product
    # of the two submitted ratios. Normalizing constants cancel.
    equal = (1, 1, 1)
    outside = (1, 4, 2)
    altered = (4, 1, 2)
    for i, j in product(range(3), repeat=2):
        target = Q(equal[i], equal[j])**2
        honest = Q(equal[i], equal[j]) * Q(outside[i], outside[j])
        new = Q(altered[i], altered[j]) * Q(outside[i], outside[j])
        assert new == target
        if i != j:
            assert honest != target
    print("PASS three-asset example, all nine ordered ratios.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are enabled.")
    sharp_examples()
    finite_grid()
    three_assets()
