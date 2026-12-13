"""Exact rational checks and threshold enclosures for the examples in Wings.md."""

from dataclasses import dataclass
from fractions import Fraction as F


@dataclass(frozen=True)
class Smile:
    alpha: F
    b: F
    rho: F
    mu: F

    def reflect(self):
        return Smile(self.alpha, self.b, -self.rho, -self.mu)

    def slope(self):
        return self.b * (1 + self.rho)


@dataclass(frozen=True)
class Point:
    ell: F
    n: F
    first: F
    growth: F
    value: F
    derivative_sign: F


def evaluate(smile, t):
    """Evaluate using t=r+ell so both r and ell are rational."""
    assert isinstance(t, F) and t >= 1
    ell = (t - 1 / t) / 2
    r = (t + 1 / t) / 2
    b, mu = smile.b, smile.mu
    n = smile.alpha + b * (smile.rho * ell + r)
    first = b * (smile.rho + ell / r)
    second = b / r**3
    third = -3 * b * ell / r**5

    # Compute the derivative directly in ell, independently of the H test.
    a = 1 - (ell + mu) * first / (2 * n)
    da = ((ell + mu) * (first**2 - n * second) - n * first) / (2 * n**2)
    g1 = a**2 - first**2 / 16
    dg1 = 2 * a * da - first * second / 8
    g2 = second - first**2 / (2 * n)
    dg2 = third - first * second / n + first**3 / (2 * n**2)
    assert a > abs(first) / 4 and g1 > 0
    if g2 >= 0:
        return None
    assert first > 0
    value = -g2 / (2 * g1)
    derivative_sign = g2 * dg1 - g1 * dg2

    w = 2 * n * second / first**2
    g = 1 - w
    z = ell * n / (r**2 * first)
    p = 2 * z - g
    scale = n / (b * r)
    assert 0 < w < 1 and 2 * p > w * scale
    x = 4 / first - 2 * (ell + mu) / n
    j = 2 * g / first
    q = w * (3 * z - g) / g
    test = 2 * j - (1 + q) * x - (1 - q) / x
    assert x > 1 and 2 * q > w
    assert value == 4 * g / (n * (x**2 - 1))
    assert derivative_sign / (2 * g1**2) == -value * first / n * x * test / (x**2 - 1)

    dp = g**2 / 2 - w * p - p**2 / 2 + w * scale
    dq = -g * q / 2 + 3 * (w * dp - p * q) / (2 * g)
    remainder = 2 * q - w * (1 + q) / 2 - dq
    lam = 3 * w * p / (2 * g)
    assert remainder > 0
    assert remainder == (
        w**2 / 4 + lam + (4 - w) * lam**2 / (3 * w)
        + 3 * w * (2 * p - w * scale) / (2 * g)
    )
    return Point(ell, n, first, g, value, derivative_sign)


def wing(smile):
    """Rigorous bounds for one wing, using the written theorem."""
    assert smile.b > 0 and abs(smile.rho) < 1
    assert max(smile.slope(), smile.reflect().slope()) <= 2
    # Sufficient for these examples because N-(ell+mu)N' is positive.
    assert smile.alpha > 2 * abs(smile.mu)
    if smile.slope() == 2:
        limit = 2 / (smile.alpha - 2 * smile.mu)
        previous = 0
        for exponent in range(1, 27):
            point = evaluate(smile, F(2**exponent))
            if point is not None:
                assert previous < point.value < limit and point.derivative_sign > 0
                previous = point.value
        assert previous > 0
        return limit, limit

    low, high = F(1), F(2)
    for _ in range(80):
        right = evaluate(smile, high)
        if right is not None and right.derivative_sign <= 0:
            break
        high *= 2
    else:
        raise AssertionError("failed to bracket the maximum")
    for _ in range(65):
        midpoint = (low + high) / 2
        point = evaluate(smile, midpoint)
        if point is None or point.derivative_sign > 0:
            low = midpoint
        else:
            high = midpoint
    left = evaluate(smile, low)
    right = evaluate(smile, high)
    assert left.derivative_sign > 0 >= right.derivative_sign
    assert right.ell - left.ell < F(1, 10**12)

    # On the bracket g, N, N' increase. Bound the two terms of x separately.
    x_min = 4 / right.first - 2 * max(0, right.ell + smile.mu) / left.n
    assert x_min > 1
    upper = 4 * right.growth / (left.n * (x_min**2 - 1))
    lower = max(left.value, right.value)
    assert 0 <= upper - lower < F(1, 10**10)
    return lower, upper


def report(name, smile):
    right = wing(smile)
    left = wing(smile.reflect())
    scale = 10**8
    lo = int(scale * max(left[0], right[0]))
    hi = -((-scale * max(left[1], right[1])) // 1)
    print(f"{name}: sigma threshold in [{lo}, {hi}] / {scale}")
    return left, right


if __name__ == "__main__":
    symmetric = report("symmetric", Smile(F(1), F(1), F(0), F(0)))
    assert symmetric[0] == symmetric[1]
    report("skewed", Smile(F(1), F(1, 2), F(-3, 10), F(1, 10)))
    report("near saturation", Smile(F(1), F(4, 3) * F(999999, 1000000), F(1, 2), F(1, 5)))
    single = report("one saturated", Smile(F(1), F(4, 3), F(1, 2), F(1, 5)))
    assert single[1] == (F(10, 3), F(10, 3))
    double = report("both saturated", Smile(F(1), F(2), F(0), F(1, 5)))
    assert double == ((F(10, 7), F(10, 7)), (F(10, 3), F(10, 3)))
    print("PASS 10 wings, direct derivative identities and threshold bounds.")
