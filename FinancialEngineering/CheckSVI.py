"""Exact rational checks for SVI.md. Requires Python 3.10 or later."""

from fractions import Fraction as Q


def samples(rho, h, b, alpha, t, u):
    """Evaluate the original wing constraints at two rational coordinates."""
    bounds = []
    for sign, v in ((1, t), (-1, u)):
        c = (1 + v**2) / (1 - v**2)
        s = 2 * v / (1 - v**2)
        ell = (sign*s - rho*c) / h
        root = (c - sign*rho*s) / h
        assert root > 0 and root**2 == 1 + ell**2
        variance = alpha + b*(rho*ell + root)
        derivative = b*(rho + ell/root)
        assert sign * derivative > 0 and variance > 0
        bounds.append(2*variance/derivative - ell - sign*variance/2)
    return bounds[0] - bounds[1]


def required_gap(rho, B, t, u):
    """Return the gap and slope in the formula for h*(L_plus - L_minus)."""
    denominator = 1/t + t + 1/u + u - B
    right = (B + 2*rho - 2*t)*t**2 / (1 - t**2)
    left = (B - 2*rho - 2*u)*u**2 / (1 - u**2)
    return (right + left)/denominator, denominator


def check_shape(rho, h, b):
    assert h > 0 and h**2 + rho**2 == 1
    assert b > 0 and b*(1 + abs(rho)) <= 2
    B = b*h**2
    T = B + 2*abs(rho)
    assert 0 < B <= T <= 2
    upper = T**4/(8 + T**3)
    symmetric = 54*B**4/((64 - 9*B**2)*(64 - 3*B**2))
    corners = [(3*B/8, 3*B/8), (T/4, T/8) if rho >= 0 else (T/8, T/4)]
    for index, (t, u) in enumerate(corners):
        gap, slope = required_gap(rho, B, t, u)
        if index == 0:
            assert gap == symmetric
        else:
            assert gap >= T**4/1152
        assert 0 < gap <= upper
        # Test both sides of the computed exclusion point and exact equality.
        for factor in (Q(1, 2), Q(1), Q(2)):
            alpha = b*h*(gap*factor - 1)
            width = samples(rho, h, b, alpha, t, u)
            assert h*width == slope*gap*(factor - 1)
    for i in range(1, 10):
        for j in range(1, 10):
            t, u = Q(i, 10), Q(j, 10)
            gap, slope = required_gap(rho, B, t, u)
            assert slope > 0 and gap <= upper
            assert h*samples(rho, h, b, Q(0), t, u) == slope*(1-gap)


def main():
    count = 0
    for index in range(-12, 13):
        r = Q(index, 13)
        rho, h = 2*r/(1 + r**2), (1 - r**2)/(1 + r**2)
        for j in (1, 3, 5, 7, 9, 10):
            check_shape(rho, h, Q(j, 5)/(1 + abs(rho)))
            count += 1
    print(f"PASS {count} shapes with rational square roots including wing limits.")
    print(f"PASS {count*6} exclusion checks and {count*81} two-point identities.")
    gap, _ = required_gap(Q(0), Q(1), Q(3, 8), Q(3, 8))
    assert gap == Q(54, 3355)
    width = samples(Q(0), Q(1), Q(1), Q(-99, 100), Q(3, 8), Q(3, 8))
    print(f"b=1, rho=0: normalized floor at least {gap}.")
    print(f"alpha=-0.99: conflicting shift bounds, width {width}.")
    assert width < 0


if __name__ == "__main__":
    main()