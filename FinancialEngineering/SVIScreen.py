"""Single-slice SVI convexity screen using exact rational Bernstein bounds."""

import argparse
import heapq
from fractions import Fraction as Q
from math import comb, lcm


class Inconclusive(Exception):
    """A finite computation could not certify the claim."""


class Preconditions(Exception):
    """The parameters violate a condition of the screen."""


# Coefficients in increasing powers of v. The arrays may have trailing zeros.
def add(*terms):
    out = [0] * max(map(len, terms))
    for term in terms:
        for i, value in enumerate(term):
            out[i] += value
    return out


def mul(*terms):
    out = [1]
    for term in terms:
        if isinstance(term, (int, Q)):
            out = [term*x for x in out]
            continue
        product = [0] * (len(out) + len(term) - 1)
        for i, x in enumerate(out):
            for j, y in enumerate(term):
                product[i + j] += x*y
        out = product
    return out


def deflate(poly, sign):
    """Remove an exact factor 1-sign*v at a saturated endpoint."""
    result = [poly[0]]
    for x in poly[1:-1]:
        result.append(x + sign*result[-1])
    if poly[-1] + sign*result[-1] != 0:
        raise ArithmeticError("endpoint cancellation failed")
    return result


def polynomials(alpha, b, rho, mu):
    if not (b > 0 and -1 < rho < 1 and b*(1 + abs(rho)) <= 2):
        raise Preconditions("Require b>0, |rho|<1 and b*(1+|rho|)<=2.")
    if alpha < 0 and alpha**2 >= b**2 * (1-rho**2):
        raise Preconditions("The normalized variance minimum is not positive.")

    # l=2v/D, sqrt(1+l^2)=R/D. Then N=n/D and N'=d/R.
    D, R, twice_v = [1, 0, -1], [1, 0, 1], [0, 2]
    n = add(mul(alpha, D), mul(b, rho, twice_v), mul(b, R))
    d = mul(b, add(mul(rho, R), twice_v))
    e = add(twice_v, mul(mu, D))
    factors = []
    remaining = D
    for sign in (1, -1):
        factor = add(mul(4, n, R), mul(-1, d, add(mul(2, e), mul(sign, n))))
        if b*(1 + sign*rho) == 2:
            if alpha <= 2*sign*mu:
                raise Preconditions("Saturated wing violates the open shift interval.")
            factor = deflate(factor, sign)
            remaining = deflate(remaining, sign)
        factors.append(factor)
    u = add(mul(d, d, R), mul(-2, b, n, D, D))
    numerator = mul(4, n, remaining, u)
    denominator = mul(R, *factors)
    return factors, numerator, denominator


def controls(polys, direction):
    """Convert p(direction*t), 0<=t<=1, to common-degree Bernstein form."""
    n = max(map(len, polys)) - 1
    rows = []
    for poly in polys:
        scaled = [Q(x) * direction**i / comb(n, i) for i, x in enumerate(poly)]
        rows.append([sum(comb(i, j)*x for j, x in enumerate(scaled[:i+1]))
                     for i in range(n + 1)])
    scale = lcm(*(x.denominator for row in rows for x in row))
    return [tuple(int(x*scale) for x in row) for row in rows]


def split(row):
    """de Casteljau subdivision. Both children are scaled by 2^degree."""
    left, right = [], []
    while row:
        shift = len(row) - 1
        left.append(row[0] << shift)
        right.append(row[-1] << shift)
        row = [x+y for x, y in zip(row, row[1:])]
    return tuple(left), tuple(reversed(right))


MAX_DEPTH = 240
MAX_NODES = 5000


def certify_positive(row):
    work = [(row, 0)]
    visited = 0
    while work:
        current, depth = work.pop()
        visited += 1
        if min(current[0], current[-1]) <= 0:
            raise Preconditions("A Fukasawa factor is nonpositive at a sampled point.")
        if min(current) > 0:
            continue
        if depth >= MAX_DEPTH or visited > MAX_NODES:
            raise Inconclusive("Could not certify a strictly positive Fukasawa factor.")
        work.extend((child, depth + 1) for child in split(current))


def maximum(num, den, tol):
    """Enclose the supremum on one closed half of the v interval."""
    # At v=+/-1 the continuous extension is zero or a positive wing limit.
    best = Q(num[-1], den[-1])
    active = []
    pending = [(num, den, 0)]
    visited = 0
    while True:
        while pending:
            p, q, depth = pending.pop()
            visited += 1
            if visited > MAX_NODES or depth > MAX_DEPTH:
                raise Inconclusive("Enclosure budget exhausted.")
            if min(q) > 0:
                ratios = [Q(x, y) for x, y in zip(p, q)]
                best = max(best, ratios[0], ratios[-1])
                heapq.heappush(active, (-max(ratios), depth, p, q))
            else:
                pending.extend((a, b, depth + 1) for a, b in zip(split(p), split(q)))
        upper = -active[0][0]
        if upper - best <= tol:
            return best, upper
        _, depth, p, q = heapq.heappop(active)
        pending.extend((a, b, depth + 1) for a, b in zip(split(p), split(q)))


def screen(alpha, b, rho, mu, sigma, digits=10):
    """Supply integers or Fractions, never binary floating-point input."""
    if not all(isinstance(x, (int, Q)) for x in (alpha, b, rho, mu, sigma)):
        raise TypeError("Use integers or fractions.Fraction values.")
    if sigma <= 0 or not 1 <= digits <= 24:
        raise Preconditions("Require sigma>0 and 1<=digits<=24.")
    factors, num, den = polynomials(alpha, b, rho, mu)
    for direction in (-1, 1):
        for row in controls(factors, direction):
            certify_positive(row)
    tol = Q(1, 10**digits)
    wings = [maximum(*controls([num, den], direction), tol) for direction in (-1, 1)]
    low, high = map(max, zip(*wings))
    status = "PASS" if sigma >= high else "FAIL" if sigma < low else "UNDECIDED"
    return status, wings, (low, high)


def decimal_bound(value, digits, upper):
    scale = 10**digits
    rounded = -((-value)*scale // 1) if upper else value*scale // 1
    integer, decimals = divmod(rounded, scale)
    return f"{integer}.{decimals:0{digits}d}"


def interval(pair, digits):
    left = decimal_bound(pair[0], digits, False)
    right = decimal_bound(pair[1], digits, True)
    return f"[{left}, {right}]"


def rational(value):
    # Fractions, integers and ordinary decimals are exact. Bound input size.
    if len(value) > 96 or any(c not in "+-0123456789./" for c in value):
        raise argparse.ArgumentTypeError("Use an integer, decimal or fraction.")
    try:
        return Q(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError("Invalid rational number.") from exc


def self_test():
    # Two saturated endpoints and precisely binding sigma.
    status, wings, both = screen(1, 2, 0, 0, 2)
    assert status == "PASS" and both == (2, 2) and wings == [(2, 2), (2, 2)]
    assert screen(1, 2, 0, 0, Q(1999, 1000))[0] == "FAIL"
    # A single saturated wing, checked against the analytic limit.
    args = (1, Q(4, 3), Q(1, 2), Q(1, 8), 3)
    _, wings, _ = screen(*args)
    assert wings[1][0] == Q(8, 3)
    mirrored = screen(1, Q(4, 3), Q(-1, 2), Q(-1, 8), 3)
    assert mirrored[1] == wings[::-1]
    # A strict, skewed smile and two choices of the variance scale.
    strict = (Q(1, 10), Q(1, 2), Q(-3, 10), Q(1, 10))
    passed = screen(*strict, 1)
    failed = screen(*strict, Q(1, 100))
    assert passed[0] == "PASS" and failed[0] == "FAIL" and passed[1] == failed[1]
    assert all(0 < lo <= hi <= lo + Q(1, 10**10) for lo, hi in passed[1])
    near = Q("0.12355390515")
    assert screen(*strict, near)[0] == "UNDECIDED"
    assert screen(*strict, near, 18)[0] in ("PASS", "FAIL")
    # A positive minimum that violates the Fukasawa conditions.
    for invalid in [(Q(-99, 100), 1, 0, 0, 1), (1, 2, 0, Q(1, 2), 2)]:
        try:
            screen(*invalid)
        except Preconditions:
            continue
        raise AssertionError("Infeasible input accepted.")
    print("PASS SVI screen: strict, saturated, reflected and excluded examples.")
    print("Strict example: left", interval(passed[1][0], 10),
          "right", interval(passed[1][1], 10))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--digits", type=int, default=10)
    for key in ("alpha", "b", "rho", "mu", "sigma"):
        parser.add_argument("--" + key, type=rational)
    args = parser.parse_args()
    if args.self_test:
        if not __debug__:
            parser.error("Run tests without the -O option.")
        self_test()
        return
    params = (args.alpha, args.b, args.rho, args.mu, args.sigma)
    if None in params:
        parser.error("Provide --alpha --b --rho --mu --sigma, or --self-test.")
    try:
        status, wings, both = screen(*params, digits=args.digits)
    except Preconditions as exc:
        print("PRECONDITION FAILED:", exc)
        return
    except Inconclusive as exc:
        print("UNDECIDED:", exc)
        return
    print("Open Fukasawa interval: certified.")
    for name, pair in zip(("Left", "Right", "Required"), [*wings, both]):
        print(name, "sigma bound", interval(pair, args.digits))
    print("Single-slice convexity:", status, "at sigma =", args.sigma)


if __name__ == "__main__":
    main()