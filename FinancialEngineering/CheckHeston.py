"""Reproduce Heston.md and sample the companion transforms. Standard library only."""

import cmath
import math
from fractions import Fraction as Q


def moment_counterexample():
    # Alternating Taylor sums enclose exp(-1). The variance increases with r.
    r_hi = sum(Q((-1)**k, math.factorial(k)) for k in range(21))
    r_lo = r_hi - Q(1, math.factorial(21))
    assert Q(1, 3) < r_lo < r_hi < 1
    low, high = ((-1 + 4*r - r*r)/5 for r in (r_lo, r_hi))
    assert Q(1, 25) < low and high - low < Q(1, 10**18)
    print(f"PASS exact moment obstruction: variance {float(low):.10f} > 0.04 (rounded).")


def laguerre(p, x, degree):
    b = [Q(1), p + x]
    for n in range(1, degree):
        b.append(((2*n+p+x)*b[n] - (n+p-1)*b[n-1])/(n+1))
    assert min(b) > 0
    differences = [b[n]**2 - b[n-1]*b[n+1] for n in range(1, degree)]
    assert 2*differences[0] == (p+x-1)**2 - (1-p)
    for n in range(1, degree-1):
        assert (n+2)*differences[n] == (b[n+1]-b[n])**2 + (n+p-1)*differences[n-1]
    return b, differences


def check_coefficients():
    count = 0
    total = 0
    degree = 32
    for j in range(1, 10):
        root = Q(j, 10)
        p = 1 - root**2
        threshold = 1 - p + root
        m = math.ceil(1/p)
        block = [Q(1, math.factorial(n)) for n in range(degree+1)]
        for k in (Q(0), Q(1, 2), Q(1), Q(11, 10), Q(2)):
            _, diffs = laguerre(p, k*threshold, degree)
            assert (min(diffs) >= 0) == (k >= 1)
            count += 1
        for i in range(1, m):
            seq, _ = laguerre(p, i*threshold, degree)
            block = [sum(block[n-k]*seq[k]*i**k for k in range(n+1))
                     for n in range(degree+1)]
        assert all(block[n]**2 >= block[n-1]*block[n+1] for n in range(1, degree))
        assert m*p >= 1
        total += 1
    print(f"PASS {count} exact Turan tests through degree {degree}, {total} block convolutions.")


def frequency(h, j):
    # The root of w*cot(w) = -h. Its monotonicity fixes the bisection direction.
    lo, hi = (j-0.5)*math.pi, j*math.pi
    for _ in range(55):
        w = (lo+hi)/2
        if w/math.tan(w) > -h:
            lo = w
        else:
            hi = w
    return (lo+hi)/2


def check_spectrum():
    # t=c=1. Compare the spectral sums to the affine transform at q=0 and q=1.
    tests = 0
    terms = 1024
    for p in (0.25, 0.55, 0.95):
        m = math.ceil(1/p)
        cutoff = 1-p + math.sqrt(1-p)
        v = (2/3)*(4*m*m-1)*cutoff
        for h in (0.01, 0.5, 8, 40):
            modes = []
            for j in range(1, terms+1):
                w = frequency(h, j)
                beta = w*w+h*h
                ell = 2*v*w*w/(1+h/beta)
                modes.append((beta, ell))
                if j % m == 0:
                    for slow, noncentral in modes[j-m:j-1]:
                        assert noncentral/(beta-slow) >= cutoff
            spectral_mean = math.fsum(p/b + l/(b*b) for b, l in modes)
            kernel = -math.expm1(-2*h)/(2*h)
            mean = v*kernel + p*(1-kernel)/(2*h)
            z = math.sqrt(1+h*h)
            s = math.sinh(z)/z
            d = math.cosh(z)+h*s
            log_laplace = p*(h-math.log(d)) - v*s/d
            estimate = math.fsum(-p*math.log1p(1/b)-l/(b*(1+b)) for b, l in modes)
            # Each omitted term is bounded by (p+2v)/((j-1/2)*pi)^2.
            tail = (p+2*v)/(math.pi**2*(terms-0.5))
            assert -1e-10 <= mean-spectral_mean <= tail+1e-10
            assert -1e-10 <= estimate-log_laplace <= tail+1e-10
            tests += 1
    print(f"PASS {tests} floating-point comparisons, {terms} spectral modes each.")


def transform_derivatives(p, v, lam, x, radius, steps=320):
    # Bromwich integration on Re u = 0 in CIRUniform.md. The exponential
    # tilt cancels in the ratio. Integrate the conjugate pair together.
    values = [[], [], [], []]
    for j in range(steps+1):
        u = 1j * j * radius / steps
        z = cmath.sqrt(u)
        s = cmath.sinh(z)/z if j else 1
        c = cmath.cosh(z)
        d = lam*c+(1-lam)*s
        a = lam*u*s+(1-lam)*c
        b = p*(s-c)/d+v/d**2
        # Follow the continuous branch by using the exponential expression.
        if j:
            rho = (lam*z-(1-lam))/(lam*z+(1-lam))
            log_d = z + cmath.log((lam+(1-lam)/z)/2) + cmath.log(1+rho*cmath.exp(-2*z))
        else:
            log_d = 0
        f = cmath.exp(u*x-p*log_d-v*a/d)
        weight = 0.5 if j in (0, steps) else 1
        for dest, part in zip(values, (f, f*b, u*f, u*f*b)):
            dest.append(weight*part.real)
    f, n, df, dn = map(math.fsum, values)
    return n/f, (dn*f-df*n)/f**2


def check_inversions():
    # Numerical diagnostics only. Double the cutoff and halve the spacing.
    cases = 0
    for p, v, lam in [(0.75, 0, 1), (0.4, 0.01, 0.99), (0.99, 0.2, 0.5),
                      (0.95, 0.1, 0), (1, 0, 0), (0.85, 1, 0.1)]:
        for x in (0.1, 0.25, 0.55):
            a = transform_derivatives(p, v, lam, x, 6000, 30000)
            b = transform_derivatives(p, v, lam, x, 12000, 120000)
            assert abs(a[0]-b[0]) < 1e-6 and abs(a[1]-b[1]) < 1e-5, (p,v,lam,x,a,b)
            assert b[1] > 0
            if lam == 1 and v == 0:
                # The centered transform subtracts p.
                assert abs(b[0]+p-2*x) < 1e-8 and abs(b[1]-2) < 1e-7
            cases += 1
    print(f"PASS {cases} numerical inversion comparisons, including lambda=0 and the linear case.")


if __name__ == "__main__":
    moment_counterexample()
    check_coefficients()
    check_spectrum()
    check_inversions()
