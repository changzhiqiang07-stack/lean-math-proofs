"""Finite reproducibility checks for Kelly.md and Markov.md, Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import fsum, isclose, log, prod

SIGNS = (-1, 1)
C = F(6, 5)


def close(a, b):
    assert isclose(a, b, abs_tol=3e-13, rel_tol=3e-13), (a, b)


def distribution(n, hidden):
    paths = product(SIGNS, repeat=n)
    if not hidden:
        return {s: F(1, 2**n) for s in paths}
    # Average the two conditional product probabilities.
    return {s: sum(prod(F(2+h*t, 4) for t in s) for h in SIGNS)/2 for s in paths}


def evaluate(n, hidden):
    law = distribution(n, hidden)
    assert sum(law.values()) == 1
    ratios = [F(0)] * 3
    logs = []
    divergences = []
    for s, mass in law.items():
        terminal = [F(1)] + [prod(C * (1 + F(h*t, 2)) for t in s) for h in SIGNS]
        wealth = (terminal[1]+terminal[2])/2
        for i in range(3):
            ratios[i] += mass*terminal[i]/wealth
        density = mass * 2**n
        if hidden:
            assert wealth == C**n * density
        logs.append(float(mass)*log(wealth))
        divergences.append(float(mass)*log(density))
    # For a concave log payoff, these directional inequalities certify
    # global optimality over the simplex, without discretizing weights.
    assert ratios[0] <= 1 and ratios[1:] == [1, 1]
    return fsum(logs)/n, fsum(divergences)/n


def conditional_information(k):
    # I(S_k ; S_{k+1} | S_1,...,S_{k-1}), directly from four marginals.
    joint = distribution(k+1, True)
    past = distribution(k-1, True)
    shorter = distribution(k, True)
    terms = []
    for s, p in joint.items():
        ratio = p*past[s[:-2]]/(shorter[s[:-1]]*shorter[s[:-2]+s[-1:]])
        terms.append(float(p)*log(ratio))
    return fsum(terms)


def check_all_horizons():
    previous_iid, previous_regime = None, None
    weighted = 0.0
    print(" n    independent    hidden sign     KL/n")
    for n in range(1, 11):
        iid, zero = evaluate(n, False)
        regime, entropy = evaluate(n, True)
        close(zero, 0.0)
        close(regime-log(C), entropy)
        if n > 1:
            assert iid < previous_iid and regime > previous_regime
            weighted += (n-1)*conditional_information(n-1)
            close(regime-previous_regime, weighted/(n*(n-1)))
        previous_iid, previous_regime = iid, regime
        print(f"{n:2d}   {iid:.10f}   {regime:.10f}   {entropy:.10f}")


def check_common_multiplier():
    # Removing the sure one-period gain, using independent common shocks.
    values = (F(4, 5), F(12, 5))
    assert sum(1/c for c in values)/2 == F(5, 6)
    assert (7*values[0]+values[1])/8 == 1
    for n in range(1, 6):
        for hidden in (True, False):
            law = distribution(n, hidden)
            derivatives = [F(0)] * 3
            for s, mass in law.items():
                for shocks in product(values, repeat=n):
                    gross = [F(1)] + [prod(c*(1+F(h*t, 2))
                                          for c, t in zip(shocks, s))
                                      for h in SIGNS]
                    split = (gross[1]+gross[2])/2
                    if hidden:
                        assert split == prod(shocks)*mass*2**n
                    for i in range(3):
                        derivatives[i] += mass*gross[i]/(2**n*split)
            assert max(derivatives) == 1 and derivatives[1:] == [1, 1]
    print("PASS risky common multiplier, horizons 1 through 5.")


def check_markov():
    for k in range(1, 1000):
        theta = F(k, 1000)
        eps = theta / 16
        terms = []
        divergence = []
        for s, t in product(SIGNS, repeat=2):
            density = 1 + theta*s*t
            mass = density/4
            inverse = (1+F(s, 2))*(1+F(t, 2))
            ratio = 1 + eps*(inverse-1)
            terms.append(float(mass)*log(ratio)/2)
            divergence.append(float(mass)*log(density)/2)
            if theta <= F(1, 4):
                wealth = 1-4*theta + 2*theta*sum(
                    (1+F(h*s, 2))*(1+F(h*t, 2)) for h in SIGNS)
                assert wealth == density
        assert 0 < 39*theta**2/8192 <= fsum(terms) <= fsum(divergence) <= theta**2/2
    print("PASS 999 persistence levels, 250 feasible density portfolios.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    check_all_horizons()
    check_common_multiplier()
    check_markov()
