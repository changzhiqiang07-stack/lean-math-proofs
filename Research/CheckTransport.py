"""Checks of the slow spectrum in the original boundary-phase frame.

Run with Python 3.10+ and NumPy. No diagonalization of the effective
operator enters the construction of the microscopic matrix.
"""
from collections import defaultdict
from itertools import combinations, permutations, product

import numpy as np


def cycle(rates):
    d = len(rates)
    return [(r, (r + 1) % d, int(r == d - 1), g) for r, g in enumerate(rates)]


def neutral_basis(d, n):
    # E_(a1,b1) ... E_(an,bn) has zero total diagonal charge exactly
    # when its row and column multi-indices have the same multiplicities.
    for rows in product(range(d), repeat=n):
        for cols in sorted(set(permutations(rows))):
            yield tuple(zip(rows, cols))


def exact_block(d, edges, momenta):
    basis = list(neutral_basis(d, len(momenta)))
    L = np.zeros((len(basis), len(basis)), dtype=complex)
    for tail, head, winding, rate in edges:
        for u, v, w in [(head, tail, winding), (tail, head, -winding)]:
            phase = np.exp(-1j * w * np.asarray(momenta))
            # Each row is indexed by an OUTPUT basis vector, which need
            # not be neutral. Form -g/2 times the Gram matrix one row at a time.
            rows = defaultdict(lambda: defaultdict(complex))
            for col, word in enumerate(basis):
                for j, (a, b) in enumerate(word):
                    left, right = word[:j], word[j+1:]
                    if a == v:
                        rows[left + ((u, b),) + right][col] += phase[j]
                    if b == u:
                        rows[left + ((a, v),) + right][col] -= phase[j]
            for row in rows.values():
                idx = list(row)
                values = np.array(list(row.values()))
                L[np.ix_(idx, idx)] -= (rate / 2) * np.outer(values.conj(), values)
    if not np.allclose(L, L.conj().T, atol=1e-13, rtol=0):
        raise AssertionError("non-Hermitian block")
    return L


def predicted(d, energy, clusters, q):
    # Specializations for n=2 and n=3, with d>=3 in the latter case.
    if len(q) not in (2, 3) or (len(q) == 3 and d < 3):
        raise ValueError("unsupported prediction")
    factor = -2 * d * energy / (d*d-1)
    pairs = [factor * (q[i]-q[j])**2 for i, j in combinations(range(len(q)), 2)
             if clusters[i] == clusters[j]]
    result = [0.0] + pairs
    if len(pairs) == 3:
        result.extend([sum(pairs)/2]*2)
    return np.array(sorted(result, reverse=True))


def run(label, d, edges, energy, centers, q, clusters):
    # The intended phase equivalence classes are explicit test inputs.
    # Every case here has a spanning tree of zero-winding edges.
    for i, j in combinations(range(len(q)), 2):
        same = all(abs(np.exp(1j*w*(centers[i]-centers[j])) - 1) < 1e-12
                   for _, _, w, _ in edges)
        if same != (clusters[i] == clusters[j]):
            raise AssertionError("bad cluster labels")
    target = predicted(d, energy, clusters, q)
    count = len(target)
    at_zero = np.linalg.eigvalsh(exact_block(d, edges, centers))
    if np.count_nonzero(abs(at_zero) < 1e-9) != count or at_zero[-1] > 1e-9:
        raise AssertionError("kernel mismatch at the center")
    errors = []
    for eps in (0.08, 0.04, 0.02, 0.01):
        k = np.array(centers) + eps*np.array(q)
        eigs = np.linalg.eigvalsh(exact_block(d, edges, k))[::-1]
        scaled = eigs[:count]/eps**2
        errors.append(np.max(np.abs(scaled - target)))
        if eigs[0] > 1e-9 or eigs[count] >= -1e-6:
            raise AssertionError("unexpected spectrum")
    if errors[-1] > 1e-4 or errors[-1] >= 0.03 * errors[0]:
        raise AssertionError((label, errors))
    def fmt(x):
        return ", ".join(f"{a:.8f}" for a in x)

    print(f"{label}  dim={len(at_zero)}  slow={count}")
    print("  limit    ", fmt(target))
    print("  eps=.01  ", fmt(scaled))
    print("  max errors (.08, .04, .02, .01)", " ".join(f"{e:.5g}" for e in errors))


def series(rates):
    return 1 / sum(1/g for g in rates)


if __name__ == "__main__":
    for d in range(2, 9):
        rates = [1.0]*d
        run(f"ring-{d}", d, cycle(rates), series(rates), (0, 0), (0, 1), (0, 0))
    rates = [1, 2, 0.5, 4, 1.5]
    for r in [rates, [rates[j] for j in (1, 3, 2, 0, 4)]]:
        run(f"weighted-{r}", 5, cycle(r), series(r), (0.4, 0.4), (0, 1), (0, 0))
    for centers, q in [((0, 0, 0), (-0.5, 0.25, 1)),
                       ((0, 0, 0), (0, 0, 1)),
                       ((0, 0, 1.2), (0, 1, -0.5))]:
        run(f"three-{centers}-{q}", 5, cycle(rates), series(rates), centers, q,
            (0, 0, 1) if centers[2] else (0, 0, 0))
    # Two triangles joined at vertex 0, with one and two units of flux.
    graph = [(0, 1, 0, 1), (1, 2, 0, 1), (2, 0, 1, 1),
             (0, 3, 0, 2), (3, 4, 0, 2), (4, 0, 2, 2)]
    run("two-cycles", 5, graph, 1/3 + 4*2/3, (0, 0), (0, 1), (0, 0))
    # Winding 2 identifies the centers 0 and pi modulo their edge phases.
    doubled = [(0, 1, 0, 1), (1, 2, 0, 1), (2, 0, 2, 1)]
    run("period-pi", 3, doubled, 4/3, (0, np.pi), (0, 1), (0, 0))
