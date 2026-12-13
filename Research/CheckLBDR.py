"""Exact finite checks for LBDR.md. Python 3.10+, standard library only."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import floor


@dataclass(frozen=True)
class Job:
    base: Q
    rate: Q
    threshold: Q

    def length(self, start):
        return max(self.threshold, self.base - self.rate * start)


def check_parameters(jobs):
    for job in jobs:
        assert 0 < job.rate < 1
        assert 0 < job.threshold < job.base
    ratios = [job.base / job.rate for job in jobs]
    assert ratios == sorted(ratios, reverse=True)


def simulate(m, jobs, assignment):
    """Process jobs in priority order and return their individual costs."""
    loads = [Q(0)] * m
    costs = []
    for job, machine in zip(jobs, assignment, strict=True):
        assert 0 <= machine < m
        loads[machine] += job.length(loads[machine])
        costs.append(loads[machine])
    return tuple(costs)


def check_equilibrium(m, jobs, assignment, *, clipped):
    """Independently evaluate every alternative machine for every job."""
    loads = [Q(0)] * m
    costs = simulate(m, jobs, assignment)
    for index, (job, machine, cost) in enumerate(zip(jobs, assignment, costs, strict=True)):
        # Later jobs do not affect this job's completion time on any machine.
        for start in loads:
            assert cost <= start + job.length(start)
        if not clipped:
            assert job.length(loads[machine]) > job.threshold
        elif index == len(jobs) - 1:
            assert job.length(loads[machine]) == job.threshold
        loads[machine] = cost
    assert costs[-1] == max(costs)
    return costs[-1]


def check_small():
    jobs = [Job(Q(1), Q(1, 100), Q(1, 2))] * 6 + [Job(Q(3), Q(1, 20), Q(1, 2))]
    check_parameters(jobs)
    proposal = (0, 1, 2, 0, 1, 2, 0)
    comparator = (0, 0, 0, 1, 1, 1, 2)
    cost = check_equilibrium(3, jobs, proposal, clipped=False)
    assert cost == Q(9781, 2000)
    # Replay every assignment from scratch. For each profile, compare each
    # player's own completion time under all of that player's unilateral moves.
    results = {profile: simulate(3, jobs, profile)
               for profile in product(range(3), repeat=len(jobs))}
    opt = min(max(costs) for costs in results.values())
    equilibria = {}
    for profile, costs in results.items():
        stable = all(
            cost_i <= results[profile[:i] + (h,) + profile[i + 1:]][i]
            for i, cost_i in enumerate(costs)
            for h in range(3)
        )
        if stable:
            equilibria[profile] = max(costs)
    assert opt == max(results[comparator]) == 3
    assert equilibria[proposal] == max(equilibria.values()) == cost
    assert cost / opt > Q(8, 5)
    print(f"Profiles {len(results)}, pure NE {len(equilibria)}, OPT {opt}, "
          f"worst NE {cost}, PoA {cost / opt}")


def check_linear(m, epsilon):
    short = Job(Q(1, m), epsilon / m, Q(1, 2 * m))
    long = Job(Q(1), 2 * epsilon, Q(1, 2 * m))
    jobs = [short] * (m * (m - 1)) + [long]
    check_parameters(jobs)
    round_robin = [i % m for i in range(len(jobs))]
    comparator = [i // m for i in range(len(jobs) - 1)] + [m - 1]
    cost = check_equilibrium(m, jobs, round_robin, clipped=False)
    assert max(simulate(m, jobs, comparator)) == 1
    load = Q(0)
    for _ in range(m - 1):
        load += (1 - epsilon * load) / m
    assert cost == 1 + (1 - 2 * epsilon) * load
    assert 1 < cost <= 2 - Q(1, m)


def check_threshold(m, n, rho):
    u = Q(1, n)
    k = min(floor(rho * n), n - 2)
    w = (k + 1) * u
    count = (m - 1) * n - k - 1
    v = Job(Q(1), 1 - u, u)
    small_base = u * (1 + u**2)
    small = Job(small_base, small_base * (1 - u / 2), u)
    final_base = w * (1 + u**2)
    last = Job(final_base, final_base, w)
    jobs = [v] * m + [small] * count + [last]
    check_parameters(jobs)
    assert w - u <= rho
    round_robin = [i % m for i in range(len(jobs))]
    comparator = [0] * m
    for h in range(1, m - 1):
        comparator.extend([h] * n)
    comparator.extend([m - 1] * (n - k))
    cost = check_equilibrium(m, jobs, round_robin, clipped=True)
    comparison_cost = max(simulate(m, jobs, comparator))
    assert cost == 1 + (count // m) * u + w
    assert comparison_cost == 1 + (m - 1) * u
    bound = 2 - Q(1, m) + (1 - Q(1, m)) * rho
    assert cost / comparison_cost <= bound


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep the exact checks enabled.")
    check_small()
    linear_count = threshold_count = 0
    for m in (2, 3, 4, 5, 9):
        for epsilon in (Q(1, 5), Q(1, 100), Q(1, 10000)):
            check_linear(m, epsilon)
            linear_count += 1
        for n in (3, 4, 7, 31, 100):
            for rho in (Q(0), Q(1, 7), Q(1, 2), Q(9, 10), Q(1)):
                check_threshold(m, n, rho)
                threshold_count += 1
    print(f"Checked {linear_count} linear and {threshold_count} threshold examples.")


if __name__ == "__main__":
    main()
