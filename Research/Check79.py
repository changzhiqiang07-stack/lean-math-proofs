"""Cross-check theorems with the Wolfram rule number, independently of Lean."""

from itertools import product


def step_padded(padded):
    return [
        (79 >> (4 * left + 2 * center + right)) & 1
        for left, center, right in zip(padded, padded[1:], padded[2:])
    ]


def check_finite(seed):
    # At time t the array covers [-t, R+t]. All exterior cells equal t % 2.
    right = len(seed) - 1
    edge = int((seed + [0, 0])[:3] == [1, 1, 0])
    delay = right - edge
    rows = [seed]
    for t in range(2 * len(seed) + 6):
        pad = [t % 2] * 2
        rows.append(step_padded(pad + rows[-1] + pad))

    middle = rows[delay][delay + edge : delay + right]
    for t, row in enumerate(rows):
        assert len(row) == len(seed) + 2 * t
        assert row[:t] == [t % 2] * t
        if t >= 1:
            assert row[: t + edge] == [t % 2] * (t + edge)
        assert row[t + right :] == [1 - d % 2 for d in range(t + 1)]
        frozen_len = min(delay, t + 1)
        assert row[t + edge : t + edge + frozen_len] == middle[:frozen_len]
        if t >= max(1, delay):
            expected = t // 2 + 1 + sum(middle) + (t % 2) * (t + edge)
            assert sum(row) == expected, (seed, t, row, expected)
        if right == 0:
            assert sum(row) == (3 * (t // 2) + 2 if t % 2 else t // 2 + 1)
    return len(rows)


def check_periodic(word):
    n = len(word)
    rows = [word]
    for _ in range(2 * n + 5):
        row = rows[-1]
        rows.append(step_padded(row[-1:] + row + row[:1]))
    for j in range(n):
        initial = word[j] == 1 and word[(j + 1) % n] == 0
        pattern = [word[(j + k) % n] for k in (-1, 0, 1, 2)]
        early = rows[1][j] == 1 and rows[1][(j + 1) % n] == 0
        assert early == (initial or pattern == [0, 1, 1, 1])
        if initial:
            for d in range(n):
                k = (j + d) % n
                assert all(r[k] == rows[-1][k] for r in rows[max(0, d - 1) :])
    if all(bit == word[0] for bit in word):
        assert all(x != y for a, b in zip(rows, rows[1:]) for x, y in zip(a, b))
    else:
        assert all(row == rows[-1] for row in rows[max(0, n - 2) :])
    return len(rows)


def finite_seeds(limit):
    yield [1]
    for length in range(2, limit + 1):
        for inside in product((0, 1), repeat=length - 2):
            yield [1, *inside, 1]


def periodic_words(limit):
    for length in range(1, limit + 1):
        for word in product((0, 1), repeat=length):
            yield list(word)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    finite = [check_finite(seed) for seed in finite_seeds(12)]
    periodic = [check_periodic(word) for word in periodic_words(10)]
    print(f"PASS finite: {len(finite)} seeds, {sum(finite)} rows")
    print(f"PASS periodic: {len(periodic)} words, {sum(periodic)} rows")
