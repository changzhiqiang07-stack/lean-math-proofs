"""Cross-check the coefficient recurrence by direct binomial multiplication."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from urllib.request import Request, urlopen


def direct(u, v, size):
    a = [1] + [0] * (size - 1)
    weights = [u, v]
    while weights[-1] < size:
        weights.append(sum(weights[-2:]))
    for w in weights:
        for i in range(size - 1, w - 1, -1):
            a[i] -= a[i - w]
    return weights, a


def check_counts(u, v, size):
    weights, a = direct(u, v, size)
    height = 2 if u in (v, 2*v) else 1
    assert set(a) == set(range(-height, height + 1))
    prefixes = {}
    counts = Counter()
    end = 0
    for stop in sorted({w-d for w in weights[1:] if w <= size for d in range(v)}):
        counts.update(a[end:stop])
        prefixes[stop] = counts.copy()
        end = stop
    checked = 0
    for n in range(5, len(weights)):
        if weights[n] > size:
            break
        for c in (-2, -1, 1, 2):
            for d in range(v):
                left = prefixes[weights[n]-d][c]
                right = (prefixes[weights[n-1]][c]
                         + prefixes[weights[n-4]-v+1][(-1)**n * c]
                         + prefixes[weights[n-4]-d][c])
                assert left == right, (u, v, n, c, d)
                checked += 1
    return checked


def check_reference(a):
    url = "https://oeis.org/A357520/b357520.txt"
    req = Request(url, headers={"User-Agent": "A357520 proof reproducibility check"})
    with urlopen(req, timeout=25) as response:
        data = response.read()
    reference = {}
    for line in data.decode("utf-8-sig").splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            i, v = map(int, line.split())
            assert i not in reference
            reference[i] = v
    for i, x in enumerate(a):
        assert reference[i] == x, (i, reference[i], x)
    print(f"OEIS 0..{len(a)-1} matched. Source SHA256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--oeis", action="store_true", help="also fetch the public b-file")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O to keep the checks enabled.")
    _, lucas = direct(2, 1, 10001)
    assert (lucas[5], lucas[52]) == (2, -2)
    print("Lucas counts through degree 10000", sorted(Counter(lucas).items()))
    cases = sum(check_counts(u, v, 10001) for u in range(1, 11) for v in range(1, 11))
    print(f"Matched {cases} signed-count recurrence instances over 100 pairs of seeds.")
    if args.oeis:
        check_reference(lucas)
