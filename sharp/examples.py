"""Finite stress tests for the second-order term. Run with python3 examples.py.

These test local inequalities and their hypotheses, not the limiting theorem.
Only the standard library is needed. Do not run with assertions disabled.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import factorial, isqrt, lcm, prod
from random import Random


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def valuation(x, p):
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def forests():
    # First three vertices are small. Include square inputs.
    vertices = range(5)
    edges = [(p, q) for p, q in combinations_with_replacement(vertices, 2) if p < 3]
    count = 0
    for mask in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if mask >> i & 1]
        parent = list(vertices)

        def root(v):
            while parent[v] != v:
                v = parent[v]
            return v

        f = 0
        spare = Counter()
        for p, q in graph:
            if root(p) == root(q):
                spare.update((p, q))
            else:
                parent[root(p)] = root(q)
                f += 1
        w = f + sum(spare[v] >= 2 for v in range(3))
        assert 6 * len(graph) <= w * w + 24 * w
        small = {v for edge in graph for v in edge if v < 3}
        w = f + len(small)
        assert 6 * len(graph) <= w * w + 6 * w
        count += 1
    print("708 forests with loops", count)


def wide_edges():
    rng = Random(708)
    labels = [11, 13, 17, 19]
    options = [(p, q, r) for p, q in combinations(labels, 2) for r in (2, 3, 4)]
    M = max(p * q * r for p, q, r in options)
    for _ in range(96):
        s = rng.choice([0, lcm(*labels), 10**40 + rng.randrange(5000)])
        edges = {}
        incident = defaultdict(set)
        for p, q, r in rng.sample(options, 8):
            x = (s // (p*q) + r) * p*q
            y = x - p*q
            assert s < y < x <= s + M and (x, y) not in edges
            edges[x, y] = (p, q)
            for u in (x, y):
                incident[u].update((p, q))
        W = sum(len(v) - 1 for v in incident.values())
        total = 0
        for orientation in product(range(2), repeat=len(edges)):
            placed = defaultdict(set)
            for ((x, y), pair), side in zip(edges.items(), orientation):
                placed[(x, y)[side]].update(pair)
            assert all(u % prod(v) == 0 for u, v in placed.items())
            total += sum(len(v) - 1 for v in placed.values())
        assert 4 * total >= W * 2**len(edges)
        assert (2 * len(edges))**3 <= 125 * W**4
    print("708 oriented interval graphs", 96 * 2**8)


def nested_lists():
    count = 0
    for M in (48, 100, 500, 1024):
        ps = primes(M)
        for s in (0, M-1, 10**31+11, factorial(M)-M//2):
            # Include a site simultaneously divisible by all primes up to M.
            lists = defaultdict(list)
            for d in range(1, M + 1):
                K = M // d
                if any(d % p == 0 for p in ps if p > K):
                    continue
                powers = []
                for p in ps:
                    if p > K:
                        break
                    a = p
                    while a <= M:
                        powers.append((p, a))
                        a *= p

                def truncated(x):
                    return prod(p for p, a in powers if x % a == 0)

                kept = 0
                for y in range(s // d + 1, s // d + K + 1):
                    t = truncated(y)
                    if t > M**6:
                        continue
                    kept += 1
                    x = d*y
                    z = truncated(x)
                    assert s < x <= s + M and z % d == 0 and z <= d*t
                    lists[x].append((K, z, d))
                assert 2 * kept >= K
            for entries in lists.values():
                _, z, _ = max(entries)
                assert z <= M**7 and all(z % d == 0 for _, _, d in entries)
                count += 1
    print("708 sites with retained divisor lists", count)


def band_gain():
    # R=48, C=2. Only small weights outside the indicated prime labels.
    # Integer units of 1/1000 allow nonzero losses with repeated prime hits.
    R, C, scale = 48, 2, 1000
    M = R*R
    labels = [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    removed = {p for p in labels if p*C >= R}
    coefficient = sum(Fraction(C*R // q, q) for q in labels if q <= C*R)
    rng = Random(1718)
    positive = 0
    for case in range(48):
        z = {p: scale - rng.randrange(12) for p in labels}
        z.update({p: rng.randrange(1, 15) for p in (2, 3, 5, 7)})
        s = (rng.randrange(100000), 0, prod(labels)**2 - 20)[case % 3]

        def weight(x, stripped=False):
            return sum(min(scale, price * valuation(x, p)) for p, price in z.items()
                       if x % p == 0 and not (stripped and p in removed))

        def difference(x, threshold):
            return max(0, weight(x)-threshold) - max(0, weight(x, True)-threshold)

        loss = sum(difference(i, 2*scale) for i in range(1, M+1))
        gain = sum(difference(i, scale) for i in range(s+1, s+M+1))
        positive += int(loss > 0)
        buckets = Counter()
        for i in range(1, M+1):
            value = difference(i, 2*scale)
            if not value:
                continue
            p = min(p for p in removed if i % p == 0)
            d = i // p
            q, = [q for q in labels if d % q == 0]
            b = d // q
            assert value <= max(0, z[p] + weight(b) - scale)
            buckets[q, b] += value
        assert all(value*q <= gain for (q, b), value in buckets.items())
        assert sum(buckets.values()) == loss <= coefficient * gain
    assert positive > 0
    print("708 band gain cases with positive loss", positive, "of 48")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions before running the checks")
    forests()
    wide_edges()
    nested_lists()
    band_gain()
