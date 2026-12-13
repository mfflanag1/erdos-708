"""Replay (A.2) of Paliy's An integral bound for Erdos Problem 708.

This is an independent finite arithmetic check, not the Lean proof of the
comparison. All inequalities are tested in units of 1/64. Python 3.10+.
"""

from array import array


def check():
    limit = 2_000_000
    # Add one to each multiple of every prime power. Before processing p,
    # omega[p] vanishes exactly when p is prime.
    omega = bytearray(limit + 1)
    pi = array("I", [0]) * (limit + 1)
    primes = []
    for p in range(2, limit + 1):
        if omega[p] == 0:
            primes.append(p)
            power = p
            while power <= limit:
                for m in range(power, limit + 1, power):
                    omega[m] += 1
                power *= p
        pi[p] = len(primes)
    if len(primes) != 148933 or max(omega) > 21:
        raise ArithmeticError("sieve cross-check failed")

    samples = {9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 37, 103, 109, 1009,
               43213, 1250191, limit}
    best = None
    minimizers = []
    control = []
    total = sum(omega[1:8])
    for n in range(9, limit + 1):
        total += omega[n - 1]
        b = pi[n // 3] + 2
        if b > pi[n]:
            raise ArithmeticError(f"cutoff out of range at {n}")
        remaining = n - b
        # Excluded primes exceed n/3. Among integers below n their only
        # multiples are the primes themselves and possibly their doubles.
        t = total - max(pi[n - 1] - b, 0) - max(pi[(n - 1) // 2] - b, 0)
        if n in samples:
            direct = 0
            for p in primes[:b]:
                power = p
                while power < n:
                    direct += (n - 1) // power
                    power *= p
            if t != direct:
                raise ArithmeticError(f"direct floor sum differs at {n}")
        rhs = 64 * (pi[n] - b) + 32 * max(pi[n // 2] - b, 0)
        lhs = max(((k + 2) * remaining - t) << (5 - k) for k in range(1, 6))
        gap = lhs - rhs
        if gap < 0:
            raise ArithmeticError(f"negative margin at {n}")
        if best is None or gap < best:
            best = gap
            minimizers.clear()
        if gap == best:
            minimizers.append(n)
        if gap < 32:
            control.append(n)

    if (best, minimizers, control) != (16, [13, 19], [13, 19, 109]):
        raise ArithmeticError("unexpected minimum or control")
    print(f"A.2 at b0, N = 9 through {limit:,}. Checked {limit - 8:,} cases.")
    print(f"Minimum {best}/64 at {minimizers}. Direct floor sums agree at {len(samples)} samples.")
    print(f"Control requiring a further 1/2 fails at {control}.")


if __name__ == "__main__":
    check()
