#!/usr/bin/env python3
"""Optional exhaustive check through the last decimal input of height four.

Visit every positive multiple of seven, including both endpoints. Four-digit
chunks save repeated arithmetic. No inverse tree or polynomial is used.
After running the Lean calculator with cutoff 1002002120, pass its plain
text output file here to compare every bin. Python standard library only.
"""

from pathlib import Path
import sys

LAST = 1_002_002_120
WIDTH = 10_000


def f(n):
    y = 0
    for c in str(n):
        y = 3 * y + int(c)
    return y


def first_hit(n):
    steps = 0
    while n != 7:
        m = f(n)
        if not 0 < m < n or m % 7:
            raise RuntimeError((n, m))
        n = m
        steps += 1
    return steps


def enumerate_seven():
    # F(n) <= 9(1 + 3 + ... + 3^9) for every input in the run.
    cap = 9 * (3**10 - 1) // 2
    # If a residue check fails, indexing counts by None will raise an error.
    height = [None] * (cap + 1)
    for y in range(7, cap + 1, 7):
        height[y] = 1 + first_hit(y)
    suffixes = [[(x, f(x)) for x in range(r, WIDTH, 7)] for r in range(7)]
    counts = [0] * 16
    counts[0] = 1  # The input 7 has already reached itself at step zero.
    last_four = None
    total = 1
    for prefix in range(LAST // WIDTH + 1):
        start = prefix * WIDTH
        high = 3**4 * f(prefix)
        values = suffixes[-start % 7]
        if start == 0 or start + WIDTH > LAST:
            values = [(x, v) for x, v in values if 7 < start + x <= LAST]
        for x, v in values:
            h = height[high + v]
            counts[h] += 1
            if h == 4:
                last_four = start + x
        total += len(values)
    while counts[-1] == 0:
        counts.pop()
    if total != LAST // 7 or total != sum(counts) or last_four != LAST:
        raise AssertionError((total, sum(counts), last_four))
    if counts[:5] != [1, 2, 15, 656, 2_639_818]:
        raise AssertionError(counts)
    print(f"Visited all {total:,} positive multiples of seven through {LAST:,}.")
    print("Counts by first hitting time:", counts)
    print(f"The {counts[4]:,}th four-step input was {last_four:,}.")
    return counts


if __name__ == "__main__":
    results = enumerate_seven()
    if len(sys.argv) == 2:
        report = Path(sys.argv[1]).read_text().splitlines()
        expected = [f"Base 10, divisor 7, cutoff {LAST} (inclusive)",
                    f"{LAST // 7} positive multiples, 0 without a height",
                    "Height and count"]
        expected += [f"  {i}    {c}" for i, c in enumerate(results)]
        if report != expected:
            raise AssertionError((report, expected))
        print("Every count and the non-hit total matched the Lean calculator.")
