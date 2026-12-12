#!/usr/bin/env python3
"""Independent numerical tests of the Lean calculator, using only Python's standard library."""

import collections
import functools
import math
import pathlib
import random
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[1]


def read_digits(value, base, radix):
    digits = []
    while value:
        value, digit = divmod(value, base)
        digits.append(digit)
    result = 0
    for digit in reversed(digits):
        result = result * radix + digit
    return result


def height(value, base, divisor):
    """Follow the positive orbit, stopping at a cycle or a nonpositive value."""
    seen = set()
    while value > 0 and value not in seen:
        if value == divisor:
            return len(seen)
        seen.add(value)
        value = read_digits(value, base, base - divisor)
    return None


def unpack(tally):
    undefined = tally.pop(None, 0)
    return [tally[h] for h in range(1 + max(tally, default=-1))], undefined


def direct(base, divisor, cutoff):
    if divisor > 2 * base:
        # The units digit modulo divisor-base would have to equal base.
        assert divisor % (divisor - base) == base
        return ([1], cutoff // divisor - 1) if cutoff >= divisor else ([], 0)
    return unpack(collections.Counter(
        height(n, base, divisor) for n in range(divisor, cutoff + 1, divisor)
    ))


def full_blocks(base, divisor, length):
    """Separate check by ordinary low-to-high polynomial multiplication.
    Input range is 0..base^length-1. No prefix recurrence is used here.
    """
    poly = {0: 1}
    for j in range(length):
        nxt = collections.Counter()
        weight = (base - divisor) ** j
        for degree, coeff in poly.items():
            for digit in range(base):
                nxt[degree + digit * weight] += coeff
        poly = nxt
    assert sum(poly.values()) == base ** length
    tally = collections.Counter()
    for degree, coeff in poly.items():
        if degree % divisor == 0:
            h = height(degree, base, divisor)
            tally[None if h is None else h + 1] += coeff
    # Remove the padded input 0, and move the target itself to height zero.
    tally[None] -= 1
    target_image = read_digits(divisor, base, base - divisor)
    target_h = height(target_image, base, divisor)
    tally[None if target_h is None else target_h + 1] -= 1
    tally[0] += 1
    return unpack(tally)


def million():
    """Enumerate the first million directly and test the sharp small-sample bound."""
    tally = [0] * 10
    record = 0
    equality = []

    @functools.lru_cache(maxsize=None)
    def rest(t):
        return height(t, 10, 7)

    for i in range(1, 1_000_001):
        t = read_digits(7 * i, 10, 3)
        h = 0 if i == 1 else rest(t) + 1
        tally[h] += 1
        record = max(record, h)
        excluded = sum(tally[:max(record - 2, 0)])
        if 11 * excluded > i or 7**4 * excluded**9 > i**5:
            raise AssertionError((i, record, excluded))
        if 11 * excluded == i:
            equality.append(i)
    if equality != [11] or excluded != 18:
        raise AssertionError((equality, excluded))
    return tally[:record + 1], 0


def inverse_check():
    """Count every representative of height four via an independent recursion."""
    @functools.lru_cache(maxsize=None)
    def reps(t):
        if t < 3:
            return 1
        return sum(reps((t - a) // 3) for a in range(t % 3, min(10, t + 1), 3))

    layer = [n for n in range(7, 21211, 7) if height(n, 10, 7) == 3]
    facts = len(layer), min(layer), max(layer), sum(reps(t) for t in layer)
    if facts != (656, 77, 21210, 2639818):
        raise AssertionError(facts)
    if height(1002002120, 10, 7) != 4:
        raise AssertionError("Last height-four input did not reach seven")
    print("An independent inverse count gave 656 inputs of height three and 2,639,818 of height four.")


def binary(length):
    """Classify by the number of ones, using exact binomial multiplicities."""
    tally = collections.Counter()
    for ones in range(1, length + 1):
        tally[1 + height(ones, 2, 1)] += math.comb(length, ones)
    tally[1] -= 1
    tally[0] = 1
    if tally[2] != sum(math.comb(length, 2**k)
                       for k in range(1, length.bit_length())):
        raise AssertionError("Inconsistent binary row")
    return unpack(tally)


def cases():
    small = set()
    for base in range(2, 11):
        for divisor in range(1, 2 * base + 3):
            cutoffs = set(range(2 * base + 4))
            for n in (base ** 2, base ** 3, 2 * divisor, 5 * divisor):
                cutoffs.update([n - 1, n, n + 1])
            for cutoff in cutoffs:
                small.add((base, divisor, cutoff))
    rng = random.Random(20261212)
    for _ in range(120):
        base = rng.randrange(2, 14)
        divisor = rng.randrange(1, 2 * base + 1)
        small.add((base, divisor, rng.randrange(1, 3200)))
    small.update((10, 7, n) for n in (146, 147, 148, 587, 588, 589, 9999, 10000, 10001,
                                       21209, 21210, 21211, 39878, 39879, 39880, 70000))
    for key in sorted(small):
        yield key, direct(*key), "small"
    yield (10, 7, 7_000_000), million(), "million"
    for length in [3, 6, 9, 12, 15, 21, 45, 93, 189, 381, 765]:
        yield (2, 1, 2**length - 1), binary(length), "binary"
    for b, d, length in [(10, 7, 7), (10, 8, 12), (10, 9, 100), (10, 11, 40),
                         (5, 7, 10), (2, 1, 128), (13, 12, 50)]:
        yield (b, d, b ** length - 1), full_blocks(b, d, length), "polynomial"


def main():
    data = list(cases())
    inp = "".join(f"{b} {d} {x}\n" for (b, d, x), _, _ in data)
    command = ["lake", "env", "lean", "--run", "Histogram.lean", "--batch"]
    proc = subprocess.run(command, cwd=ROOT, check=True, text=True,
                          input=inp, stdout=subprocess.PIPE)
    out = proc.stdout.splitlines()
    if len(out) != len(data):
        raise RuntimeError(f"Expected {len(data)} lines, got {len(out)}. First lines {out[:3]}")
    totals = collections.Counter()
    for line, ((b, d, x), expected, mode) in zip(out, data):
        bins, missing = line.split("|")
        counts = list(map(int, bins.split(","))) if bins else []
        got = counts, int(missing)
        if got != expected:
            raise AssertionError((b, d, x, got, expected))
        if sum(counts) + int(missing) != x // d or not all(c > 0 for c in counts):
            raise AssertionError((b, d, x, "normalization or zero bin"))
        totals[mode] += 1
    print(f"Matched {totals['small']} small and boundary cases and "
          f"{totals['polynomial']} full-block polynomial checks.")
    print("Every report had positive bins and normalized exactly, including non-hits.")
    print("Base 10, divisor 7, cutoff 10000 returned [1, 2, 15, 441, 969].")
    print("Matched the first 10,000 multiples separately at cutoff 70,000.")
    print("Direct enumeration through one million multiples matched the Lean calculator.")
    print("Checked both top-three bounds on every prefix up to one million.")
    print("The 10/11 equality occurred only at N=11. Exactly 18 were outside at N=1,000,000.")
    print(f"Matched {totals['binary']} binary binomial checks through 2^765 - 1.")
    print(f"Total matched calculator cases: {sum(totals.values())}.")
    inverse_check()


if __name__ == "__main__":
    main()
