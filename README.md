# The distribution of mimic numbers

**Project lead and publisher — [Finley Mynott](https://github.com/finleymynott-sketch)**

Version 1.0.0 · 12 December 2026 · Lean 4.33.1

[Read the paper](output/pdf/mimic-numbers.pdf) · [Download the proof and calculator](https://github.com/finleymynott-sketch/mimic-numbers/releases/download/v1.0.0/MimicNumbers-Lean-v1.0.0.zip) · [View the verification log](checks/verification.txt) · [Cite this release](CITATION.md)

Finley Mynott directed the project and takes responsibility for publication. OpenAI Codex produced the mathematics, Lean proofs and manuscript.

## In brief

Take a multiple of seven and replace each decimal place value `10^j` by `3^j`.
For example, `147` becomes `1 × 9 + 4 × 3 + 7 = 28`. Repeating the rule gives
`147 → 28 → 14 → 7`.

How many multiples take exactly three steps to reach seven?
The answer depends on how far you count. Up to 10,000 there are **441** such
multiples. Across all positive integers there are exactly **656**. The largest
is **21,210**.

This is a proposed solution to the distribution question in
[Malay Bhattacharyya's 2009 problem](https://www.openproblemgarden.org/op/distribution_and_upper_bound_of_mimic_numbers).
It gives an exact frequency formula for every cutoff and explains how the
distribution changes as the sample grows. The boundedness part has
[earlier results](#earlier-work-and-status). The interpretation of the question
and the novelty of these results are open to independent review.

Start with [five theorem statements](FromDigits.lean) written using ordinary
digits, iteration and counts in Lean. They derive from the [main theorem and
its library](Solution.lean). The [declaration audit](checks/Audit.lean) checks
the definitions and their axioms.

## The question

Read the digits of a positive multiple of `d` in base `b`, replacing the positional weights
`b^j` by `(b-d)^j`. Repeat with the new number, always reading ordinary base-`b` digits.
The height is the number of steps to the **first** visit to `d`. Time starts at zero,
so `d` itself has height zero.

The [Open Problem Garden question](https://www.openproblemgarden.org/op/distribution_and_upper_bound_of_mimic_numbers)
asks for the distribution and an upper bound. The [source paper](https://emis.de/ft/39404)
gives the definitions on p. 149 and a plot on p. 150. The theorem on p. 148 assumes
`1 ≤ d ≤ b`. We answer on that domain first. A separate theorem handles larger divisors.

An infinite countable set has no uniform probability measure. Following the paper's plot,
we count the positive multiples through an **inclusive cutoff** `X`. There are `floor(X/d)`
of them. The frequency at height `h` is the number with that first hitting time, divided
by the sample size if positive. The remaining fraction counts inputs with no such time.
Subtracting counts at two cutoffs gives the distribution on any finite interval.
We also study whole classes, moving windows, the mean, and subsequential limits.

## What the proof establishes

Put `q = b-d` and first suppose `1 ≤ d ≤ b`.

* If `1 ≤ q ≤ d`, every positive multiple reaches the target. Every nonnegative height
  occurs, so no finite bound works. Otherwise only `d` has a height.
* A finite Laurent coefficient gives each count using only `b,d,X,h` and a digit length
  with `X < b^L`. The product has no orbit search or unknown counts as inputs.
  Two digit rules give the first appearance of every height and, for `q ≥ 2` in the
  terminating case, its last appearance. The latter is exactly the cutoff at which
  the bin stops growing. With `q = 1` each positive height occurs infinitely often.
* In the terminating case the mean stays a bounded distance below the largest height.
  The fraction far below the record has an exponential upper bound. Each fixed finite
  set of heights has density zero, uniformly even when the start of the window varies.
* There is no limiting probability distribution on the integers after any integer
  translation depending on the sample size. The fraction outside the highest `k` bins
  has a closed interval of subsequential limits. These intervals overlap and together
  cover every share in `(0,1]`.
* If `2 ≤ q ≤ d` and `P_h` is the total number of inputs of height `h`, then
  `log(log P_h) / h → log(log b / log q)`. The paper gives effective bounds one
  logarithm lower and the exact leading constant there when `q` divides `b`.
  Whether that last refinement extends to all other radices is left undecided.
* For the ordinary digit sum (`q = 1`), the exponent `log C_h(X) / log X` tends to
  zero at heights zero and one, and to one at every fixed height from three onwards.
  At height two its subsequential limits fill a nontrivial interval `[α,1]`.
  Theorem 9 gives `α` for every base. In binary it is `log(27/4) / (3 log 2)`.

For `d > b`, evaluating at a negative radix can give a nonpositive number. The source
defines the next step only for a positive input. We therefore stop there and count a
non-hit if the target has not yet been reached. We never take an absolute value.
[`Mimic.Signed.main`](Solution/Signed/Complete.lean) proves the exact histogram,
normalization and fixed-height density result for **all** positive divisors with this rule.
There are infinitely many inputs at each positive height if `b < d < 2b`, one per
positive height if `d = 2b` and `b > 2`, and none if `d > 2b` or `(b,d) = (2,4)`.

## Decimal multiples of seven

Through `X = 10,000` the counts of decimal multiples of seven at heights zero through
four are **1, 2, 15, 441, 969**. They sum to 1,428. For the first 10,000 *multiples*
the inclusive cutoff is 70,000 and the counts are 1, 2, 15, 656, 8,179 and 1,147.
Across all positive multiples, exactly **2,639,818** have height four. The last one
is **1,002,002,120**.

Among the first `N` multiples, let `R` be the largest height. The three highest bins
mean `R, R-1, R-2`, ignoring negative indices. They are ordered by height, regardless
of their counts.

* Their combined share is at least **10/11** for every positive `N`, with equality
  only at `N = 11`. For `N ≥ 1,000,000` it is at least **99.9982%**, with equality
  only at one million. The excluded count `E` satisfies `7^4 E^9 ≤ N^5`.
* With two bins, the excluded count exceeds `N^(9/10)` infinitely often.
* For every `p` from zero to one, there is a fixed choice of **one or two** highest
  bins and an increasing sequence of sample sizes on which their combined share
  tends to `p`. The choice may depend on `p`. The top three together tend to 100%.

## Verify the release

The [versioned release](https://github.com/finleymynott-sketch/mimic-numbers/releases/tag/v1.0.0)
links the Git commit, paper, proof archive and checksum file. GitHub signs a
[release attestation](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases)
covering these files. With a recent GitHub CLI, run the following from the
directory containing the three named downloads.

```sh
repo=finleymynott-sketch/mimic-numbers
gh release verify v1.0.0 --repo "$repo"
gh release verify-asset v1.0.0 MimicNumbers-Lean-v1.0.0.zip --repo "$repo"
gh release verify-asset v1.0.0 mimic-numbers.pdf --repo "$repo"
gh release verify-asset v1.0.0 SHA256SUMS.txt --repo "$repo"
```

The uploaded ZIP contains its own file manifest. GitHub's automatically
generated source archives use different packaging.

## Reproduce the checks

Use a fresh directory, Bash, Git, Python 3.10 or newer, and [elan](https://github.com/leanprover/elan).
The first run requires an internet connection and several GB for Lean and Mathlib.
The example below uses the uploaded ZIP. In a Git clone, start at `bash verify.sh --both`.
The package includes the sources, lockfile and [verification transcript](checks/verification.txt).
It excludes toolchains and build products. Before building you can verify the
archive contents from inside the extracted folder with `shasum -a 256 -c SHA256SUMS`
on macOS or `sha256sum -c SHA256SUMS` on Linux.

```sh
unzip MimicNumbers-Lean-v1.0.0.zip
cd MimicNumbers
bash verify.sh --both
lake env lean -DwarningAsError=true FromDigits.lean
lake env lean --run Histogram.lean 10 7 10000
```

* `bash verify.sh --quick` builds the proofs, checks dependency revisions, audits public
  statements and axioms, replays project modules and tests the calculator.
* `bash verify.sh` also runs Lean's `leanchecker --fresh` over the imported environment.
* `bash verify.sh --both` additionally builds and runs [Lean4Lean](https://github.com/digama0/lean4lean/tree/8a3735aa0b6674445a04ec48a75fdbdd3343020a)
  in a fresh environment. The checker source targets 4.33.0. The script builds that
  pinned source with 4.33.1 and checks that the two projects use the same Batteries
  revision. Lean4Lean is written in Lean and derived from the C++ kernel, so the two
  checkers can share bugs. The script compares replayed declaration names and kinds
  against a [Lean-generated inventory](checks/Inventory.lean). Constructors and
  recursors are regenerated with their inductive types. Compiler-only unsafe recursion
  helpers are excluded by the checker. Every project theorem must be present.

The command for `FromDigits.lean` checks five direct statements of the results. The transcript
also records their replay using the standard checker. To run the fresh replay
of these statements after the build, use

```sh
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/FromDigits.olean FromDigits.lean
lake env leanchecker --verbose --fresh FromDigits
```

The project uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
The axiom audit visits every declaration in every solution module. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. There are no proof holes, additional
axioms or calls to `native_decide` in the solution. Finite calculations in proofs use
kernel reduction. The [3,585 numerical comparisons](checks/crosscheck.py) are separate
checks, including direct enumeration of the first million multiples of seven.

As a further test, the [exhaustive enumerator](checks/enumerate_seven.py) visited
all 143,143,160 positive multiples of seven through 1,002,002,120. It matched
the calculator in all seven bins. The theorem proves that no later four-step
input exists. To repeat the finite comparison in a fresh directory, run

```sh
lake env lean --run Histogram.lean 10 7 1002002120 >report.txt
python3 checks/enumerate_seven.py report.txt
```

The calculator takes `BASE DIVISOR CUTOFF`. To sample the first `N` multiples use
`CUTOFF = DIVISOR * N`. It evaluates [`Mimic.Signed.report`](Solution/Report.lean),
whose bin values and missing mass are proved correct. Command-line parsing, the memory
guard, formatting and execution of compiled code are outside that theorem. The default
guard rejects coefficient tables over 2,000,000 entries. Use `--large` only with
adequate memory. Batch mode `--batch` reads one space-separated triple per line and
prints comma-separated counts, a vertical bar and the number of non-hits.

The optional `python3 paper/build.py` rebuilds the PDF. It needs pdfLaTeX with the
packages in [the preamble](paper/mimic.tex), including newtx and inconsolata, plus
the Python packages `pypdf` and `reportlab`. None is needed to check the mathematics.

## Proof guide

| Paper | Lean entry points |
|---|---|
| Exact counts and support, pp. 2–4 | [Distribution](Solution/Distribution.lean), [Lower](Solution/Lower.lean), [Upper](Solution/Upper.lean), [Support](Solution/Support.lean), [LogScale](Solution/LogScale.lean) |
| Whole classes, p. 5 | [Branching](Solution/Branching.lean), [Population](Solution/Population.lean) |
| Moving frequency and mean, pp. 6–9 | [Concentration](Solution/Concentration.lean), [Smoothing](Solution/Smoothing.lean), [Tail](Solution/Tail.lean), [Mean](Solution/Mean.lean), [Oscillation](Solution/Oscillation.lean) |
| Repeated digit sums, pp. 10–13 | [Limits](Solution/DigitSum/Limits.lean), [Spectrum](Solution/DigitSum/Spectrum.lean) |
| Larger divisors, pp. 14–15 | [Signed distribution](Solution/Signed/Distribution.lean), [Density](Solution/Signed/Density.lean), [Complete](Solution/Signed/Complete.lean) |
| Calculator, p. 16 | [Transfer](Solution/Transfer.lean), [Compute](Solution/Compute.lean), [Report](Solution/Report.lean), [CLI](Histogram.lean) |
| Decimal example, pp. 17–21 | [Decimal](Solution/Decimal.lean), [Three](Solution/Three.lean), [Share](Solution/Share.lean), [Profile](Solution/Profile.lean), [DecimalProfile](Solution/DecimalProfile.lean), [Example](Solution/Example.lean), [Cutoffs](Solution/Cutoffs.lean) |

## Earlier work and status

A [2017 Pomona poster abstract](https://www.pomona.edu/academics/departments/mathematics-statistics/departmental-news/posts/mathematics-student-poster-session-2017)
by Patterson, Fontana and Galindo reports unboundedness, growth of individual heights
and initial work on counting. [Salofe's earlier Lean proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9085)
settled the boundedness part on the original domain. The [Left to Solve review](https://lefttosolve.com/p/opg-distribution-and-upper-bound-of-mimic-numbers)
on 27 November 2026 judged that its one-digit recursion did not resolve the distribution
question. None of those boundedness observations is claimed here as new.

The [dated problem record](checks/problem.json) includes the source URLs and hashes.
On 12 December 2026 the [catalogue data](https://lefttosolve.com/api/problems/opg-distribution-and-upper-bound-of-mimic-numbers)
gave `kind = open`, `difficulty = 72` and `level = 99`. The level is a relative ranking.
The scores are heuristic. Open Problem Garden also recommends the problem to undergraduates.
The distribution question is open-ended, with no specified normalization or proposed
formula. Lean checks the stated theorems. The fit of this answer to the informal question
and its priority remain for independent mathematical review.
