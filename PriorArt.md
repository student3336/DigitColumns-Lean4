# Literature and formalization check

Search date: 2026-12-26. This is a bounded search, not an assertion of novelty.

## Closest precedents

- Clark Kimberling, [OEIS A297441](https://oeis.org/A297441), 20 January 2018. This gives the ternary array, its initial rows and a conjecture on eventual column recurrences. [Left to Solve](https://lefttosolve.com/p/oeis-a297441) records an accepted Lean proof. Its [source](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a297441.lean) uses a ternary prefix bijection and a sufficient bound of 2k+1 in its count lemma. The direct prefix idea has a precedent.
- [OEIS A297552](https://oeis.org/A297552), base four. The [formal record](https://lefttosolve.com/p/oeis-a297552) concerns existence of an eventual linear recurrence for each column. Its [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a297552.lean) develops digit states and a linear representation. [A297555](https://oeis.org/A297555) concerns [the first column](https://lefttosolve.com/p/oeis-a297555).
- The repositories' acceptance labels refer to their formal statements. They are not independent peer review. The links to main are moving links. The Lean file here is self-contained and imports no third-party proof.

## What was searched

Public web searches targeted OEIS, arXiv, indexed GitHub pages, Left to Solve, Expositions and TrureTuring, including combinations of “A297441”, “A297552”, “down-variation”, “each column”, “every base”, “sharp”, “threshold”, “recurrence” and “Kimberling”. The two directly related proof files above were also inspected. No matching statement of an all-base optimal onset was located in the material inspected. Search indexes can lag, use different terminology or omit code. No exhaustive code or paywalled literature search was performed.

**Suggested description.** Lean 4 proof of an all-base down-variation column law and a sharp threshold for bases at least three and positive zero-based columns. The target is an extension formulated in this project. No previously open named problem is claimed as newly solved.

## Examples screened out

- [A284005](https://oeis.org/A284005) has multiple conjecture labels. See the [2019 lower-bit recurrence](https://www.trureturing.org/research/oeis-a284005-kurkov-lower-bit-recurrence/), [2023 binomial identity](https://www.trureturing.org/research/oeis-a284005-kurkov-weight-product-binomial/) and the [earlier discussion of the transform](https://mathoverflow.net/questions/408632/). See also Lemma 6.1 of [Ehrenborg and Steingrímsson](https://doi.org/10.1006/aama.1999.0671).
- The conjecture in [A324608](https://oeis.org/A324608) already has a [reported proof](https://math.stackexchange.com/questions/4081203/).
- [MathOverflow 501419](https://mathoverflow.net/questions/501419/) has a [formal refutation recorded elsewhere](https://lefttosolve.com/p/mo-501419).

