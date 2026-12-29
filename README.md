# Sharp onset of column recurrences for digit down-variation

[中文说明与证明](Proof.zh.md) · [Lean 4 source](DownVariation.lean) · [Search notes](PriorArt.md)

Fix an integer base $b\ge2$. Read the digits of a positive integer $x$ from left to right. Its down-variation $D_b(x)$ is the sum of the positive drops between consecutive digits. Put $D_b(0)=0$ for recursion. List the positive integers of each level $D_b(x)=n$ in increasing order, with **column zero first**. Write $C_k(n)$ for the entry in column $k$. The base is implicit.

## Theorems

For every $k\ge0$ and $n\ge\max(1,k(b-1))$, putting $M=b-1$ gives

$$C_k(n+M)=b^2 C_k(n)+bM.$$

Equivalently, append digits $M,0$ to the original numeral. Subtract the formulas at consecutive rows to get

$$C_k(n+1+M)+b^2 C_k(n)=C_k(n+M)+b^2 C_k(n+1).$$

**Sharpness.** If $b\ge3$ and $k\ge1$, then at $n=k(b-1)-1$ the left side of the first display is strictly smaller than the right side. The left side of the second is strictly larger. Thus the stated threshold is minimal for both identities in this range. We make no optimality claim for base two or column zero.

Example for base three and column 2 (the third entry in each row):

| Starting row $n$ | $C_2(n)$ | $9C_2(n)+6$ | $C_2(n+2)$ |
|---:|---:|---:|---:|
| 3 | 61 | 555 | 543 |
| 4 | 168 | 1518 | 1518 |
| 5 | 543 | 4893 | 4893 |

## Reproduce

Install Lean 4.19.0 or use elan with the included toolchain file. Run in this directory.

~~~sh
lean --version
lean DownVariation.lean
~~~

Optional stricter check with Python 3.9+ and Lean on PATH:

~~~sh
python verify.py
~~~

This checks the compiler exit code and the printed axiom sets, then independently enumerates the example. No Mathlib, network service or external solver is used by the proof. The file verification.txt records the local run.

| Declaration in DigitColumns | Role |
|---|---|
| dv, rank, Entry | Recursive statistic, number of smaller positive hits and exact rank |
| exists_entry, unique_entry, column_exists | Existence and uniqueness, including row zero |
| classify, transfer, carry_entry | Order and rank preservation on a controlled prefix |
| grow, boost, double_start, enough | Uniform bound on the length of that prefix |
| column_law, recurrence | The two equalities above |
| cut_base, cut_step, cut_exists | Exact count before an explicit sequence of cutoffs |
| sharp, recurrence_sharp | Strict inequalities at the preceding row |

## Scope and provenance

This is an AI-assisted generalization of digit-variation questions posed by Clark Kimberling. The ternary recurrence and a base-four recurrence have existing proofs. Our target is the uniform all-base law with an optimal starting index in the stated range. No claim of priority or peer review is made. The correspondence between the Lean definitions and the intended mathematical problem should be read independently. See [prior art](PriorArt.md) before citing.

