**SELF-CONTAINED / EXPLICIT** for the initial intervals and logarithmic bound.

**CONDITIONAL / EXPLICIT** for the extension to the full half-line.

# Explicit bounds for the fourfold Piltz error

This is a partial Lean 4.36.0 formalization of Theorems A and B of the L5 Piltz study. The exact scope of each result is in [Solution.lean](Solution.lean). The upstream conjecture at exponent $3/8$ remains open in this project. No claim of priority is made.

## Unconditional results

For real $x$, write $L=\log x$. The error $\Delta_4(x)$ uses every integer from 1 through $\lfloor x\rfloor$, and subtracts the real part of the normalized positive circle integral of $\zeta(s)^4 x^s/s$ about 1 with radius $1/2$. [Definitions.lean](Definitions.lean) retains the four upstream definitions verbatim, including natural-number floor and the complex-valued main term.

| Bound on $\lvert\Delta_4(x)\rvert$ | Closed interval of real arguments |
| --- | --- |
| $<1200x^{3/5}$ | $2\le x\le512$ |
| $<22000x^{11/20}$ | $2\le x\le16384$ |
| $<100000x^{67/125}$ | $2\le x\le262144$ |

All three bounds hold simultaneously through 512. These endpoints describe the verified ranges. We do not claim they are optimal. For every $x\ge 1$ we prove

$$
|\Delta_4(x)|\le x\max\{12+7L+L^2,\ 11+5L+4L^2/3\}.
$$

The proof covers real intervals directly, including jumps. The following steps do not depend on precomputed zeta values, numerical sampling or the input study's Python verifier.

1. [Arithmetic.lean](Arithmetic.lean) groups ordered products by the last factor. Telescoping logarithmic differences give $x(L-1)^3/6\le D_4(x)\le x(1+3L+3L^2/2+L^3/6)$.
2. [Zeta.lean](Zeta.lean) uses a centered fractional-part integral and analytic continuation to bound the regular part $f(s)=\zeta(s)-1/(s-1)$ by $|f(s)-1/2|\le |s|/(2\Re s)$ in the right half-plane, with the removable value at 1. Cauchy's estimates on the circle of radius $3/4$ bound its first two derivatives at 1 by $11/10$ and $3$. A separate estimate proves $|\zeta(s)|\le3$ on the original contour.
3. [Residue.lean](Residue.lean) applies Cauchy's derivative formula on the original circle. The product rule through order three gives $M_4(x)=x(L^3/6+c_2L^2+c_1L+c_0)$ for $x>0$. The coefficients retain the derivatives of the regular part at 1.
4. [Bounds.lean](Bounds.lean) cancels the common cubic terms on both sides. [Finite.lean](Finite.lean) bounds the complementary powers by integer comparisons and uses a verified upper bound for $\log 2$.

## Numerical tail and the remaining hypotheses

[Weighted.lean](Weighted.lean) defines the exact real expression $P_*(L)$ in (9), with the diagonal and off-diagonal polynomials from (5) and (6). We prove all four rows for this expression with no analytic hypotheses.

| Lower limit on $L$ | Strict upper bound on $P_*(L)/L^5$ |
| ---: | ---: |
| 25 | 0.00130 |
| 32 | 0.00086 |
| 44 | 0.00057 |
| 95 | 0.00032 |

[Tail.lean](Tail.lean) proves $P_*(L)<\min(1200e^{L/10},22000e^{L/20},100000e^{9L/250})$ for every $L\ge25$. For each exponent the proof completes a square to obtain a polynomial upper bound and uses $e^y\ge54.59(1+(y-4)/10)^{10}$ for $y\ge0$. It exhibits nonnegative square terms in the difference. After subtracting them, normalization gives a polynomial in $L-25$ with positive coefficients. The kernel checks the certificates with exact arithmetic.

Applying these numerical facts to the actual divisor error requires two explicit hypotheses on $L\ge25$. Both appear in [Reduction.lean](Reduction.lean).

- **Inversion** is inequality (1) for the actual weighted integral on the critical line.
- **FourthMoment** requires integrability and the bound (8) on that integral. This includes the analytic work needed to justify the smoothing, truncation and cross-term estimates used to obtain (8).

Given those hypotheses, the three powers for every $x\ge 2$ are equivalent to their restriction to $512<x<e^{25}$. The theorem named **theorems_AB** also assumes the estimate $|\Delta_4(x)|<x^{3/4}\log x$ for $73\le x<e^{25}$. It then derives the full three-power statement and extends that last estimate to every $x\ge73$. The threshold's optimality, the countercheck at 72 and the study's best constants are outside this formalization.

## Reproduction

The [workflow](.github/workflows/verify.yml) pins Ubuntu 24.04 and the Lean release. The manifest locks Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. For a clean checkout with Lean, Python 3.11 or later, PyYAML, GNU coreutils and a working Bubblewrap installation, run the commands below in Bash. The workflow loads the AppArmor profile and probes namespace creation first.

~~~bash
set -euo pipefail
python3 scripts/manifest.py --check
sha256sum -c SHA256SUMS
python3 scripts/verify.py metadata
(cd evidence/duplicates && python3 -B verify.py)
mapfile -t modules < <(python3 scripts/verify.py imports)
lake exe cache get "${modules[@]}"
lake --wfail build
lake env lean Audit.lean
lake env python3 scripts/verify.py leanchecker
lake comparator
~~~

[Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) expose the same statements over shared, proved modules. They share the mathematical proofs. The comparator checks agreement and the kernel checks the proofs. The two entry points do not constitute independent proofs. [Audit.lean](Audit.lean) prints dependencies of all 16 targets. The three conditional declarations retain their hypotheses in their types. The only permitted axioms are propext, Quot.sound and Classical.choice.

## Provenance

The source is the [pinned Piltz file](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/PiltzDivisorProblem.lean). [formalization.yaml](formalization.yaml) gives the exact blob and input hashes. The upstream definitions retain their Apache-2.0 notice. The L5 input is identified by its digests and is not required to build the proofs.

[Public duplication audit](evidence/duplicates/scope.md) documents the all-state pull request and Palomar revision 4680 checks, including the positive Piltz control. The audit found no equivalent target in the reviewed metadata. Exhaustive theorem equivalence and historical priority are unverified.
