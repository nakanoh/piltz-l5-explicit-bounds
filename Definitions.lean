module
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The four definitions below are copied from the fixed upstream revision in formalization.yaml. -/
@[expose] public section

open Complex Filter Asymptotics

namespace PiltzDivisorProblem

/--
The Piltz divisor function $d_k(n)$: the number of ordered $k$-tuples of positive integers whose
product is $n$. It is defined recursively by $d_0(n) = [n = 1]$ and
$d_{k+1}(n) = \sum_{d \mid n} d_k(d)$, so $d_1(n) = 1$ and $d_2(n)$ is the number of divisors
of $n$.
-/
def piltzDivisor : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, piltzDivisor k d

/-- The summatory function $D_k(x) = \sum_{n \le x} d_k(n)$. -/
noncomputable def piltzSummatory (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor k n : ℝ)

/--
The main term $x P_k(\log x)$ of $D_k(x)$, defined as the residue at $s = 1$ of
$\zeta(s)^k x^s / s$, computed as $(2\pi i)^{-1} \oint_{|s - 1| = 1/2} \zeta(s)^k x^s / s \, ds$.
The circle of radius $1/2$ encloses the pole $s = 1$ but not $s = 0$.
-/
noncomputable def piltzMainTerm (k : ℕ) (x : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ *
    ∮ s in C(1, 1 / 2), riemannZeta s ^ k * (x : ℂ) ^ s / s

/-- The error term $\Delta_k(x) = D_k(x) - x P_k(\log x)$. -/
noncomputable def piltzError (k : ℕ) (x : ℝ) : ℝ :=
  piltzSummatory k x - (piltzMainTerm k x).re

end PiltzDivisorProblem
