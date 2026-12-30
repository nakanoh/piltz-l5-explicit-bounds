module
public import Reduction

/-! Reference statements with checked proofs. -/
@[expose] public section
open PiltzDivisorProblem
namespace PiltzL5.Verified

theorem theoremA_initial {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ 512) :
    |piltzError 4 x| < min (1200 * x ^ (3/5:ℝ))
      (min (22000 * x ^ (11/20:ℝ)) (100000 * x ^ (67/125:ℝ))) :=
  by exact PiltzL5.initial hx hu

theorem separate_ranges {x : ℝ} (hx : 2 ≤ x) :
    (x ≤ 512 → |piltzError 4 x| < 1200 * x ^ (3/5:ℝ)) ∧
    (x ≤ 16384 → |piltzError 4 x| < 22000 * x ^ (11/20:ℝ)) ∧
    (x ≤ 262144 → |piltzError 4 x| < 100000 * x ^ (67/125:ℝ)) :=
  by exact PiltzL5.power_ranges hx

theorem global_logarithmic {x : ℝ} (hx : 1 ≤ x) :
    |piltzError 4 x| ≤ x * envelope (Real.log x) :=
  by exact PiltzL5.global_error hx

theorem main_term {x : ℝ} (hx : 0 < x) :
    (piltzMainTerm 4 x).re = x * cubic (Real.log x) :=
  by exact PiltzL5.main_cubic hx

theorem arithmetic_lower {x : ℝ} (hx : 1 ≤ x) :
    x * ((Real.log x - 1)^3 / 6) ≤ piltzSummatory 4 x :=
  by exact PiltzL5.count_four_lower hx

theorem arithmetic_upper {x : ℝ} (hx : 1 ≤ x) :
    piltzSummatory 4 x ≤ x * (1 + 3 * Real.log x + 3 / 2 * (Real.log x)^2 +
      1 / 6 * (Real.log x)^3) :=
  by exact PiltzL5.count_four_sharp hx

theorem regular_part {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₀ s - 1 / 2‖ ≤ ‖s‖ / (2 * s.re) :=
  by exact PiltzL5.regular_bound hs

theorem regular_coefficients (n : ℕ) :
    ‖iteratedDeriv (n + 1) riemannZeta₀ 1‖ ≤
      (n + 1).factorial * (19 / 25 : ℝ) / (3 / 4) ^ (n + 1) :=
  by exact PiltzL5.regular_derivatives n

theorem zeta_circle {s : ℂ} (hs : ‖s - 1‖ = 1 / 2) : ‖riemannZeta s‖ ≤ 3 :=
  by exact PiltzL5.zeta_bound hs

theorem coefficient_bounds :
    (1/2 ≤ c2 ∧ c2 ≤ 5/6) ∧ (-4 ≤ c1 ∧ c1 ≤ 11/2) ∧ (-11 ≤ c0 ∧ c0 ≤ 65/6) :=
  by exact PiltzL5.coefficients

theorem numerical_table {L : ℝ} (h : 25 ≤ L) :
    profile L < 0.00130 * L ^ 5 ∧
    (32 ≤ L → profile L < 0.00086 * L ^ 5) ∧
    (44 ≤ L → profile L < 0.00057 * L ^ 5) ∧
    (95 ≤ L → profile L < 0.00032 * L ^ 5) :=
  by exact PiltzL5.profile_table h

theorem numerical_powers {L : ℝ} (h : 25 ≤ L) :
    profile L < 1200 * Real.exp (L/10) ∧
    profile L < 22000 * Real.exp (L/20) ∧
    profile L < 100000 * Real.exp (9*L/250) :=
  by exact PiltzL5.profile_powers h

theorem numerical_U {L : ℝ} (hl : 25 ≤ L) :
    0.00130 * L^4 < Real.exp (L/4) :=
  by exact PiltzL5.profile_U hl

/-! The following statements have explicit analytic hypotheses. -/

theorem weighted_table {x : ℝ} (hx : 0 < x) (hl : 25 ≤ Real.log x)
    (hi : Inversion x) (hj : FourthMoment x) :
    |piltzError 4 x| < 0.00130 * W x ∧
    (32 ≤ Real.log x → |piltzError 4 x| < 0.00086 * W x) ∧
    (44 ≤ Real.log x → |piltzError 4 x| < 0.00057 * W x) ∧
    (95 ≤ Real.log x → |piltzError 4 x| < 0.00032 * W x) :=
  by exact PiltzL5.weighted_error hx hl hi hj

theorem interval_reduction (inv : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → Inversion x)
    (fourth : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → FourthMoment x) :
    (∀ x : ℝ, 2 ≤ x → target x) ↔
    (∀ x : ℝ, 512 < x → Real.log x < 25 → target x) :=
  by exact PiltzL5.reduce_A inv fourth

theorem theorems_AB
    (small : ∀ x : ℝ, 73 ≤ x → Real.log x < 25 → |piltzError 4 x| < U x)
    (inv : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → Inversion x)
    (fourth : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → FourthMoment x) :
    (∀ x : ℝ, 2 ≤ x → target x) ∧
    (∀ x : ℝ, 73 ≤ x → |piltzError 4 x| < U x) :=
  by exact PiltzL5.conditional_AB small inv fourth

end PiltzL5.Verified
