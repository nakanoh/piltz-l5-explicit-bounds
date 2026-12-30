module
public import Bounds
public import Tail

/-! The remaining analytic inputs are visible predicates. They are never supplied
as part of the unconditional results. The integral is on the positive half-line. -/
@[expose] public section
noncomputable section
open PiltzDivisorProblem MeasureTheory
namespace PiltzL5

def vertical (t : ℝ) : ℂ := 1/2 + (t : ℂ)*Complex.I

def momentIntegrand (x t : ℝ) : ℝ :=
  ‖riemannZeta (vertical t)‖^4 * (1 + t^2 / (2 * Real.sqrt x)^2)⁻¹ / ‖vertical t‖

def moment (x : ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), momentIntegrand x t

/-- The missing smoothed inversion inequality (1). -/
def Inversion (x : ℝ) : Prop :=
  |piltzError 4 x| / Real.sqrt x ≤
    1.001 * profileQ (Real.log x) + 1.001 / 3.14 * moment x

/-- Absolute integrability and the missing weighted fourth moment (8). -/
def FourthMoment (x : ℝ) : Prop :=
  IntegrableOn (momentIntegrand x) (Set.Ioi 0) ∧
  moment x ≤ 1800 + (2 * Real.sqrt (profileX (Real.log x)) +
    3.4 * Real.sqrt (profileB (Real.log x)))^2

def U (x : ℝ) : ℝ := x^(3/4:ℝ) * Real.log x
def W (x : ℝ) : ℝ := Real.sqrt x * (Real.log x)^5

theorem reduce_profile {x : ℝ} (hx : 0 < x) (hi : Inversion x) (hj : FourthMoment x) :
    |piltzError 4 x| ≤ Real.sqrt x * profile (Real.log x) := by
  rw [mul_comm, ← div_le_iff₀ (Real.sqrt_pos.mpr hx)]
  exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hj.2 (by norm_num :
    (0 : ℝ) ≤ 1.001 / 3.14)) _)

theorem weighted_error {x : ℝ} (hx : 0 < x) (hl : 25 ≤ Real.log x)
    (hi : Inversion x) (hj : FourthMoment x) :
    |piltzError 4 x| < 0.00130 * W x ∧
    (32 ≤ Real.log x → |piltzError 4 x| < 0.00086 * W x) ∧
    (44 ≤ Real.log x → |piltzError 4 x| < 0.00057 * W x) ∧
    (95 ≤ Real.log x → |piltzError 4 x| < 0.00032 * W x) := by
  have lift {c : ℝ} (h : profile (Real.log x) < c * (Real.log x)^5) :
      |piltzError 4 x| < c * W x := by
    refine (reduce_profile hx hi hj).trans_lt ?_
    rw [W, mul_left_comm]
    exact mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr hx)
  obtain ⟨a,b,c,d⟩ := profile_table hl
  exact ⟨lift a,fun t => lift (b t),fun t => lift (c t),fun t => lift (d t)⟩

theorem large_A {x : ℝ} (hx : 0 < x) (hl : 25 ≤ Real.log x)
    (hi : Inversion x) (hj : FourthMoment x) : target x := by
  have lift {c p t : ℝ} (h : profile (Real.log x) < c * Real.exp t)
      (ht : Real.log x / 2 + t = Real.log x * p) :
      |piltzError 4 x| < c * x ^ p := by
    apply (reduce_profile hx hi hj).trans_lt
    apply (mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr hx)).trans_eq
    rw [mul_left_comm, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx,
      Real.rpow_def_of_pos hx, ← Real.exp_add, ← ht, mul_one_div]
  obtain ⟨a,b,c⟩ := profile_powers hl
  exact lt_min (lift a (by ring)) (lt_min (lift b (by ring)) (lift c (by ring)))

private theorem exp_six : (509 : ℝ) < Real.exp (25/4) := by
  have h : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have k : (1.125 : ℝ) ≤ Real.exp (1/8) := by linarith [Real.add_one_le_exp (1/8)]
  have b := mul_le_mul (pow_le_pow_left₀ (by norm_num) h 6) (pow_le_pow_left₀
    (by norm_num) k 2) (by positivity) (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add] at b
  norm_num at b
  exact lt_of_lt_of_le (by norm_num) b

theorem profile_U {L : ℝ} (hl : 25 ≤ L) :
    0.00130 * L^4 < Real.exp (L/4) := by
  have a : 0 < L := by linarith
  have h : L/25 ≤ Real.exp ((L-25)/16) := by
    linarith [Real.add_one_le_exp ((L-25)/16)]
  have r := mul_le_mul (le_of_lt exp_six) (pow_le_pow_left₀ (by positivity) h 4)
    (by positivity) (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add, show 25/4 + (4:ℕ)*((L-25)/16) = L/4 by
    push_cast; ring] at r
  refine lt_of_lt_of_le ?_ r
  linarith only [pow_pos a 4]

theorem large_B {x : ℝ} (hx : 0 < x) (hl : 25 ≤ Real.log x)
    (hi : Inversion x) (hj : FourthMoment x) : |piltzError 4 x| < U x := by
  have h := profile_U hl
  have hp : 0 < Real.log x := by linarith
  refine (weighted_error hx hl hi hj).1.trans ?_
  calc
    0.00130 * W x = Real.sqrt x * (0.00130 * (Real.log x)^4) * Real.log x := by
      unfold W
      ring
    _ < Real.sqrt x * Real.exp (Real.log x/4) * Real.log x :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr hx)) hp
    _ = U x := by
      rw [U, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx,
        ← Real.exp_add, show Real.log x * (1/2) + Real.log x / 4 = Real.log x * (3/4) by ring]

private theorem mid_exp : 25 * Real.exp (15/4) < 1200 := by
  have h : Real.exp 4 ≤ (2.72:ℝ)^4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  have t : 1.25 ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
  have z := mul_le_mul_of_nonneg_left t (Real.exp_pos (15/4)).le
  rw [← Real.exp_add, show (15:ℝ)/4 + 1/4 = 4 by norm_num] at z
  linarith

theorem middle_A {x : ℝ} (hx : 1 ≤ x) (hl : Real.log x ≤ 25)
    (hu : |piltzError 4 x| < U x) : target x := by
  have hp := zero_lt_one.trans_le hx
  have hn := Real.log_nonneg hx
  have lift {c p b : ℝ} (ht : Real.log x * (3/4-p) ≤ b)
      (hb : 25 * Real.exp b < c) : |piltzError 4 x| < c * x ^ p := by
    apply hu.trans
    have h := (mul_le_mul hl (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le
      (by norm_num)).trans_lt hb
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hp p))
    rw [U, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, mul_assoc, ← Real.exp_add,
      show Real.log x * (3 / 4 - p) + Real.log x * p = Real.log x * (3/4) by ring,
      mul_comm]
  have h6 : 25 * Real.exp 6 < 22000 := by
    rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 6 ≠ 0)]
  exact lt_min (lift (by linarith) mid_exp)
    (lt_min (lift (by linarith) h6) (lift (b := 6) (by linarith) (by linarith)))

/-- Equivalence isolates the only remaining interval after the two analytic estimates. -/
theorem reduce_A (inv : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → Inversion x)
    (fourth : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → FourthMoment x) :
    (∀ x : ℝ, 2 ≤ x → target x) ↔
    (∀ x : ℝ, 512 < x → Real.log x < 25 → target x) := by
  constructor
  · exact fun a x hx _ => a x (by linarith)
  intro mid x hx
  rcases le_or_gt x 512 with h | h
  · exact initial hx h
  rcases le_or_gt 25 (Real.log x) with hL | hL
  · exact large_A (by linarith) hL (inv x hx hL) (fourth x hx hL)
  exact mid x h hL

theorem conditional_AB
    (small : ∀ x : ℝ, 73 ≤ x → Real.log x < 25 → |piltzError 4 x| < U x)
    (inv : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → Inversion x)
    (fourth : ∀ x : ℝ, 2 ≤ x → 25 ≤ Real.log x → FourthMoment x) :
    (∀ x : ℝ, 2 ≤ x → target x) ∧
    (∀ x : ℝ, 73 ≤ x → |piltzError 4 x| < U x) := by
  constructor
  · exact (reduce_A inv fourth).mpr fun x hx hl =>
      middle_A (by linarith) hl.le (small x (by linarith) hl)
  intro x hx
  rcases le_or_gt 25 (Real.log x) with h | h
  · exact large_B (by linarith) h (inv x (by linarith) h) (fourth x (by linarith) h)
  exact small x hx h

end PiltzL5
