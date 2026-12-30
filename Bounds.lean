module
public import Arithmetic
public import Finite
public import Residue
public import Zeta

/-! Unconditional bounds for the contour-defined error. -/
@[expose] public section
open PiltzDivisorProblem
namespace PiltzL5

theorem coefficients :
    (1/2 ≤ c2 ∧ c2 ≤ 5/6) ∧ (-4 ≤ c1 ∧ c1 ≤ 11/2) ∧ (-11 ≤ c0 ∧ c0 ≤ 65/6) := by
  have ga : 1/2 < gamma := Real.one_half_lt_eulerMascheroniConstant
  have gb : gamma < 2/3 := Real.eulerMascheroniConstant_lt_two_thirds
  obtain ⟨al, au⟩ : -(11/10) ≤ alpha.re ∧ alpha.re ≤ 11/10 :=
    abs_le.mp ((Complex.abs_re_le_norm alpha).trans first_bound)
  obtain ⟨bl, bu⟩ : -3 ≤ beta.re ∧ beta.re ≤ 3 :=
    abs_le.mp ((Complex.abs_re_le_norm beta).trans second_bound)
  have low : 1/2 ≤ 6*gamma^2 - 4*gamma + 1 := by
    nlinarith [sq_nonneg (gamma - 1/2)]
  have high : 6*gamma^2 - 4*gamma + 1 ≤ 1 := by nlinarith
  have a : 0 ≤ gamma - 1/2 := by linarith
  have t : (gamma-1/2)^3 ≤ (1/6:ℝ)^3 := pow_le_pow_left₀ a (by linarith) 3
  have v : 0 ≤ 12*gamma - 4 := by linarith
  have u := mul_le_mul_of_nonneg_left al v
  have w := mul_le_mul_of_nonneg_left au v
  unfold c2 c1 c0
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · linarith [pow_nonneg a 3]
  · linarith

private theorem cubic_comparisons {t : ℝ} (ht : 0 ≤ t) :
    (1 + 3*t + 3/2*t^2 + 1/6*t^3) - cubic t ≤ 12 + 7*t + t^2 ∧
    cubic t - (t-1)^3 / 6 ≤ 11 + 5*t + 4/3*t^2 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := coefficients
  unfold cubic
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg t),
      mul_le_mul_of_nonneg_right c ht, e]
  · linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg t),
      mul_le_mul_of_nonneg_right d ht, f]

/-- Cancel the common log-cubed terms before taking the absolute value. -/
theorem global_error {x : ℝ} (hx : 1 ≤ x) :
    |piltzError 4 x| ≤ x * envelope (Real.log x) := by
  have hp := zero_lt_one.trans_le hx
  obtain ⟨ha,hb⟩ := cubic_comparisons (Real.log_nonneg hx)
  rw [piltzError, main_cubic hp, abs_sub_le_iff]
  constructor
  · have h := mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ (11 + 5*Real.log x +
        4/3*(Real.log x)^2))) hp.le
    unfold envelope
    linarith only [h, count_four_sharp hx]
  · have h := mul_le_mul_of_nonneg_left (hb.trans (le_max_right (12 + 7*Real.log x +
        (Real.log x)^2) _)) hp.le
    unfold envelope
    linarith only [h, count_four_lower hx]

theorem power_ranges {x : ℝ} (hx : 2 ≤ x) :
    (x ≤ 512 → |piltzError 4 x| < 1200 * x ^ (3/5:ℝ)) ∧
    (x ≤ 16384 → |piltzError 4 x| < 22000 * x ^ (11/20:ℝ)) ∧
    (x ≤ 262144 → |piltzError 4 x| < 100000 * x ^ (67/125:ℝ)) := by
  obtain ⟨a,b,c⟩ := finite_powers hx
  have h := global_error (show 1 ≤ x by linarith)
  exact ⟨fun t => h.trans_lt (a t), fun t => h.trans_lt (b t), fun t => h.trans_lt (c t)⟩

def target (x : ℝ) : Prop :=
  |piltzError 4 x| < min (1200*x^(3/5:ℝ))
    (min (22000*x^(11/20:ℝ)) (100000*x^(67/125:ℝ)))

theorem initial {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ 512) : target x := by
  obtain ⟨a,b,c⟩ := power_ranges hx
  exact lt_min (a hu) (lt_min (b (by linarith)) (c (by linarith)))

end PiltzL5
