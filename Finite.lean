module

public import Definitions
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Convert the logarithmic envelope to each of the three explicit powers.
The comparisons use integer powers and a certified upper bound on log 2.
-/

@[expose] public section
noncomputable section
namespace PiltzL5

def envelope (t : ℝ) : ℝ :=
  max (12 + 7*t + t^2) (11 + 5*t + 4/3*t^2)

theorem envelope_mono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    envelope t ≤ envelope u := by
  unfold envelope
  exact max_le_max (by gcongr) (by gcongr)

private theorem compare_power {x p c : ℝ} (hx : 2 ≤ x) (k m n : ℕ) (b : ℝ)
    (hX : x ≤ (2 : ℝ)^k) (hn : n ≠ 0) (hb : 0 ≤ b)
    (hp : (1 - p) * n = (m : ℝ)) (hr : ((2 : ℝ)^k)^m ≤ b^n)
    (hc : b * envelope (k * 0.694) < c) :
    x * envelope (Real.log x) < c * x ^ p := by
  have h0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have htop : Real.log x ≤ k * 0.694 := by
    refine (Real.log_le_log h0 hX).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (by positivity)
  have hpow : x ^ (1 - p) ≤ b := by
    apply le_of_pow_le_pow_left₀ hn hb
    rw [← Real.rpow_mul_natCast h0.le, hp, Real.rpow_natCast]
    exact (pow_le_pow_left₀ h0.le hX m).trans hr
  have he : 0 ≤ envelope (Real.log x) := by
    unfold envelope
    exact le_max_of_le_left (by positivity)
  have hmid := (mul_le_mul hpow (envelope_mono hlog htop) he hb).trans_lt hc
  rw [Real.rpow_sub h0, Real.rpow_one, div_mul_eq_mul_div] at hmid
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos h0 p)).mp hmid

theorem finite_powers {x : ℝ} (hx : 2 ≤ x) :
    (x ≤ 512 → x * envelope (Real.log x) < 1200 * x ^ (3/5:ℝ)) ∧
    (x ≤ 16384 → x * envelope (Real.log x) < 22000 * x ^ (11/20:ℝ)) ∧
    (x ≤ 262144 → x * envelope (Real.log x) < 100000 * x ^ (67/125:ℝ)) := by
  refine ⟨fun h => compare_power hx 9 2 5 12.2 ?_ ?_ ?_ ?_ ?_ ?_,
    fun h => compare_power hx 14 9 20 79 ?_ ?_ ?_ ?_ ?_ ?_,
    fun h => compare_power hx 18 58 125 327 ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [envelope, max_def]
  all_goals assumption

end PiltzL5
