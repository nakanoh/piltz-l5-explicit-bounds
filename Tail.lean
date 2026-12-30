module
public import Weighted
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A single polynomial certificate per exponent replaces the interval subdivision of §6.
All decimal literals are field elements. Only polynomial normalization and order are used
to check the three sums of nonnegative terms. -/

@[expose] public section
noncomputable section
namespace PiltzL5

private theorem exp_minorant {y : ℝ} (hy : 0 ≤ y) :
    54.59 * (1 + (y-4)/10)^10 ≤ Real.exp y := by
  have h4 : (54.59 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (54.59 : ℝ) ≤ (2.71828:ℝ)^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hp : 0 ≤ 1 + (y-4)/10 := by linarith
  have hl : 1 + (y-4)/10 ≤ Real.exp ((y-4)/10) := by
    linarith [Real.add_one_le_exp ((y-4)/10)]
  refine (mul_le_mul h4 (pow_le_pow_left₀ hp hl 10) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  norm_num
  ring

set_option maxHeartbeats 2500000 in
private theorem cert0 {L : ℝ} (h : 25 ≤ L) :
    profile L < 1200 * Real.exp (L/10) := by
  have h0 : 0 ≤ L := by linarith
  · refine lt_of_le_of_lt (profile_le h0 (by norm_num : (0 : ℝ) < 0.18)) ?_
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (exp_minorant (by positivity)) (by norm_num))
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h
    let u := t / 8
    have hu : 0 ≤ u := by unfold u; positivity
    have hs : 0 ≤
      11.972 * (u - 1.7)^2 +
      102.265 * (u - 1.8)^2 +
      122.402 * u * (u - 1.2)^2 +
      12.374 * u^2 * (u - 0.7)^2 := by positivity
    refine lt_of_le_of_lt (le_add_of_nonneg_right hs) ?_
    rw [← sub_pos]
    dsimp [profilePoly, profileQ, profileX, profileB, u]
    ring_nf
    positivity

set_option maxHeartbeats 2500000 in
private theorem cert1 {L : ℝ} (h : 25 ≤ L) :
    profile L < 22000 * Real.exp (L/20) := by
  have h0 : 0 ≤ L := by linarith
  · refine lt_of_le_of_lt (profile_le h0 (by norm_num : (0 : ℝ) < 0.04)) ?_
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (exp_minorant (by positivity)) (by norm_num))
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h
    let u := t / 70
    have hu : 0 ≤ u := by unfold u; positivity
    have hs : 0 ≤
      8854.034 * (u - 1.9)^2 +
      66694.879 * u * (u - 1.5)^2 +
      57465.702 * u^2 * (u - 1.2)^2 +
      128901.506 * u^2 * (u - 1.3)^2 +
      171408.053 * u^3 * (u - 1)^2 +
      95838.229 * u^3 * (u - 1.1)^2 +
      169639.799 * u^4 * (u - 0.9)^2 +
      35158.508 * u^5 * (u - 0.6)^2 := by positivity
    refine lt_of_le_of_lt (le_add_of_nonneg_right hs) ?_
    rw [← sub_pos]
    dsimp [profilePoly, profileQ, profileX, profileB, u]
    ring_nf
    positivity

set_option maxHeartbeats 2500000 in
private theorem cert2 {L : ℝ} (h : 25 ≤ L) :
    profile L < 100000 * Real.exp (9*L/250) := by
  have h0 : 0 ≤ L := by linarith
  · refine lt_of_le_of_lt (profile_le h0 (by norm_num : (0 : ℝ) < 0.02)) ?_
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (exp_minorant (by positivity)) (by norm_num))
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h
    let u := t / 119
    have hu : 0 ≤ u := by unfold u; positivity
    have hs : 0 ≤
      57186.757 * (u - 1.4)^2 +
      454633.616 * u * (u - 1.3)^2 +
      1595339.017 * u^2 * (u - 1.2)^2 +
      133995.316 * u^3 * (u - 1)^2 +
      2739170.903 * u^3 * (u - 1.1)^2 +
      1993040.034 * u^4 * (u - 0.9)^2 +
      771278.76 * u^4 * (u - 1)^2 +
      775909.464 * u^5 * (u - 0.8)^2 +
      153878.926 * u^6 * (u - 0.7)^2 +
      18215.052 * u^7 * (u - 0.6)^2 := by positivity
    refine lt_of_le_of_lt (le_add_of_nonneg_right hs) ?_
    rw [← sub_pos]
    dsimp [profilePoly, profileQ, profileX, profileB, u]
    ring_nf
    positivity

theorem profile_powers {L : ℝ} (h : 25 ≤ L) :
    profile L < 1200 * Real.exp (L/10) ∧
    profile L < 22000 * Real.exp (L/20) ∧
    profile L < 100000 * Real.exp (9*L/250) :=
  ⟨cert0 h, cert1 h, cert2 h⟩

end PiltzL5
