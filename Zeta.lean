module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
An explicit bound on the zeta factor of the contour integrand.
The centered fractional part in Abel summation gains a factor of two.
-/
@[expose] public section
noncomputable section

open MeasureTheory Filter Asymptotics Set Complex
open scoped Topology

namespace PiltzL5

private def saw (t : ℝ) : ℂ := ((Int.fract t - 1 / 2 : ℝ) : ℂ)

private theorem saw_measurable : Measurable saw :=
  continuous_ofReal.measurable.comp ((measurable_fract (R := ℝ)).sub_const (1 / 2 : ℝ))

private theorem saw_le (t : ℝ) : ‖saw t‖ ≤ 1 / 2 := by
  rw [saw, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]

private def remInt (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s - 1) * saw t

private theorem remInt_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ remInt s := by
  let f := (Ioi (1 : ℝ)).indicator saw
  have hloc : LocallyIntegrableOn f (Ioi 0) := by
    have hl : LocallyIntegrable saw := by
      refine (locallyIntegrable_const (1 : ℝ)).mono saw_measurable.aestronglyMeasurable ?_
      filter_upwards with t
      simpa using (saw_le t).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
    exact (hl.indicator measurableSet_Ioi).locallyIntegrableOn _
  have ht : f =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simp only [f, indicator_of_mem (mem_Ioi.mpr ht), neg_zero, Real.rpow_zero, norm_one]
    exact (saw_le t).trans (by norm_num)
  have hb : f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-s.re - 1))) := by
    apply IsBigO.of_bound'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    rw [show f t = 0 from indicator_of_notMem (not_lt.mpr (mem_Iio.mp ht).le) _, norm_zero]
    exact norm_nonneg _
  have hid : remInt = fun z : ℂ => mellin f (-z) := by
    funext z
    have hh : (fun t : ℝ => (t : ℂ) ^ (-z - 1) • f t) =
        (Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (-z - 1) * saw t) := by
      funext t
      rw [indicator_mul_right, smul_eq_mul]
    rw [mellin, hh, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), remInt]
  rw [hid]
  have hd : DifferentiableAt ℂ (mellin f) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc ht (by simpa using hs) hb (by simp)
  exact hd.comp s differentiableAt_id.neg

private theorem saw_mul_le (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖(t : ℂ) ^ (-s - 1) * saw t‖ ≤ t ^ (-s.re - 1) * (1 / 2 : ℝ) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_left (saw_le t) (Real.rpow_nonneg (by linarith) _)

private theorem remInt_le {s : ℂ} (hs : 0 < s.re) :
    ‖remInt s‖ ≤ 1 / (2 * s.re) := by
  have hh : -s.re - 1 < -1 := by linarith
  refine (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt hh zero_lt_one).mul_const (1 / 2 : ℝ))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => saw_mul_le s ht))).trans ?_
  rw [integral_mul_const, integral_Ioi_rpow_of_lt hh zero_lt_one, Real.one_rpow, sub_add_cancel]
  exact le_of_eq (by field_simp)

private theorem remInt_reg {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₀ s = 1 / 2 - s * remInt s := by
  have h0 : 0 < s.re := zero_lt_one.trans hs
  have hn : s ≠ 0 := ne_zero_of_re_pos h0
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hf : riemannZeta s = s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs]
    · simp [Nat.card_Icc]
    · simp [Nat.card_Icc]
      exact isBigO_refl _ _
  have hr : (-s).re < -1 := by simpa using hs
  have hr' : (-s - 1).re < -1 := by rw [sub_re, neg_re, one_re]; linarith
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * saw t) (Ioi 1) := by
    exact ((integrableOn_Ioi_rpow_of_lt (show -s.re - 1 < -1 by linarith) zero_lt_one).mul_const
      (1 / 2 : ℝ)).mono'
      ((integrableOn_Ioi_cpow_of_lt hr' zero_lt_one).aestronglyMeasurable.mul
        saw_measurable.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => saw_mul_le s ht))
  have he : (∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s)) -
      (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s - 1)) * (1 / 2) - remInt s := by
    rw [remInt, ← integral_mul_const,
      ← integral_sub (integrableOn_Ioi_cpow_of_lt hr zero_lt_one)
        ((integrableOn_Ioi_cpow_of_lt hr' zero_lt_one).mul_const _),
      ← integral_sub ((integrableOn_Ioi_cpow_of_lt hr zero_lt_one).sub'
        ((integrableOn_Ioi_cpow_of_lt hr' zero_lt_one).mul_const _)) hi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have hp : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
      exact (by simpa using (cpow_add (-s - 1) 1 (ofReal_ne_zero.mpr ht0.ne')))
    rw [hp, saw, Int.fract, ← natCast_floor_eq_intCast_floor ht0.le,
      show -(s + 1) = -s - 1 by ring]
    push_cast
    ring
  rw [he, integral_Ioi_cpow_of_lt hr zero_lt_one, integral_Ioi_cpow_of_lt hr' zero_lt_one,
    ofReal_one, one_cpow, one_cpow, sub_add_cancel] at hf
  rw [riemannZeta₀, ite_eq_right hs1, hf, show -s + 1 = -(s - 1) by ring]
  field_simp
  ring

/-- The centered Abel summation remainder, continued through the pole. -/
theorem regular_bound {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₀ s - 1 / 2‖ ≤ ‖s‖ / (2 * s.re) := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun z : ℂ => 1 / 2 - z * remInt z) U :=
    fun z hz => (differentiableAt_const _ |>.sub
      (differentiableAt_id.mul (remInt_diff hz))).differentiableWithinAt
  have h : riemannZeta₀ s = 1 / 2 - s * remInt s := by
    refine (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hU
      |>.eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd hU)
        (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ U by simp [U]) ?_ hs)
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with z hz
    exact remInt_reg hz
  rw [h, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul, div_eq_mul_one_div ‖s‖]
  exact mul_le_mul_of_nonneg_left (remInt_le hs) (norm_nonneg _)

/-- Cauchy's estimates after subtracting the center of the fractional-part range. -/
theorem regular_derivatives (n : ℕ) :
    ‖iteratedDeriv (n + 1) riemannZeta₀ 1‖ ≤
      (n + 1).factorial * (19 / 25 : ℝ) / (3 / 4) ^ (n + 1) := by
  have hd : Differentiable ℂ (fun z : ℂ => riemannZeta₀ z - 1 / 2) :=
    differentiable_riemannZeta₀.sub_const _
  have hcircle (s : ℂ) (hs : s ∈ Metric.sphere (1 : ℂ) (3 / 4)) :
      ‖riemannZeta₀ s - 1 / 2‖ ≤ 19 / 25 := by
    rw [mem_sphere_iff_norm] at hs
    have hr := abs_le.mp (abs_re_le_norm (s - 1))
    rw [hs, sub_re, one_re] at hr
    have hp : 0 < s.re := by linarith
    refine (regular_bound hp).trans ((div_le_iff₀ (by linarith : 0 < 2 * s.re)).mpr ?_)
    have ht := Complex.normSq_eq_norm_sq (s - 1)
    rw [Complex.normSq_apply, hs, sub_re, sub_im, one_re, one_im, sub_zero] at ht
    have hu := Complex.normSq_eq_norm_sq s
    rw [Complex.normSq_apply] at hu
    nlinarith [sq_nonneg (s.re - 625 / 1444), norm_nonneg s]
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 1)
    (by norm_num : (0 : ℝ) < 3 / 4) hd.diffContOnCl hcircle
  rw [iteratedDeriv_succ', deriv_sub_const_fun, ← iteratedDeriv_succ'] at h
  exact h

theorem first_bound : ‖iteratedDeriv 1 riemannZeta₀ 1‖ ≤ 11 / 10 :=
  (regular_derivatives 0).trans (by norm_num [Nat.factorial])

theorem second_bound : ‖iteratedDeriv 2 riemannZeta₀ 1‖ ≤ 3 :=
  (regular_derivatives 1).trans (by norm_num [Nat.factorial])

/-- A uniform numerical bound for the exact contour used in the main term. -/
theorem zeta_bound {s : ℂ} (hs : ‖s - 1‖ = 1 / 2) : ‖riemannZeta s‖ ≤ 3 := by
  have hr := abs_le.mp (abs_re_le_norm (s - 1))
  rw [hs, sub_re, one_re] at hr
  have hlo : 1 / 2 ≤ s.re := by linarith
  have hhi : s.re ≤ 3 / 2 := by linarith
  have hpos : 0 < s.re := by linarith
  have hn : s ≠ 1 := by intro h; norm_num [h] at hs
  have hc : (s.re - 1)^2 + s.im^2 = 1 / 4 := by
    have ht := Complex.normSq_eq_norm_sq (s - 1)
    rw [Complex.normSq_apply, hs, sub_re, sub_im, one_re, one_im, sub_zero] at ht
    nlinarith
  have ha : ‖s + 1‖ ≤ 4 / 5 * s.re + 13 / 10 := by
    have ht := Complex.normSq_eq_norm_sq (s + 1)
    rw [Complex.normSq_apply, add_re, add_im, one_re, one_im, add_zero] at ht
    nlinarith [sq_nonneg (s.re - 3 / 2), norm_nonneg (s + 1)]
  have hb : ‖s‖ ≤ 2 / 3 * s.re + 1 / 2 := by
    have ht := Complex.normSq_eq_norm_sq s
    rw [Complex.normSq_apply] at ht
    nlinarith [sq_nonneg (s.re - 3 / 2), norm_nonneg s]
  have he : ‖(s - 1)⁻¹ + 1 / 2‖ = ‖s + 1‖ := by
    rw [show (s - 1)⁻¹ + 1 / 2 = (s + 1) / (2 * (s - 1)) by
      have h := sub_ne_zero.mpr hn
      field_simp
      ring, norm_div, norm_mul, hs, norm_ofNat]
    norm_num
  rw [riemannZeta_eq_inv_sub_add hn,
      show (s - 1)⁻¹ + riemannZeta₀ s =
        ((s - 1)⁻¹ + 1 / 2) + (riemannZeta₀ s - 1 / 2) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (he.le.trans ha) (regular_bound hpos)).trans ?_)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < 2 * s.re)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

end PiltzL5
