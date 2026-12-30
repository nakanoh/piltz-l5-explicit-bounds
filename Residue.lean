module
public import Definitions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination

/-! Extract all four coefficients of the main term from the specified positive circle.
We keep the two derivatives of the regular part as exact complex numbers. -/
@[expose] public section
noncomputable section
open Complex PiltzDivisorProblem
open scoped Topology
namespace PiltzL5

private def core (x : ℝ) (s : ℂ) := riemannZeta₁ s ^ 4 * (x : ℂ) ^ s / s

private theorem core_diff {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (core x) (Metric.closedBall 1 (1 / 2)) := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  intro s hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Metric.mem_closedBall, dist_zero_left] at hs
    norm_num at hs
  have hp : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
    (differentiable_id.const_cpow (Or.inl hxc)).differentiableAt
  exact (((differentiable_riemannZeta₁.differentiableAt.pow 4).mul hp).div
    differentiableAt_id hs0).differentiableWithinAt

private theorem residue {x : ℝ} (hx : 0 < x) :
    piltzMainTerm 4 x = iteratedDeriv 3 (core x) 1 / 6 := by
  have he : (∮ s in C(1, 1 / 2), riemannZeta s ^ 4 * (x : ℂ) ^ s / s) =
      ∮ s in C(1, 1 / 2), (1 / (s - 1) ^ (3 + 1 : ℕ)) • core x s := by
    refine circleIntegral.integral_congr (by norm_num) fun s hs => ?_
    have hs1 : s ≠ 1 := by
      rintro rfl
      rw [Metric.mem_sphere, dist_self] at hs
      norm_num at hs
    rw [core, smul_eq_mul, riemannZeta_eq_inv_sub_mul hs1, mul_pow, inv_pow, one_div]
    ring
  unfold piltzMainTerm
  rw [he, (core_diff hx).circleIntegral_one_div_sub_center_pow_smul (by norm_num) 3,
    smul_eq_mul]
  norm_num [Nat.factorial]
  field_simp [Real.pi_ne_zero, I_ne_zero]
  simp [I_sq]

/-- Taylor data at one, with factorials absorbed in the coefficients. -/
private structure Jet (f : ℂ → ℂ) (a b c d : ℂ) : Prop where
  smooth : ContDiffAt ℂ 3 f 1
  zero : f 1 = a
  one : iteratedDeriv 1 f 1 = b
  two : iteratedDeriv 2 f 1 = 2*c
  three : iteratedDeriv 3 f 1 = 6*d

private theorem Jet.mul {f g : ℂ → ℂ} {a b c d A B C D : ℂ}
    (u : Jet f a b c d) (v : Jet g A B C D) :
    Jet (fun s => f s * g s) (a*A) (b*A + a*B) (c*A + b*B + a*C)
      (d*A + c*B + b*C + a*D) := by
  refine ⟨u.smooth.mul v.smooth, by rw [u.zero, v.zero], ?_, ?_, ?_⟩
  all_goals
    rw [iteratedDeriv_fun_mul (u.smooth.of_le (by norm_num)) (v.smooth.of_le (by norm_num))]
    norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, u.zero, u.one, u.two,
      u.three, v.zero, v.one, v.two, v.three]
    ring

private theorem jet_id : Jet (fun s => s) 1 1 0 0 :=
  ⟨contDiffAt_id, rfl, by simp [iteratedDeriv_fun_id], by simp [iteratedDeriv_fun_id],
    by simp [iteratedDeriv_fun_id]⟩

private theorem jet_shift : Jet (fun s => s - 1) 0 1 0 0 := by
  refine ⟨contDiffAt_id.sub contDiffAt_const, by simp, ?_, ?_, ?_⟩
  all_goals
    simp only [show (fun s : ℂ => s - 1) = fun s => -1 + s by funext; ring]
    rw [iteratedDeriv_const_add (by norm_num)]
    simp [iteratedDeriv_fun_id]

abbrev gamma : ℝ := Real.eulerMascheroniConstant
abbrev alpha : ℂ := iteratedDeriv 1 riemannZeta₀ 1
abbrev beta : ℂ := iteratedDeriv 2 riemannZeta₀ 1

private theorem jet_zeta : Jet riemannZeta₁ 1 gamma alpha (beta / 2) := by
  have v : Jet riemannZeta₀ gamma alpha (beta/2) (iteratedDeriv 3 riemannZeta₀ 1/6) :=
    ⟨differentiable_riemannZeta₀.contDiff.contDiffAt, riemannZeta₀_one, rfl, by unfold beta; ring,
      by ring⟩
  have w := jet_shift.mul v
  refine ⟨differentiable_riemannZeta₁.contDiff.contDiffAt, riemannZeta₁_one, ?_, ?_, ?_⟩
  · unfold riemannZeta₁
    rw [iteratedDeriv_const_add (by norm_num), w.one]
    ring
  · unfold riemannZeta₁
    rw [iteratedDeriv_const_add (by norm_num), w.two]
    ring
  · unfold riemannZeta₁
    rw [iteratedDeriv_const_add (by norm_num), w.three]
    ring

private theorem jet_pow {x : ℝ} (hx : 0 < x) :
    Jet (fun s : ℂ => (x : ℂ) ^ s) x (x * (Real.log x : ℂ))
      (x * (Real.log x : ℂ)^2 / 2) (x * (Real.log x : ℂ)^3 / 6) := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hxc, ← Complex.ofReal_log hx.le]
  refine ⟨(Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [iteratedDeriv_cexp_const_mul, mul_one, ← Complex.ofReal_exp, Real.exp_log hx]
  all_goals ring

/-- Coefficient of log squared. -/
def c2 : ℝ := 2*gamma - 1/2
/-- Coefficient of log. -/
def c1 : ℝ := 4*alpha.re + 6*gamma^2 - 4*gamma + 1
/-- Constant coefficient. -/
def c0 : ℝ := 2*beta.re + (12*gamma-4)*alpha.re + 4*gamma^3 - 6*gamma^2 + 4*gamma - 1
def cubic (t : ℝ) : ℝ := t^3/6 + c2*t^2 + c1*t + c0

set_option maxHeartbeats 1500000 in
private theorem main_complex {x : ℝ} (hx : 0 < x) :
    piltzMainTerm 4 x = (x : ℂ) * ((Real.log x : ℂ)^3/6 +
      (2*(gamma : ℂ)-1/2)*(Real.log x : ℂ)^2 +
      (4*alpha + 6*(gamma : ℂ)^2 - 4*gamma + 1)*(Real.log x : ℂ) +
      (2*beta + (12*(gamma : ℂ)-4)*alpha + 4*(gamma : ℂ)^3 -
        6*(gamma : ℂ)^2 + 4*gamma - 1)) := by
  have hd : ContDiffAt ℂ 3 (core x) 1 :=
    ((core_diff hx).analyticAt (Metric.closedBall_mem_nhds _ (by norm_num))).contDiffAt
  have hjet : Jet (core x) (core x 1) (iteratedDeriv 1 (core x) 1)
      (iteratedDeriv 2 (core x) 1 / 2) (iteratedDeriv 3 (core x) 1 / 6) :=
    ⟨hd, rfl, rfl, by ring, by ring⟩
  have lhs := jet_id.mul hjet
  have sq := jet_zeta.mul jet_zeta
  have rhs := (sq.mul sq).mul (jet_pow hx)
  have he : (fun s => s * core x s) =ᶠ[𝓝 (1 : ℂ)]
      (fun s => riemannZeta₁ s * riemannZeta₁ s * (riemannZeta₁ s * riemannZeta₁ s) *
        (x : ℂ) ^ s) := by
    filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with s hs
    unfold core
    field_simp
  have e0 := lhs.zero.symm.trans (he.eq_of_nhds.trans rhs.zero)
  have e1 := lhs.one.symm.trans ((he.iteratedDeriv_eq 1).trans rhs.one)
  have e2 := lhs.two.symm.trans ((he.iteratedDeriv_eq 2).trans rhs.two)
  have e3 := lhs.three.symm.trans ((he.iteratedDeriv_eq 3).trans rhs.three)
  rw [residue hx]
  linear_combination e3 / 6 - e2 / 2 + e1 - e0

/-- The real part of the specified contour integral, for every positive real argument. -/
theorem main_cubic {x : ℝ} (hx : 0 < x) :
    (piltzMainTerm 4 x).re = x * cubic (Real.log x) := by
  rw [main_complex hx]
  simp [cubic, c2, c1, c0, pow_succ, Complex.mul_re, Complex.mul_im]

end PiltzL5
