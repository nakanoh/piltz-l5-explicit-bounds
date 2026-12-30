module
public import Definitions

/-! Group ordered factorizations by their last factor, retaining the exact floor.
The resulting reciprocal sum gives an elementary estimate for all orders. -/

@[expose] public section
open PiltzDivisorProblem Finset
namespace PiltzL5

private theorem positive_range (N : ℕ) : Icc 1 N = Ioc 0 N :=
  Finset.Icc_succ_left_eq_Ioc _ _

private theorem group_factors (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d) =
      ∑ a ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N / a), f d := by
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N with p.1 * p.2 = n, f p.2 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
      rw [← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hpos.ne' hle]
      exact (Nat.sum_divisorsAntidiagonal' (fun _ d => f d)).symm
    _ = ∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N with p.1 * p.2 ≤ N, f p.2 := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨ha, hd⟩ := mem_product.mp hp
      have hpos := Nat.mul_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hd).1
      simp [mem_Ioc, hpos]
    _ = _ := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter]
      have ha' := (mem_Ioc.mp ha).1
      have heq : {d ∈ Ioc 0 N | a * d ≤ N} = Ioc 0 (N / a) := by
        ext d
        simp only [mem_filter, mem_Ioc]
        rw [mul_comm, ← Nat.le_div_iff_mul_le ha']
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Nat.div_le_self N a)⟩, h.2⟩⟩
      rw [heq]

private theorem floor_quotient (x : ℝ) (a : ℕ) : ⌊x / a⌋₊ = ⌊x⌋₊ / a := by
  obtain rfl | ha := a.eq_zero_or_pos
  · simp
  have hap : 0 < (a : ℝ) := by exact_mod_cast ha
  have h : ∀ n : ℕ, n ≤ ⌊x / a⌋₊ ↔ n ≤ ⌊x⌋₊ / a := by
    intro n
    obtain rfl | hn := n.eq_zero_or_pos
    · simp
    rw [Nat.le_floor_iff' hn.ne', le_div_iff₀ hap, Nat.le_div_iff_mul_le ha,
        Nat.le_floor_iff' (Nat.mul_pos hn ha).ne', Nat.cast_mul]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

/-- Exact recursion, including all contributions at integral endpoints. -/
theorem count_rec (k : ℕ) (x : ℝ) :
    piltzSummatory (k+1) x =
      ∑ a ∈ Icc 1 ⌊x⌋₊, piltzSummatory k (x / a) := by
  simp only [piltzSummatory, piltzDivisor, Nat.cast_sum, positive_range, floor_quotient]
  exact group_factors (fun d => (piltzDivisor k d : ℝ)) _

theorem count_one (x : ℝ) : piltzSummatory 1 x = ⌊x⌋₊ := by
  unfold piltzSummatory
  calc
    _ = ∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      refine sum_congr rfl fun n hn => ?_
      have h : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt (mem_Icc.mp hn).1)
      simp [piltzDivisor, h]
    _ = _ := by simp [positive_range]

private theorem reciprocal_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹) ≤ 1 + Real.log N := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases h : n = 0
    · simp [h]
    have hn : 0 < (n : ℝ) := by positivity
    have hl := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / (n + 1) by positivity)
    rw [Real.log_div hn.ne' (by positivity)] at hl
    have he : (n : ℝ) / (n+1) + (n+1 : ℝ)⁻¹ = 1 := by field_simp
    rw [sum_Icc_succ_top (Nat.succ_pos n), Nat.cast_succ]
    linarith

/-- A harmonic estimate for any positive number of ordered factors. -/
theorem count_bound (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    piltzSummatory (k+1) x ≤ x * (1 + Real.log x)^k := by
  induction k generalizing x with
  | zero =>
    rw [count_one, pow_zero, mul_one]
    exact Nat.floor_le (zero_le_one.trans hx)
  | succ k ih =>
    have h0 : 0 ≤ x := zero_le_one.trans hx
    have hl := Real.log_nonneg hx
    have hN : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
    rw [count_rec]
    calc
      _ ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, x * (1 + Real.log x)^k * (a : ℝ)⁻¹ := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
        have hap : 1 ≤ (a : ℝ) := by exact_mod_cast ha1
        have hpos := zero_lt_one.trans_le hap
        have hay : 1 ≤ x / a := (one_le_div hpos).mpr ((Nat.le_floor_iff h0).mp ha2)
        have hay' := Real.log_nonneg hay
        calc
          _ ≤ x / a * (1 + Real.log (x / a))^k := ih hay
          _ ≤ x / a * (1 + Real.log x)^k := by
            have hle := Real.log_le_log (zero_lt_one.trans_le hay) (div_le_self h0 hap)
            gcongr
          _ = _ := by rw [div_eq_mul_inv]; ring
      _ = x * (1 + Real.log x)^k * (∑ a ∈ Icc 1 ⌊x⌋₊, (a : ℝ)⁻¹) := by rw [mul_sum]
      _ ≤ x * (1 + Real.log x)^k * (1 + Real.log x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (reciprocal_sum _).trans (add_le_add_right (Real.log_le_log hN (Nat.floor_le h0)) _)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem count_four {x : ℝ} (hx : 1 ≤ x) :
    piltzSummatory 4 x ≤ x * (1 + Real.log x)^3 :=
  count_bound 3 hx


private noncomputable def weight (b c t : ℝ) := 1 + b * t + c * t^2

private noncomputable def primitive (b c t : ℝ) := t + b / 2 * t^2 + c / 3 * t^3

/-- The integral between two consecutive logarithms dominates the right endpoint sum. -/
private theorem one_step {b c x y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : 0 < y)
    (hx : y + 1 ≤ x) :
    weight b c (Real.log (x / (y+1))) / (y+1) + primitive b c (Real.log (x / (y+1))) ≤
      primitive b c (Real.log (x / y)) := by
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hv := Real.log_nonneg ((one_le_div (by positivity : 0 < y+1)).mpr hx)
  have hu := Real.log_nonneg ((one_le_div hy).mpr (show y ≤ x by linarith))
  have hl : (y+1)⁻¹ ≤ Real.log (x / y) - Real.log (x / (y+1)) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < y / (y + 1) by positivity)
    rw [Real.log_div hy.ne' (by positivity)] at h
    have he : y / (y+1) + (y+1)⁻¹ = 1 := by field_simp
    rw [Real.log_div hpos.ne' hy.ne', Real.log_div hpos.ne' (by positivity)]
    linarith
  let u := Real.log (x / y)
  let v := Real.log (x / (y+1))
  have hu0 : 0 ≤ u := hu
  have hv0 : 0 ≤ v := hv
  have hw : 0 ≤ weight b c v := by unfold weight; positivity
  have hrem : 0 ≤ b / 2 * (u-v)^2 + c / 3 * (u-v)^2 * (u + 2*v) := by positivity
  rw [div_eq_mul_inv]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hl hw) _).trans ?_
  change weight b c v * (u - v) + primitive b c v ≤ primitive b c u
  unfold weight primitive
  linarith only [hrem]

private theorem weighted_sum {b c x : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) {n : ℕ}
    (hn : 1 ≤ n) (hle : (n : ℝ) ≤ x) :
    (∑ a ∈ Icc 1 n, weight b c (Real.log (x / a)) / a) +
      primitive b c (Real.log (x / n)) ≤
    weight b c (Real.log x) + primitive b c (Real.log x) := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ n ih =>
    by_cases h : n = 0
    · simp [h]
    have hn1 : 0 < (n : ℝ) := by positivity
    rw [Nat.cast_succ] at hle
    rw [sum_Icc_succ_top hn, Nat.cast_succ, add_assoc]
    exact (add_le_add_right (one_step hb hc hn1 hle) _).trans
      (ih (Nat.one_le_iff_ne_zero.mpr h) (by linarith))

private theorem raise_order (k : ℕ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ y : ℝ, 1 ≤ y → piltzSummatory k y ≤ y * weight b c (Real.log y))
    {x : ℝ} (hx : 1 ≤ x) :
    piltzSummatory (k+1) x ≤
      x * (weight b c (Real.log x) + primitive b c (Real.log x)) := by
  have h0 := zero_le_one.trans hx
  have hn : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hn0 : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
  have hnle := Nat.floor_le h0
  have hlog := Real.log_nonneg ((one_le_div hn0).mpr hnle)
  have hrem : 0 ≤ primitive b c (Real.log (x / ⌊x⌋₊)) := by unfold primitive; positivity
  rw [count_rec]
  calc
    _ ≤ x * (∑ a ∈ Icc 1 ⌊x⌋₊, weight b c (Real.log (x / a)) / a) := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
      have hap : 1 ≤ (a : ℝ) := by exact_mod_cast ha1
      have hay := (one_le_div (zero_lt_one.trans_le hap)).mpr ((Nat.le_floor_iff h0).mp ha2)
      exact (h _ hay).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right hrem).trans (weighted_sum hb hc hn hnle)) h0

private theorem count_three_sharp (x : ℝ) (hx : 1 ≤ x) :
    piltzSummatory 3 x ≤ x * weight 2 (1 / 2) (Real.log x) := by
  have h₂ : ∀ y : ℝ, 1 ≤ y → piltzSummatory 2 y ≤ y * weight 1 0 (Real.log y) := by
    intro y hy
    simpa [weight] using count_bound 1 hy
  refine (raise_order 2 (b := 1) (c := 0) (by norm_num) (by norm_num) h₂ hx).trans_eq ?_
  unfold weight primitive
  ring

/-- Summing the logarithmic polynomial at each convolution step saves a factor
of six on the leading term compared with the uniform harmonic estimate. -/
theorem count_four_sharp {x : ℝ} (hx : 1 ≤ x) :
    piltzSummatory 4 x ≤ x * (1 + 3 * Real.log x + 3 / 2 * (Real.log x)^2 +
      1 / 6 * (Real.log x)^3) := by
  refine (raise_order 3 (b := 2) (c := 1/2) (by norm_num) (by norm_num) count_three_sharp hx).trans_eq ?_
  unfold weight primitive
  ring


/-- Left endpoints give the reverse inequality for a nonnegative increasing density.
The last endpoint is at or below zero since the extra index exceeds x. -/
private theorem left_sum {F G : ℝ → ℝ}
    (hstep : ∀ u v, v ≤ u → 0 ≤ G u ∧ F u - F v ≤ G u * (u-v))
    (htail : ∀ v, v ≤ 0 → F v ≤ 0) {x : ℝ} (hx : 1 ≤ x) :
    F (Real.log x) ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, G (Real.log (x / a)) / a := by
  have hpos := zero_lt_one.trans_le hx
  have partial_sum (N : ℕ) :
      F (Real.log x) ≤ (∑ a ∈ Icc 1 N, G (Real.log (x / a)) / a) +
        F (Real.log (x / (N + 1))) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos n), Nat.cast_succ, add_assoc]
      apply ih.trans
      apply add_le_add_right
      let a : ℝ := n + 1
      have ha : 0 < a := by unfold a; positivity
      have hap : 0 < a + 1 := by positivity
      have hdiff : Real.log (x / a) - Real.log (x / (a+1)) ≤ a⁻¹ := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (a+1) / a by positivity)
        rw [Real.log_div hap.ne' ha.ne'] at h
        have he : (a+1) / a = 1 + a⁻¹ := by field_simp
        rw [Real.log_div hpos.ne' ha.ne', Real.log_div hpos.ne' hap.ne']
        linarith
      have hle : Real.log (x / (a+1)) ≤ Real.log (x / a) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hpos.le ha (by linarith))
      obtain ⟨hn, hs⟩ := hstep _ _ hle
      apply sub_le_iff_le_add.mp
      rw [div_eq_mul_inv]
      exact hs.trans (mul_le_mul_of_nonneg_left hdiff hn)
  have hlast : Real.log (x / (⌊x⌋₊ + 1)) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (Nat.lt_floor_add_one x).le)
  exact (partial_sum _).trans (add_le_of_nonpos_right (htail _ hlast))

private noncomputable def cut (t : ℝ) := max (t - 1) 0

private theorem cut_nonneg (t : ℝ) : 0 ≤ cut t := le_max_right _ _

private theorem cut_diff {u v : ℝ} (h : v ≤ u) : cut u - cut v ≤ u-v := by
  have h1 : v - 1 ≤ cut v := le_max_left _ _
  apply sub_le_iff_le_add.mpr
  exact max_le (by linarith) (by linarith [cut_nonneg v])

private theorem cut_tail {v : ℝ} (h : v ≤ 0) : cut v = 0 :=
  max_eq_right (by linarith)

private theorem count_two_lower (x : ℝ) (hx : 1 ≤ x) :
    x * cut (Real.log x) ≤ piltzSummatory 2 x := by
  have h0 := zero_le_one.trans hx
  have h := left_sum (F := fun t => t) (G := fun _ => 1)
    (fun _ _ _ => ⟨zero_le_one, by simp⟩) (fun _ ht => ht) hx
  unfold cut
  rw [mul_max_of_nonneg _ _ h0, mul_zero]
  apply max_le
  · rw [count_rec]
    calc
      _ ≤ x * (∑ a ∈ Icc 1 ⌊x⌋₊, 1 / (a : ℝ)) - ⌊x⌋₊ := by
        rw [mul_sub, mul_one]
        exact sub_le_sub (mul_le_mul_of_nonneg_left h h0) (Nat.floor_le h0)
      _ = ∑ a ∈ Icc 1 ⌊x⌋₊, (x / a - 1) := by
        rw [sum_sub_distrib, mul_sum]
        simp [positive_range, div_eq_mul_inv]
      _ ≤ _ := by
        refine sum_le_sum fun a _ => ?_
        rw [count_one]
        exact (Nat.sub_one_lt_floor _).le
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem raise_lower (k : ℕ) {F G : ℝ → ℝ}
    (hstep : ∀ u v, v ≤ u → 0 ≤ G u ∧ F u - F v ≤ G u * (u-v))
    (htail : ∀ v, v ≤ 0 → F v ≤ 0)
    (h : ∀ y : ℝ, 1 ≤ y → y * G (Real.log y) ≤ piltzSummatory k y)
    {x : ℝ} (hx : 1 ≤ x) : x * F (Real.log x) ≤ piltzSummatory (k+1) x := by
  have h0 := zero_le_one.trans hx
  refine (mul_le_mul_of_nonneg_left (left_sum hstep htail hx) h0).trans ?_
  rw [mul_sum, count_rec]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
  have hap : 1 ≤ (a : ℝ) := by exact_mod_cast ha1
  have hay := (one_le_div (zero_lt_one.trans_le hap)).mpr ((Nat.le_floor_iff h0).mp ha2)
  refine le_trans (le_of_eq ?_) (h _ hay)
  ring

private theorem count_three_lower (x : ℝ) (hx : 1 ≤ x) :
    x * (cut (Real.log x)^2 / 2) ≤ piltzSummatory 3 x := by
  refine raise_lower 2 (F := fun t => cut t ^ 2 / 2) (G := cut) ?_ ?_ count_two_lower hx
  · intro u v h
    have hu := cut_nonneg u
    refine ⟨hu, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (cut_diff h) hu, sq_nonneg (cut u - cut v)]
  · intro v hv
    simp [cut_tail hv]

/-- Matching leading coefficient of the cubic upper estimate. -/
theorem count_four_lower {x : ℝ} (hx : 1 ≤ x) :
    x * ((Real.log x - 1)^3 / 6) ≤ piltzSummatory 4 x := by
  have h0 := zero_le_one.trans hx
  have hle : Real.log x - 1 ≤ cut (Real.log x) := le_max_left _ _
  have hp : (Real.log x - 1)^3 ≤ cut (Real.log x)^3 :=
    (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_le_pow.mpr hle
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 6)) h0).trans ?_
  refine raise_lower 3 (F := fun t => cut t ^ 3 / 6) (G := fun t => cut t ^ 2 / 2)
    ?_ ?_ count_three_lower hx
  · intro u v h
    have hu := cut_nonneg u
    have hv := cut_nonneg v
    have he : 0 ≤ (cut u - cut v)^2 * (2 * cut u + cut v) := by positivity
    refine ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (cut_diff h) (sq_nonneg (cut u)), he]
  · intro v hv
    simp [cut_tail hv]

end PiltzL5
