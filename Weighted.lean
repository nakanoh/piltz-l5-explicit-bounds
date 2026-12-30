module
public import Definitions

/-! Exact numerical consequences of the weighted fourth-moment profile.
These estimates concern the expression in (9). They do not assert the
analytic comparison between that expression and the Piltz error. -/

@[expose] public section
noncomputable section
namespace PiltzL5

def profileB (L : ℝ) : ℝ := L / 2 + 0.694

def profileQ (L : ℝ) : ℝ := L ^ 3 / 6 + 1.157 * L ^ 2 + 2.3 * L + 1.27

/-- The sum of (5) and (6), expanding the five terms of the latter. -/
def profileX (L : ℝ) : ℝ :=
  let v := profileB L + 2.1
  let y := profileB L + 2.4
  (v ^ 5 + 12.5 * v ^ 3 + 23.4375 * v + 64) / (120 * 1.64) +
    0.34 / 24 * (y ^ 4 + 4 * y ^ 3 + 12 * y ^ 2 + 24 * y + 24)

/-- Equation (9) with the upper bound on the weighted integral from (8). -/
def profile (L : ℝ) : ℝ :=
  1.001 * profileQ L + 1.001 / 3.14 *
    (1800 + (2 * Real.sqrt (profileX L) + 3.4 * Real.sqrt (profileB L)) ^ 2)

/-- A family of polynomial upper bounds obtained by completing the square. -/
def profilePoly (q L : ℝ) : ℝ :=
  1.001 * profileQ L + 1.001 / 3.14 *
    (1800 + (4 + q) * profileX L + (11.56 + 46.24 / q) * profileB L)

private theorem square_bound (a b q : ℝ) (hq : 0 < q) :
    (2 * a + 3.4 * b) ^ 2 ≤ (4 + q) * a ^ 2 + (11.56 + 46.24 / q) * b ^ 2 := by
  rw [← sub_nonneg]
  have he : (4 + q) * a ^ 2 + (11.56 + 46.24 / q) * b ^ 2 - (2 * a + 3.4 * b) ^ 2 =
      (q * a - 6.8 * b) ^ 2 / q := by
    field_simp
    ring
  rw [he]
  exact div_nonneg (sq_nonneg _) hq.le

theorem profile_le {L q : ℝ} (h : 0 ≤ L) (hq : 0 < q) :
    profile L ≤ profilePoly q L := by
  have hb : 0 ≤ profileB L := by unfold profileB; positivity
  have hx : 0 ≤ profileX L := by dsimp [profileX]; positivity
  have hs := square_bound (Real.sqrt (profileX L)) (Real.sqrt (profileB L)) q hq
  rw [Real.sq_sqrt hx, Real.sq_sqrt hb] at hs
  unfold profile profilePoly
  rw [add_assoc (1800 : ℝ)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hs 1800)
    (by norm_num : (0 : ℝ) ≤ 1.001 / 3.14)) _

set_option maxHeartbeats 1000000 in
/-- All four closed half-lines in the weighted table, using rational arithmetic. -/
theorem profile_table {L : ℝ} (h : 25 ≤ L) :
    profile L < 0.00130 * L ^ 5 ∧
    (32 ≤ L → profile L < 0.00086 * L ^ 5) ∧
    (44 ≤ L → profile L < 0.00057 * L ^ 5) ∧
    (95 ≤ L → profile L < 0.00032 * L ^ 5) := by
  have h0 : 0 ≤ L := by linarith
  refine ⟨?_, fun h32 => ?_, fun h44 => ?_, fun h95 => ?_⟩
  · refine lt_of_le_of_lt (profile_le h0 (by norm_num : (0 : ℝ) < 0.3)) ?_
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h
    rw [← sub_pos]
    dsimp [profilePoly, profileQ, profileX, profileB]
    ring_nf
    positivity
  · refine lt_of_le_of_lt (profile_le h0 (by norm_num : (0 : ℝ) < 0.2)) ?_
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h32
    rw [← sub_pos]
    dsimp [profilePoly, profileQ, profileX, profileB]
    ring_nf
    positivity
  · refine lt_of_le_of_lt (profile_le h0 (by norm_num : (0 : ℝ) < 0.15)) ?_
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h44
    rw [← sub_pos]
    dsimp [profilePoly, profileQ, profileX, profileB]
    ring_nf
    positivity
  · refine lt_of_le_of_lt (profile_le h0 (by norm_num : (0 : ℝ) < 0.05)) ?_
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h95
    rw [← sub_pos]
    dsimp [profilePoly, profileQ, profileX, profileB]
    ring_nf
    positivity

end PiltzL5
end
