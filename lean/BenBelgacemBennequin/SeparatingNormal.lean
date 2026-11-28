import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# A common positive normal for two nonopposite vectors

This replaces the erroneous independence of three vectors in the original
edge smoothing argument. Coplanar adjacent faces are allowed.
This file proves only the finite-dimensional algebraic ingredient.
-/

namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit vectors that are not opposite have a common strictly positive
inner product with their sum. -/
theorem unit_sum_inner_pos {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hop : u ≠ -v) :
    0 < ⟪u, u + v⟫ ∧ 0 < ⟪v, u + v⟫ := by
  have hsum : u + v ≠ 0 := by
    intro h
    exact hop (add_eq_zero_iff_eq_neg.mp h)
  have hpos : 0 < ‖u + v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum)
  have hsq := real_inner_self_eq_norm_sq (u + v)
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm v u, hu, hv] at hsq ⊢
  constructor <;> nlinarith

/-- Normalize a nonzero vector using its Euclidean norm. -/
noncomputable def unitDirection (u : E) : E := ‖u‖⁻¹ • u

theorem norm_unitDirection {u : E} (hu : u ≠ 0) : ‖unitDirection u‖ = 1 := by
  simp [unitDirection, norm_smul, norm_ne_zero_iff.mpr hu]

/-- The normalized vectors can be opposite only if the original vectors
are negative positive-scalar multiples. -/
theorem unitDirection_ne_neg {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hop : ¬ ∃ k : ℝ, 0 < k ∧ v = (-k) • u) :
    unitDirection u ≠ -unitDirection v := by
  intro h
  apply hop
  refine ⟨‖v‖ / ‖u‖, div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu), ?_⟩
  have hscaled := congrArg (fun z : E => ‖v‖ • z) h
  dsimp [unitDirection] at hscaled
  simp only [smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),
    one_smul] at hscaled
  rw [eq_neg_iff_add_eq_zero] at hscaled
  have heq : v = -((‖v‖ * ‖u‖⁻¹) • u) := by
    simpa only [neg_neg] using
      (congrArg Neg.neg (add_eq_zero_iff_eq_neg.mp hscaled)).symm
  simpa only [div_eq_mul_inv, neg_smul] using heq

/-- Two nonzero vectors which are not opposite have a common positive
normal, even when they are collinear with the same orientation. -/
theorem exists_common_positive_normal {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hop : ¬ ∃ k : ℝ, 0 < k ∧ v = (-k) • u) :
    ∃ ν : E, ν ≠ 0 ∧ 0 < ⟪u, ν⟫ ∧ 0 < ⟪v, ν⟫ := by
  let ν := unitDirection u + unitDirection v
  have hunit := unit_sum_inner_pos (norm_unitDirection hu) (norm_unitDirection hv)
    (unitDirection_ne_neg hu hv hop)
  have hupos : 0 < ⟪u, ν⟫ := by
    have h : 0 < ‖u‖⁻¹ * ⟪u, ν⟫ := by
      simpa only [ν, unitDirection, inner_smul_left, starRingEnd_apply, star_trivial] using hunit.1
    exact pos_of_mul_pos_right h (inv_nonneg.mpr (norm_nonneg u))
  have hvpos : 0 < ⟪v, ν⟫ := by
    have h : 0 < ‖v‖⁻¹ * ⟪v, ν⟫ := by
      simpa only [ν, unitDirection, inner_smul_left, starRingEnd_apply, star_trivial] using hunit.2
    exact pos_of_mul_pos_right h (inv_nonneg.mpr (norm_nonneg v))
  refine ⟨ν, ?_, hupos, hvpos⟩
  intro hzero
  simp [hzero] at hupos

/-- Quantitative lower bound for a positive combination of two vectors,
with an arbitrary error term. This is used for the smoothed edge normal. -/
theorem positive_combination_perturbation_lower_bound {u v w ν : E}
    {a b μ κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 ≤ μ)
    (hu : μ ≤ ⟪u, ν⟫) (hv : μ ≤ ⟪v, ν⟫) (hab : κ ≤ a + b)
    (hν : ν ≠ 0) :
    (κ * μ - ‖w‖ * ‖ν‖) / ‖ν‖ ≤ ‖a • u + b • v + w‖ := by
  have h₁ := mul_le_mul_of_nonneg_left hu ha
  have h₂ := mul_le_mul_of_nonneg_left hv hb
  have h₃ := mul_le_mul_of_nonneg_right hab hμ
  have hw := norm_inner_le_norm (𝕜 := ℝ) w ν
  rw [Real.norm_eq_abs] at hw
  have hw' : -‖w‖ * ‖ν‖ ≤ ⟪w, ν⟫ := by
    have := (abs_le.mp hw).1
    linarith
  have hlow : κ * μ - ‖w‖ * ‖ν‖ ≤ ⟪a • u + b • v + w, ν⟫ := by
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    nlinarith
  have hupper := norm_inner_le_norm (𝕜 := ℝ) (a • u + b • v + w) ν
  rw [Real.norm_eq_abs] at hupper
  apply (div_le_iff₀ (norm_pos_iff.mpr hν)).mpr
  exact hlow.trans ((le_abs_self _).trans hupper)

end BenBelgacemBennequin
