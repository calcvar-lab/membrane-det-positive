import BenBelgacemBennequin.IntroRankOne

/-!
# Scalar quasiconvexity implies convexity

In one-dimensional source or target, every matrix is rank one (or zero). The finite
quasiconvex-to-rank-one theorem therefore gives ordinary convexity.
-/

open MeasureTheory
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- A matrix with one row is a rank-one tensor, using its single scalar component as the
covector. -/
theorem exists_rankOne_of_rows_eq_one {N : ℕ} (D : Mat 1 N) :
    ∃ a : Tgt 1, ∃ b : Sp N →L[ℝ] ℝ, D = rankOne a b := by
  let a : Tgt 1 := fun _ => 1
  let b : Sp N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp D
  refine ⟨a, b, ?_⟩
  ext x i
  fin_cases i
  simp [rankOne, a, b, ContinuousLinearMap.smulRight_apply]

/-- A matrix with one column is a rank-one tensor, using evaluation at its sole domain
coordinate. -/
theorem exists_rankOne_of_cols_eq_one {m : ℕ} (D : Mat m 1) :
    ∃ a : Tgt m, ∃ b : Sp 1 →L[ℝ] ℝ, D = rankOne a b := by
  let e : Sp 1 := fun j => if j = 0 then 1 else 0
  let a : Tgt m := D e
  let b : Sp 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  refine ⟨a, b, ?_⟩
  ext x i
  have hx : x = x 0 • e := by
    ext j
    fin_cases j
    simp [e]
  rw [hx]
  simp [rankOne, a, b, e, ContinuousLinearMap.smulRight_apply]

/-- In the scalar case, finite quasiconvexity implies convexity. -/
theorem scalar_quasiconvex_imp_convex_proof : scalar_quasiconvex_imp_convex := by
  intro m N W hdim hWm hfinite hqc
  have hrank : IsRankOneConvex W :=
    quasiconvex_finite_imp_rankOneConvex_proof (m := m) (N := N) (W := W)
      hWm hfinite hqc
  intro F F' t ht0 ht1
  rcases hdim with hm | hN
  · subst m
    obtain ⟨a, b, hD⟩ := exists_rankOne_of_rows_eq_one (F - F')
    have h := hrank F' a b t ht0 ht1
    have hleft : F' + t • rankOne a b = t • F + (1 - t) • F' := by
      rw [← hD]
      module
    have hright : F' + rankOne a b = F := by rw [← hD]; module
    rw [hleft, hright] at h
    exact h
  · subst N
    obtain ⟨a, b, hD⟩ := exists_rankOne_of_cols_eq_one (F - F')
    have h := hrank F' a b t ht0 ht1
    have hleft : F' + t • rankOne a b = t • F + (1 - t) • F' := by
      rw [← hD]
      module
    have hright : F' + rankOne a b = F := by rw [← hD]; module
    rw [hleft, hright] at h
    exact h

end

end BenBelgacemBennequin
