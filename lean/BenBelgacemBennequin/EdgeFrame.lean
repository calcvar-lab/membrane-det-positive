import BenBelgacemBennequin.EdgeBand
import BenBelgacemBennequin.Scaling
import BenBelgacemBennequin.EuclideanPlane
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# From edge coordinates to the plane

For an orthonormal frame `(e₁, e₂)` of `E2` and a linear map `L : E2 → E3`,
`‖L e₁ × L e₂‖ = jacobian2Linear L`. Consequently a map written in edge
coordinates, `ψ(x) = P + Φ(⟨x - s, e₁⟩, ⟨x - s, e₂⟩)`, has Jacobian
`‖∂₁Φ × ∂₂Φ‖` at the corresponding point.
-/

namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

noncomputable section

theorem plane_eq_coords (v : E2) : v = v 0 • basisVector 0 + v 1 • basisVector 1 :=
  by ext i; fin_cases i <;> simp [basisVector]

/-- Change of orthonormal frame for the cross product of a linear image. -/
theorem cross_frame (L : E2 →L[ℝ] E3) (e₁ e₂ : E2) :
    cross (L e₁) (L e₂) =
      (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) • cross (L (basisVector 0)) (L (basisVector 1)) := by
  conv_lhs => rw [plane_eq_coords e₁, plane_eq_coords e₂]
  simp only [map_add, map_smul, cross_add_left, cross_add_right, cross_smul_left,
    cross_smul_right, cross_self, smul_zero, add_zero, zero_add]
  rw [cross_swap (L (basisVector 1)) (L (basisVector 0))]
  module

theorem frame_det_sq {e₁ e₂ : E2} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 1 := by
  have n1 := norm_sq_plane e₁
  have n2 := norm_sq_plane e₂
  rw [h₁] at n1; rw [h₂] at n2
  have hi : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
    rw [← h₁₂]; simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring
  nlinarith [sq_nonneg (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1)]

theorem jacobian2Linear_frame (L : E2 →L[ℝ] E3) {e₁ e₂ : E2} (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    ‖cross (L e₁) (L e₂)‖ = jacobian2Linear L := by
  rw [cross_frame, norm_smul, jacobian2Linear]
  have hd := frame_det_sq h₁ h₂ h₁₂
  have : |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| = 1 := by
    have := abs_mul_abs_self (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)
    nlinarith [abs_nonneg (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)]
  rw [Real.norm_eq_abs, this, one_mul]

/-- Edge coordinates of a point. -/
def edgeChart (s e₁ e₂ : E2) (x : E2) : ℝ × ℝ := (⟪x - s, e₁⟫, ⟪x - s, e₂⟫)

/-- The linear part of the edge chart. -/
def edgeChartLinear (e₁ e₂ : E2) : E2 →L[ℝ] ℝ × ℝ :=
  (innerSL ℝ e₁).prod (innerSL ℝ e₂)

theorem hasFDerivAt_edgeChart (s e₁ e₂ x : E2) :
    HasFDerivAt (edgeChart s e₁ e₂) (edgeChartLinear e₁ e₂) x := by
  have h : edgeChart s e₁ e₂ = fun x => edgeChartLinear e₁ e₂ x - edgeChartLinear e₁ e₂ s := by
    funext x
    simp [edgeChart, edgeChartLinear, inner_sub_left, real_inner_comm]
  rw [h]
  exact (edgeChartLinear e₁ e₂).hasFDerivAt.sub_const _

/-- **Jacobian in edge coordinates.** -/
theorem jacobian2_edgeChart {Φ : ℝ × ℝ → E3} {P : E3} {s e₁ e₂ x : E2}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    (hΦ : DifferentiableAt ℝ Φ (edgeChart s e₁ e₂ x)) {d₁ d₂ : E3}
    (hd₁ : HasDerivAt (fun t => Φ (t, (edgeChart s e₁ e₂ x).2)) d₁ (edgeChart s e₁ e₂ x).1)
    (hd₂ : HasDerivAt (fun t => Φ ((edgeChart s e₁ e₂ x).1, t)) d₂ (edgeChart s e₁ e₂ x).2) :
    jacobian2 (fun y => P + Φ (edgeChart s e₁ e₂ y)) x = ‖cross d₁ d₂‖ := by
  set y := edgeChart s e₁ e₂ x
  have hcomp : HasFDerivAt (fun y => P + Φ (edgeChart s e₁ e₂ y))
      ((fderiv ℝ Φ y).comp (edgeChartLinear e₁ e₂)) x :=
    (hΦ.hasFDerivAt.comp x (hasFDerivAt_edgeChart s e₁ e₂ x)).const_add P
  rw [jacobian2, hcomp.fderiv, ← jacobian2Linear_frame _ h₁ h₂ h₁₂]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  have hv1 : edgeChartLinear e₁ e₂ e₁ = (1, 0) := by
    simp [edgeChartLinear, real_inner_self_eq_norm_sq, h₁, h₁₂, h21]
  have hv2 : edgeChartLinear e₁ e₂ e₂ = (0, 1) := by
    simp [edgeChartLinear, real_inner_self_eq_norm_sq, h₂, h₁₂, h21]
  have hl1 : fderiv ℝ Φ y (1, 0) = d₁ := by
    have h := hΦ.hasFDerivAt.comp_hasDerivAt_of_eq y.1
      (HasDerivAt.prodMk (hasDerivAt_id y.1) (hasDerivAt_const y.1 y.2)) rfl
    simp only [Function.comp_def, id] at h
    exact h.unique hd₁
  have hl2 : fderiv ℝ Φ y (0, 1) = d₂ := by
    have h := hΦ.hasFDerivAt.comp_hasDerivAt_of_eq y.2
      (HasDerivAt.prodMk (hasDerivAt_const y.2 y.1) (hasDerivAt_id y.2)) rfl
    simp only [Function.comp_def, id] at h
    exact h.unique hd₂
  simp only [ContinuousLinearMap.comp_apply, hv1, hv2, hl1, hl2]

end

end BenBelgacemBennequin
