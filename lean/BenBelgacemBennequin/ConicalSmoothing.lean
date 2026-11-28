import BenBelgacemBennequin.HomogeneousDeformation
import BenBelgacemBennequin.LogCutoff

/-!
# Relative smoothing from a homogeneous regular deformation

This module proves the analytic smoothing theorem: given a C¹ homogeneous
family of immersions beginning with a linear immersion, it constructs a
global C¹ immersion matching the final cone outside any prescribed radius.
The positive Jacobian and the gradient bound are uniform in that radius.

Construction of the family from an embedded spherical link, and hence the
topological ingredients of the final Ben Belgacem–Bennequin theorem, are
not asserted here.
-/

namespace BenBelgacemBennequin

open Set Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
/-- Complete analytic smoothing of a homogeneous regular deformation.
The hypothesis is an actual family of maps with C¹ regularity and rank two,
not an unproved topological theorem supplied as an axiom. -/
theorem exists_smoothing_of_homogeneous_deformation {H : ℝ × E2 → E3}
    (hhom : SpatiallyHomogeneous H)
    (hC1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 H (t, x))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 →
      0 < jacobian2Linear (spatialPart (fderiv ℝ H (t, x))))
    (A₀ : E2 →L[ℝ] E3)
    (hstart : ∀ x, H (0, x) = A₀ x) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ F : E2 → E3, ∃ r₀ : ℝ,
        0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
        (∀ x, ‖x‖ < r₀ → F x = A₀ x) ∧
        (∀ x, R ≤ ‖x‖ → F x = H (1, x)) ∧
        (∀ x, δ ≤ jacobian2 F x) ∧
        (∀ x, ‖fderiv ℝ F x‖ ≤ C) := by
  obtain ⟨m, C, D, hm, hC, hD, hbounds⟩ :=
    homogeneous_deformation_uniform_bounds hhom hC1 himm
  have hunit : basisVector 0 ≠ 0 := by
    intro hzero
    have hn := norm_basisVector (0 : Fin 2)
    simp [hzero] at hn
  have hA₀ : 0 < jacobian2Linear A₀ := by
    have hs := spatialPart_eq_of_linearSlice
      ((hC1 0 (by simp) (basisVector 0) hunit).differentiableAt one_ne_zero).hasFDerivAt
      A₀ hstart
    have hpositive := himm 0 (by simp) (basisVector 0) hunit
    rwa [hs] at hpositive
  let δ := min (m / 2) (jacobian2Linear A₀)
  have hδ : 0 < δ := lt_min (by linarith) hA₀
  refine ⟨δ, C + m / 2 + ‖A₀‖, hδ, by positivity, ?_⟩
  intro R hR
  have hspeedConstant : 0 ≤ 2 * C * D + D := by positivity
  obtain ⟨τ, r₀, hr₀, hrR, hτC1, hτrange, hτzero, hτone, hτspeed⟩ :=
    exists_radial_cutoff hm hspeedConstant hR
  let F := radialDeformation H τ
  have hnear : ∀ x : E2, ‖x‖ < r₀ → F x = A₀ x := by
    intro x hx
    by_cases hz : x = 0
    · subst x
      simp only [F, radialDeformation, hhom.map_zero, map_zero]
    · change H (τ ‖x‖, x) = A₀ x
      rw [hτzero ‖x‖ (norm_pos_iff.mpr hz) hx.le, hstart]
  have hnear₀ : F =ᶠ[𝓝 (0 : E2)] A₀ := by
    filter_upwards [Metric.ball_mem_nhds (0 : E2) hr₀] with x hx
    exact hnear x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hF₀ : HasFDerivAt F A₀ 0 := A₀.hasFDerivAt.congr_of_eventuallyEq hnear₀
  have hτat (x : E2) (hx : x ≠ 0) : ContDiffAt ℝ 1 τ ‖x‖ :=
    hτC1.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx))
  have hFaway (x : E2) (hx : x ≠ 0) : ContDiffAt ℝ 1 F x :=
    contDiffAt_radialDeformation hx (hC1 _ (hτrange _) x hx) (hτat x hx)
  have hFC1 : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      exact A₀.contDiff.contDiffAt.congr_of_eventuallyEq hnear₀
    · exact hFaway x hx
  refine ⟨F, r₀, hr₀, hrR, hFC1, hnear, ?_, ?_, ?_⟩
  · intro x hx
    change H (τ ‖x‖, x) = H (1, x)
    rw [hτone _ hx]
  · intro x
    by_cases hx : x = 0
    · subst x
      unfold jacobian2
      rw [hF₀.fderiv]
      exact min_le_right _ _
    obtain ⟨harea, hspatial, htime⟩ := hbounds _ (hτrange _) x hx
    have hspeed : |‖x‖ * deriv τ ‖x‖| * (2 * C * D) ≤ m / 2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) (abs_nonneg _)).trans
        (hτspeed _ (norm_pos_iff.mpr hx))
    have hlocal := jacobian2_radialDeformation_lower_bound hx
      ((hC1 _ (hτrange _) x hx).differentiableAt one_ne_zero).hasFDerivAt
      ((hτat x hx).differentiableAt one_ne_zero) harea hspatial htime hspeed
    exact (min_le_left _ _).trans hlocal
  · intro x
    by_cases hx : x = 0
    · subst x
      rw [hF₀.fderiv]
      linarith
    obtain ⟨_, hspatial, htime⟩ := hbounds _ (hτrange _) x hx
    have hspeed : |‖x‖ * deriv τ ‖x‖| * D ≤ m / 2 := by
      have hle : D ≤ 2 * C * D + D := by nlinarith [mul_nonneg hC hD]
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans
        (hτspeed _ (norm_pos_iff.mpr hx))
    have hlocal := norm_fderiv_radialDeformation_le hx
      ((hC1 _ (hτrange _) x hx).differentiableAt one_ne_zero).hasFDerivAt
      ((hτat x hx).differentiableAt one_ne_zero) hspatial htime hspeed
    exact hlocal.trans (le_add_of_nonneg_right (norm_nonneg A₀))

end BenBelgacemBennequin
