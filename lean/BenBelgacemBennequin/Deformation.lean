import BenBelgacemBennequin.RankOne
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Differential of a deformation evaluated at a variable radial time

The differential splits into the spatial differential plus a rank-one
term. This allows the area estimate to be applied directly in Cartesian
coordinates, without choosing a global polar angle.
-/

namespace BenBelgacemBennequin

/-- Spatial part of the differential of a time-dependent map. -/
def spatialPart (B : (ℝ × E2) →L[ℝ] E3) : E2 →L[ℝ] E3 :=
  B.comp (ContinuousLinearMap.inr ℝ ℝ E2)

/-- Time part of the differential of a time-dependent map. -/
def timePart (B : (ℝ × E2) →L[ℝ] E3) : E3 := B (1, 0)

/-- At a fixed time, the spatial differential is the differential of
the corresponding spatial slice. -/
theorem hasFDerivAt_spatialSlice {H : ℝ × E2 → E3} {t : ℝ} {x : E2}
    {B : (ℝ × E2) →L[ℝ] E3} (hH : HasFDerivAt H B (t, x)) :
    HasFDerivAt (fun y : E2 => H (t, y)) (spatialPart B) x := by
  exact hH.comp (f := fun y : E2 => (t, y)) x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

/-- Identify the spatial part when the whole spatial slice is linear. -/
theorem spatialPart_eq_of_linearSlice {H : ℝ × E2 → E3} {t : ℝ} {x : E2}
    {B : (ℝ × E2) →L[ℝ] E3} (hH : HasFDerivAt H B (t, x))
    (A : E2 →L[ℝ] E3) (hlinear : ∀ y, H (t, y) = A y) : spatialPart B = A := by
  have hs := hasFDerivAt_spatialSlice hH
  have heq : (fun y : E2 => H (t, y)) = A := funext hlinear
  rw [heq] at hs
  exact hs.unique A.hasFDerivAt

theorem differential_variable_time (B : (ℝ × E2) →L[ℝ] E3) (ℓ : E2 →L[ℝ] ℝ) :
    B.comp (ℓ.prod (ContinuousLinearMap.id ℝ E2)) =
      spatialPart B + ℓ.smulRight (timePart B) := by
  apply ContinuousLinearMap.ext
  intro y
  change B (ℓ y, y) = B (0, y) + ℓ y • B (1, 0)
  calc
    B (ℓ y, y) = B ((0, y) + ℓ y • (1, 0)) := by congr 1; ext <;> simp
    _ = B (0, y) + ℓ y • B (1, 0) := by rw [map_add, map_smul]

/-- Chain rule with the rank-one contribution written explicitly. -/
theorem hasFDerivAt_variable_time {H : ℝ × E2 → E3} {t : E2 → ℝ} {x : E2}
    {B : (ℝ × E2) →L[ℝ] E3} {ℓ : E2 →L[ℝ] ℝ}
    (hH : HasFDerivAt H B (t x, x)) (ht : HasFDerivAt t ℓ x) :
    HasFDerivAt (fun y => H (t y, y))
      (spatialPart B + ℓ.smulRight (timePart B)) x := by
  have h := hH.comp (f := fun y : E2 => (t y, y)) x (ht.prodMk (hasFDerivAt_id x))
  rw [differential_variable_time] at h
  exact h

/-- The radial scalar map has differential τ'(‖x‖) times the norm
differential at a nonzero point. -/
theorem hasFDerivAt_radial_time {τ : ℝ → ℝ} {x : E2} (hx : x ≠ 0)
    (hτ : DifferentiableAt ℝ τ ‖x‖) :
    HasFDerivAt (fun y : E2 => τ ‖y‖)
      (deriv τ ‖x‖ • fderiv ℝ (fun y : E2 => ‖y‖) x) x := by
  have hn := (differentiableAt_id.norm ℝ hx).hasFDerivAt
  have h := hτ.hasDerivAt.hasFDerivAt.comp x hn
  have hℓ : (ContinuousLinearMap.toSpanSingleton ℝ (deriv τ ‖x‖)).comp
      (fderiv ℝ (fun y : E2 => ‖y‖) x) =
      deriv τ ‖x‖ • fderiv ℝ (fun y : E2 => ‖y‖) x := by
    apply ContinuousLinearMap.ext
    intro y
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]
  change HasFDerivAt (fun y : E2 => τ ‖y‖)
    ((ContinuousLinearMap.toSpanSingleton ℝ (deriv τ ‖x‖)).comp
      (fderiv ℝ (fun y : E2 => ‖y‖) x)) x at h
  rwa [hℓ] at h

theorem norm_radial_time_differential {τ : ℝ → ℝ} {x : E2} (hx : x ≠ 0) :
    ‖deriv τ ‖x‖ • fderiv ℝ (fun y : E2 => ‖y‖) x‖ = |deriv τ ‖x‖| := by
  rw [norm_smul, Real.norm_eq_abs, norm_fderiv_norm (differentiableAt_id.norm ℝ hx), mul_one]

/-- Euclidean, coordinate-free evaluation of the radial interpolation. -/
noncomputable def radialDeformation (H : ℝ × E2 → E3) (τ : ℝ → ℝ) (x : E2) : E3 :=
  H (τ ‖x‖, x)

theorem hasFDerivAt_radialDeformation {H : ℝ × E2 → E3} {τ : ℝ → ℝ} {x : E2}
    {B : (ℝ × E2) →L[ℝ] E3} (hx : x ≠ 0)
    (hH : HasFDerivAt H B (τ ‖x‖, x)) (hτ : DifferentiableAt ℝ τ ‖x‖) :
    HasFDerivAt (radialDeformation H τ)
      (spatialPart B +
        (deriv τ ‖x‖ • fderiv ℝ (fun y : E2 => ‖y‖) x).smulRight (timePart B)) x :=
  hasFDerivAt_variable_time hH (hasFDerivAt_radial_time hx hτ)

theorem contDiffAt_radialDeformation {H : ℝ × E2 → E3} {τ : ℝ → ℝ} {x : E2}
    (hx : x ≠ 0) (hH : ContDiffAt ℝ 1 H (τ ‖x‖, x))
    (hτ : ContDiffAt ℝ 1 τ ‖x‖) : ContDiffAt ℝ 1 (radialDeformation H τ) x := by
  have htime := hτ.comp x (contDiffAt_id.norm ℝ hx)
  exact hH.comp (f := fun y : E2 => (τ ‖y‖, y)) x (htime.prodMk contDiffAt_id)

/-- Smallness of the logarithmic radial speed preserves the area lower
bound of a time-dependent homogeneous deformation at a nonzero point.
The estimates for the time and spatial partials are explicit hypotheses
of this local differential statement, not a substitute for constructing
the homotopy in the final theorem. -/
theorem jacobian2_radialDeformation_lower_bound {H : ℝ × E2 → E3} {τ : ℝ → ℝ}
    {x : E2} {B : (ℝ × E2) →L[ℝ] E3} {m C D : ℝ}
    (hx : x ≠ 0) (hH : HasFDerivAt H B (τ ‖x‖, x))
    (hτ : DifferentiableAt ℝ τ ‖x‖)
    (harea : m ≤ jacobian2Linear (spatialPart B))
    (hC : ‖spatialPart B‖ ≤ C) (hD : ‖timePart B‖ ≤ ‖x‖ * D)
    (hspeed : |‖x‖ * deriv τ ‖x‖| * (2 * C * D) ≤ m / 2) :
    m / 2 ≤ jacobian2 (radialDeformation H τ) x := by
  unfold jacobian2
  rw [(hasFDerivAt_radialDeformation hx hH hτ).fderiv]
  apply jacobian2Linear_rankOne_lower_bound harea
  rw [norm_radial_time_differential hx]
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  calc
    2 * ‖spatialPart B‖ * |deriv τ ‖x‖| * ‖timePart B‖
        ≤ 2 * C * |deriv τ ‖x‖| * (‖x‖ * D) := by gcongr
    _ = |‖x‖ * deriv τ ‖x‖| * (2 * C * D) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      ring
    _ ≤ m / 2 := hspeed

/-- The differential stays bounded when the weighted radial speed is
bounded and the time partial grows at most linearly with the radius. -/
theorem norm_fderiv_radialDeformation_le {H : ℝ × E2 → E3} {τ : ℝ → ℝ}
    {x : E2} {B : (ℝ × E2) →L[ℝ] E3} {C D b : ℝ}
    (hx : x ≠ 0) (hH : HasFDerivAt H B (τ ‖x‖, x))
    (hτ : DifferentiableAt ℝ τ ‖x‖)
    (hC : ‖spatialPart B‖ ≤ C) (hD : ‖timePart B‖ ≤ ‖x‖ * D)
    (hspeed : |‖x‖ * deriv τ ‖x‖| * D ≤ b) :
    ‖fderiv ℝ (radialDeformation H τ) x‖ ≤ C + b := by
  rw [(hasFDerivAt_radialDeformation hx hH hτ).fderiv]
  calc
    ‖spatialPart B +
        (deriv τ ‖x‖ • fderiv ℝ (fun y : E2 => ‖y‖) x).smulRight (timePart B)‖
        ≤ ‖spatialPart B‖ +
          ‖(deriv τ ‖x‖ • fderiv ℝ (fun y : E2 => ‖y‖) x).smulRight (timePart B)‖ :=
      norm_add_le _ _
    _ = ‖spatialPart B‖ + |deriv τ ‖x‖| * ‖timePart B‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_radial_time_differential hx]
    _ ≤ C + |deriv τ ‖x‖| * (‖x‖ * D) := by gcongr
    _ = C + |‖x‖ * deriv τ ‖x‖| * D := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      ring
    _ ≤ C + b := by linarith

end BenBelgacemBennequin
