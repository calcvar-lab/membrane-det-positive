import BenBelgacemBennequin.SphericalDirections
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Explicit radial amplitude and the reduction to a spherical regular homotopy

The radius is interpolated geometrically: `‖x‖ * exp (t * log (‖f x‖ / ‖x‖))`.
At time zero it is `‖x‖`; at time one it is `‖f x‖`. Together with a regular
homotopy of unit directions, this produces the homogeneous immersion family
required by the analytic smoothing theorem.
-/

namespace BenBelgacemBennequin

open Set

/-- Geometric interpolation of radial lengths. The value at the source
origin is zero, independently of the values of the logarithm there. -/
noncomputable def radialAmplitude (f : E2 → E3) (p : ℝ × E2) : ℝ :=
  ‖p.2‖ * Real.exp (p.1 * Real.log (‖f p.2‖ / ‖p.2‖))

@[simp] theorem radialAmplitude_at_origin (f : E2 → E3) (t : ℝ) :
    radialAmplitude f (t, 0) = 0 := by simp [radialAmplitude]

@[simp] theorem radialAmplitude_at_zero (f : E2 → E3) (x : E2) :
    radialAmplitude f (0, x) = ‖x‖ := by simp [radialAmplitude]

theorem radialAmplitude_pos (f : E2 → E3) (t : ℝ) {x : E2} (hx : x ≠ 0) :
    0 < radialAmplitude f (t, x) := mul_pos (norm_pos_iff.mpr hx) (Real.exp_pos _)

theorem radialAmplitude_at_one {f : E2 → E3} {x : E2} (hx : x ≠ 0) (hfx : f x ≠ 0) :
    radialAmplitude f (1, x) = ‖f x‖ := by
  unfold radialAmplitude
  rw [one_mul, Real.exp_log (div_pos (norm_pos_iff.mpr hfx) (norm_pos_iff.mpr hx))]
  field_simp

theorem radialAmplitude_homogeneous {f : E2 → E3}
    (hf : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x) :
    ∀ a : ℝ, 0 < a → ∀ t x, radialAmplitude f (t, a • x) = a * radialAmplitude f (t, x) := by
  intro a ha t x
  simp only [radialAmplitude, hf a ha x, norm_smul_of_nonneg ha.le]
  rw [mul_div_mul_left _ _ ha.ne']
  ring

theorem contDiffAt_radialAmplitude {f : E2 → E3} {t : ℝ} {x : E2}
    (hx : x ≠ 0) (hfx : f x ≠ 0) (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (radialAmplitude f) (t, x) := by
  have hn : ContDiffAt ℝ 1 (fun p : ℝ × E2 => ‖p.2‖) (t, x) :=
    contDiffAt_snd.norm ℝ hx
  have hfn : ContDiffAt ℝ 1 (fun p : ℝ × E2 => ‖f p.2‖) (t, x) :=
    (hf.comp (t, x) contDiffAt_snd).norm ℝ hfx
  have hratio := hfn.div hn (norm_ne_zero_iff.mpr hx)
  have hlog := hratio.log (div_ne_zero (norm_ne_zero_iff.mpr hfx) (norm_ne_zero_iff.mpr hx))
  exact hn.mul ((contDiffAt_fst.mul hlog).exp)

set_option maxHeartbeats 1000000 in
/-- Reduction of relative cone smoothing to the existence of a regular
spherical homotopy with the prescribed endpoints. That existence is still
a separate topological obligation in the full project. -/
theorem exists_smoothing_of_spherical_regular_homotopy {f : E2 → E3}
    (hfHom : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    (hfC1 : ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hfNe : ∀ x : E2, x ≠ 0 → f x ≠ 0)
    (Q : SphericalRegularHomotopy) (A₀ : E2 →L[ℝ] E3)
    (hstart : ∀ x : E2, x ≠ 0 → Q.map (0, x) = ‖x‖⁻¹ • A₀ x)
    (hend : ∀ x : E2, x ≠ 0 → Q.map (1, x) = unitDirection (f x)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ F : E2 → E3, ∃ r₀ : ℝ,
        0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
        (∀ x, ‖x‖ < r₀ → F x = A₀ x) ∧
        (∀ x, R ≤ ‖x‖ → F x = f x) ∧
        (∀ x, δ ≤ jacobian2 F x) ∧
        (∀ x, ‖fderiv ℝ F x‖ ≤ C) := by
  let H := coneLift Q.map (radialAmplitude f)
  have hhom : SpatiallyHomogeneous H :=
    coneLift_homogeneous Q (radialAmplitude_homogeneous hfHom)
  have hHC1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 H (t, x) := by
    intro t ht x hx
    exact contDiffAt_coneLift (Q.contDiff t ht x hx)
      (contDiffAt_radialAmplitude hx (hfNe x hx) (hfC1 x hx))
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 →
      0 < jacobian2Linear (spatialPart (fderiv ℝ H (t, x))) := by
    intro t ht x hx
    exact coneLift_jacobian_pos Q (radialAmplitude_homogeneous hfHom) ht hx
      (contDiffAt_radialAmplitude hx (hfNe x hx) (hfC1 x hx)) (radialAmplitude_pos f t hx)
  have hHstart : ∀ x, H (0, x) = A₀ x := by
    intro x
    by_cases hx : x = 0
    · subst x
      simp [H, coneLift]
    · simp [H, coneLift, hstart x hx, smul_smul, norm_ne_zero_iff.mpr hx]
  have hfzero : f 0 = 0 := by
    have h := hfHom 2 (by norm_num) 0
    simp only [smul_zero, two_smul] at h
    exact add_eq_left.mp h.symm
  have hHend : ∀ x, H (1, x) = f x := by
    intro x
    by_cases hx : x = 0
    · subst x
      simp [H, coneLift, hfzero]
    · change radialAmplitude f (1, x) • Q.map (1, x) = f x
      rw [radialAmplitude_at_one hx (hfNe x hx), hend x hx]
      simp [unitDirection, smul_smul, norm_ne_zero_iff.mpr (hfNe x hx)]
  obtain ⟨δ, C, hδ, hC, hsmooth⟩ :=
    exists_smoothing_of_homogeneous_deformation hhom hHC1 himm A₀ hHstart
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro R hR
  obtain ⟨F, r₀, hr₀, hrR, hFC1, hnear, hfar, hJ, hD⟩ := hsmooth R hR
  exact ⟨F, r₀, hr₀, hrR, hFC1, hnear, fun x hx => (hfar x hx).trans (hHend x), hJ, hD⟩

end BenBelgacemBennequin
