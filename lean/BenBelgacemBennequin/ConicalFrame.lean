import BenBelgacemBennequin.HomogeneousDeformation
import BenBelgacemBennequin.EuclideanPlane

/-!
# Euler identity and the immersion criterion for a cone

For a positively homogeneous map, the radial differential is the map
itself. A nonvanishing cross product with the angular differential is
therefore exactly the rank-two condition in Cartesian coordinates.
-/

namespace BenBelgacemBennequin

open Filter
open scoped Topology

/-- Euler's identity for a differentiable positively homogeneous map. -/
theorem euler_identity {f : E2 → E3}
    (hhom : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    {x : E2} {A : E2 →L[ℝ] E3} (hf : HasFDerivAt f A x) : A x = f x := by
  have hfx : HasFDerivAt f A ((1 : ℝ) • x) := by simpa only [one_smul] using hf
  have hline : HasDerivAt (fun a : ℝ => f (a • x)) (A x) 1 := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      hfx.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have heq : (fun a : ℝ => f (a • x)) =ᶠ[𝓝 (1 : ℝ)] (fun a => a • f x) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact hhom a ha x
  have hlinear : HasDerivAt (fun a : ℝ => a • f x) (f x) 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const (f x)
  exact (hline.congr_of_eventuallyEq heq.symm).unique hlinear

theorem SpatiallyHomogeneous.euler {H : ℝ × E2 → E3} (hhom : SpatiallyHomogeneous H)
    {t : ℝ} {x : E2} {B : (ℝ × E2) →L[ℝ] E3} (hH : HasFDerivAt H B (t, x)) :
    spatialPart B x = H (t, x) :=
  euler_identity (fun a ha y => hhom a ha t y) (hasFDerivAt_spatialSlice hH)

/-- Rank two of a cone can be established directly from its radial
value and angular derivative, with no choice of polar angle. -/
theorem cone_jacobian_pos_of_cross {f : E2 → E3}
    (hhom : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    {x : E2} {A : E2 →L[ℝ] E3} (hx : x ≠ 0) (hf : HasFDerivAt f A x)
    (hcross : cross (f x) (A (quarterTurn x)) ≠ 0) :
    0 < jacobian2Linear A := by
  change 0 < ‖areaVector A‖
  apply norm_pos_iff.mpr
  apply (areaVector_ne_zero_iff_radial_frame A hx).mpr
  rwa [euler_identity hhom hf]

theorem homogeneous_deformation_jacobian_pos_of_cross {H : ℝ × E2 → E3}
    (hhom : SpatiallyHomogeneous H) {t : ℝ} {x : E2}
    {B : (ℝ × E2) →L[ℝ] E3} (hx : x ≠ 0) (hH : HasFDerivAt H B (t, x))
    (hcross : cross (H (t, x)) (spatialPart B (quarterTurn x)) ≠ 0) :
    0 < jacobian2Linear (spatialPart B) :=
  cone_jacobian_pos_of_cross (fun a ha y => hhom a ha t y) hx
    (hasFDerivAt_spatialSlice hH) hcross

end BenBelgacemBennequin
