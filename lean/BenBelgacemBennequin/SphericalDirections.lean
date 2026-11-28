import BenBelgacemBennequin.ConicalFrame
import BenBelgacemBennequin.ConicalSmoothing

/-!
# From regular spherical directions to a homogeneous immersion

Only regularity, not injectivity of intermediate curves, is required.
The existence of a regular spherical homotopy from a given embedded link
is the topological result that remains to be established separately.
-/

namespace BenBelgacemBennequin

open Set Filter
open scoped Topology RealInnerProductSpace

/-- Angular differential expressed without a polar angle. -/
noncomputable def angularDerivative (Q : ℝ × E2 → E3) (t : ℝ) (x : E2) : E3 :=
  spatialPart (fderiv ℝ Q (t, x)) (quarterTurn x)

/-- Concrete data of a regular homotopy of spherical directions,
extended homogeneously with degree zero in the nonzero source variable.
No existence assertion is included in this structure. -/
structure SphericalRegularHomotopy where
  map : ℝ × E2 → E3
  degree_zero : ∀ a : ℝ, 0 < a → ∀ t x, map (t, a • x) = map (t, x)
  contDiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 map (t, x)
  norm_eq_one : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 → ‖map (t, x)‖ = 1
  angular_regular : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 →
    angularDerivative map t x ≠ 0

/-- The derivative of a sphere-valued spatial slice is orthogonal to
its value. This is deduced from the norm constraint, not assumed. -/
theorem spherical_spatial_inner_eq_zero {Q : ℝ × E2 → E3} {t : ℝ} {x : E2}
    {B : (ℝ × E2) →L[ℝ] E3} (hx : x ≠ 0)
    (hQ : HasFDerivAt Q B (t, x))
    (hnorm : ∀ y : E2, y ≠ 0 → ‖Q (t, y)‖ = 1) (v : E2) :
    ⟪Q (t, x), spatialPart B v⟫ = 0 := by
  have hs := (hasFDerivAt_spatialSlice hQ).norm_sq
  have heq : (fun y : E2 => ‖Q (t, y)‖ ^ 2) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [hnorm y hy, one_pow]
  have hz := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq heq
  have hlin := hs.unique hz
  have hv := congrArg (fun A : E2 →L[ℝ] ℝ => A v) hlin
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, zero_apply] at hv
  linarith

theorem SphericalRegularHomotopy.cross_angular_ne_zero (Q : SphericalRegularHomotopy)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E2} (hx : x ≠ 0) :
    cross (Q.map (t, x)) (angularDerivative Q.map t x) ≠ 0 := by
  have hvalue : Q.map (t, x) ≠ 0 := by
    intro hz
    have hn := Q.norm_eq_one t ht x hx
    simp [hz] at hn
  apply cross_ne_zero_of_orthogonal hvalue (Q.angular_regular t ht x hx)
  exact spherical_spatial_inner_eq_zero hx
    ((Q.contDiff t ht x hx).differentiableAt one_ne_zero).hasFDerivAt
    (fun y hy => Q.norm_eq_one t ht y hy) (quarterTurn x)

/-- Multiplying a direction field by a scalar amplitude. -/
def coneLift (Q : ℝ × E2 → E3) (b : ℝ × E2 → ℝ) (p : ℝ × E2) : E3 :=
  b p • Q p

theorem coneLift_homogeneous (Q : SphericalRegularHomotopy) {b : ℝ × E2 → ℝ}
    (hb : ∀ a : ℝ, 0 < a → ∀ t x, b (t, a • x) = a * b (t, x)) :
    SpatiallyHomogeneous (coneLift Q.map b) := by
  intro a ha t x
  simp only [coneLift, hb a ha, Q.degree_zero a ha, smul_smul]

theorem contDiffAt_coneLift {Q : ℝ × E2 → E3} {b : ℝ × E2 → ℝ} {p : ℝ × E2}
    (hQ : ContDiffAt ℝ 1 Q p) (hb : ContDiffAt ℝ 1 b p) :
    ContDiffAt ℝ 1 (coneLift Q b) p := hb.smul hQ

/-- Scalar-amplitude derivatives disappear from the radial/angular
cross product. -/
theorem cross_smul_spatial_update (q : E3) (A : E2 →L[ℝ] E3)
    (db : E2 →L[ℝ] ℝ) (b : ℝ) (v : E2) :
    cross (b • q) ((b • A + db.smulRight q) v) = b ^ 2 • cross q (A v) := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    cross_add_right, cross_smul_left, cross_smul_right, cross_self, smul_zero,
    add_zero, smul_smul, pow_two]

set_option maxHeartbeats 1000000 in
/-- Positive homogeneous amplitudes lift a spherical regular homotopy
to an actual homogeneous family of immersions. -/
theorem coneLift_jacobian_pos (Q : SphericalRegularHomotopy) {b : ℝ × E2 → ℝ}
    (hbHom : ∀ a : ℝ, 0 < a → ∀ t x, b (t, a • x) = a * b (t, x))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E2} (hx : x ≠ 0)
    (hbC1 : ContDiffAt ℝ 1 b (t, x)) (hbPos : 0 < b (t, x)) :
    0 < jacobian2Linear (spatialPart (fderiv ℝ (coneLift Q.map b) (t, x))) := by
  have hQ := (Q.contDiff t ht x hx).differentiableAt one_ne_zero |>.hasFDerivAt
  have hbSlice : ContDiffAt ℝ 1 (fun y : E2 => b (t, y)) x :=
    hbC1.comp (f := fun y : E2 => (t, y)) x (contDiffAt_const.prodMk contDiffAt_id)
  let db := fderiv ℝ (fun y : E2 => b (t, y)) x
  have hprod := (hbSlice.differentiableAt one_ne_zero).hasFDerivAt.smul
    (hasFDerivAt_spatialSlice hQ)
  have hH := (contDiffAt_coneLift (Q.contDiff t ht x hx) hbC1).differentiableAt
    one_ne_zero |>.hasFDerivAt
  have hA : spatialPart (fderiv ℝ (coneLift Q.map b) (t, x)) =
      b (t, x) • spatialPart (fderiv ℝ Q.map (t, x)) + db.smulRight (Q.map (t, x)) :=
    (hasFDerivAt_spatialSlice hH).unique hprod
  apply homogeneous_deformation_jacobian_pos_of_cross (coneLift_homogeneous Q hbHom) hx hH
  rw [hA]
  change cross (b (t, x) • Q.map (t, x))
    ((b (t, x) • spatialPart (fderiv ℝ Q.map (t, x)) + db.smulRight (Q.map (t, x)))
      (quarterTurn x)) ≠ 0
  rw [cross_smul_spatial_update]
  exact smul_ne_zero (pow_ne_zero 2 hbPos.ne') (Q.cross_angular_ne_zero ht hx)

end BenBelgacemBennequin
