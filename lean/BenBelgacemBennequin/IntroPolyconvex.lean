import BenBelgacemBennequin.IntroDetCounterexample

/-!
# A conditional polyconvexity-to-quasiconvexity lemma

This separates the two classical ingredients in the polyconvexity argument: the
minor fields are null Lagrangians, and convex functions satisfy the integral
Jensen inequality. Both are explicit hypotheses here; neither is introduced as
an axiom.
-/

open MeasureTheory
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

/-- The cofactor matrix used in the polyconvex representation of the statement. -/
def cofactorLift3 (F : Mat 3 3) : Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin' (Matrix.transpose
      (Matrix.adjugate (LinearMap.toMatrix' (F : Sp 3 →ₗ[ℝ] Sp 3)))))

/-- The augmented vector of minors appearing in the definition of `IsPolyconvex3`. -/
def minorLift3 (F : Mat 3 3) : Mat 3 3 × Mat 3 3 × ℝ :=
  (F, cofactorLift3 F, matDet F)

theorem exists_fderiv_bound_of_mem_W1inf0 {φ : Sp 3 → Tgt 3}
    (hφ : φ ∈ (W1inf0 (unitCube 3) : Set (Sp 3 → Tgt 3))) :
    ∃ K : ℝ≥0, ∀ x, ‖fderiv ℝ φ x‖ ≤ K := by
  obtain ⟨K, hK⟩ := hφ.1
  exact ⟨K, fun x => norm_fderiv_le_of_lipschitz ℝ hK⟩

theorem integrable_fderiv_of_mem_W1inf0 {φ : Sp 3 → Tgt 3}
    (hφ : φ ∈ (W1inf0 (unitCube 3) : Set (Sp 3 → Tgt 3))) :
    Integrable (fderiv ℝ φ) (volume.restrict (unitCube 3)) := by
  obtain ⟨K, hK⟩ := hφ.1
  have hvol : volume (unitCube 3) = 1 := by
    rw [unitCube_eq_cube_one_center, volume_cube]
    simp
  haveI : IsFiniteMeasure (volume.restrict (unitCube 3)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict, hvol]
    simp
  have hconst : Integrable (fun _ : Sp 3 => (K : ℝ)) (volume.restrict (unitCube 3)) :=
    integrable_const _
  have hmeas : AEStronglyMeasurable (fderiv ℝ φ) (volume.restrict (unitCube 3)) :=
    (measurable_fderiv ℝ φ).aestronglyMeasurable
  apply hconst.mono' hmeas
  filter_upwards with x
  exact norm_fderiv_le_of_lipschitz ℝ hK

/-- The adjugate depends continuously on a matrix parameter, coefficient by coefficient. -/
theorem continuous_adjugate_param {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin 3) (Fin 3) ℝ) (hA : Continuous A) :
    Continuous fun x => (A x).adjugate := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have heq : (fun x => (A x).adjugate i j) =
      fun x => ((A x).updateRow j (Pi.single i 1)).det := by
    funext x
    exact Matrix.adjugate_apply (A x) i j
  rw [heq]
  apply Continuous.matrix_det
  fun_prop

/-- Convexity for an extended-real-valued function on the finite-dimensional minor space. -/
def IsConvexENNReal3 (g : Mat 3 3 × Mat 3 3 × ℝ → ℝ≥0∞) : Prop :=
  ∀ (z z' : Mat 3 3 × Mat 3 3 × ℝ) (t : ℝ), 0 < t → t < 1 →
    g (t • z + (1 - t) • z') ≤ ENNReal.ofReal t * g z +
      ENNReal.ofReal (1 - t) * g z'

/-- Explicit null-Lagrangian hypothesis for the complete minor vector. -/
def MinorLiftNullLagrangian3 : Prop :=
  ∀ (F : Mat 3 3) (φ : Sp 3 → Tgt 3),
    φ ∈ (W1inf0 (unitCube 3) : Set (Sp 3 → Tgt 3)) →
      ∫ y in unitCube 3, minorLift3 (F + fderiv ℝ φ y) = minorLift3 F

/-- Explicit integral Jensen hypothesis for convex extended-real-valued functions on the minor
space. This is the standard Jensen theorem isolated from the null-Lagrangian calculation. -/
def ConvexENNRealJensen3 : Prop :=
  ∀ (g : Mat 3 3 × Mat 3 3 × ℝ → ℝ≥0∞) (h : Sp 3 → Mat 3 3 × Mat 3 3 × ℝ),
    IsConvexENNReal3 g →
    AEStronglyMeasurable h (volume.restrict (unitCube 3)) →
    Integrable h (volume.restrict (unitCube 3)) →
      g (∫ y in unitCube 3, h y) ≤ ∫⁻ y in unitCube 3, g (h y)

/-- Measurability and integrability of the minor field associated with an admissible test. -/
def MinorLiftAdmissible3 : Prop :=
  ∀ (F : Mat 3 3) (φ : Sp 3 → Tgt 3),
    φ ∈ (W1inf0 (unitCube 3) : Set (Sp 3 → Tgt 3)) →
      AEStronglyMeasurable (fun y => minorLift3 (F + fderiv ℝ φ y))
        (volume.restrict (unitCube 3)) ∧
      Integrable (fun y => minorLift3 (F + fderiv ℝ φ y))
        (volume.restrict (unitCube 3))

/-- If the complete minor vector is a null Lagrangian and the integral Jensen inequality holds,
every measurable polyconvex integrand in dimension three is quasiconvex. -/
theorem polyconvex_imp_quasiconvex_of_minorNullLagrangian_of_jensen
    (hNull : MinorLiftNullLagrangian3) (hJensen : ConvexENNRealJensen3)
    (hAdmissible : MinorLiftAdmissible3) :
    polyconvex_imp_quasiconvex := by
  intro W _hWm hpoly
  obtain ⟨g, hgconv, hW⟩ := hpoly
  have hg : IsConvexENNReal3 g := hgconv
  intro F φ hφ
  let H : Sp 3 → Mat 3 3 × Mat 3 3 × ℝ :=
    fun y => minorLift3 (F + fderiv ℝ φ y)
  have hnull := hNull F φ hφ
  have hJ := hJensen g H hg
  obtain ⟨hHsm, hHint⟩ := hAdmissible F φ hφ
  calc
    W F = g (minorLift3 F) := by simpa [minorLift3, cofactorLift3] using hW F
    _ = g (∫ y in unitCube 3, H y) := by rw [hnull]
    _ ≤ ∫⁻ y in unitCube 3, g (H y) := hJ hHsm hHint
    _ = ∫⁻ y in unitCube 3, W (F + fderiv ℝ φ y) := by
      apply lintegral_congr_ae
      filter_upwards with y
      rw [hW]
      rfl

end

end BenBelgacemBennequin
