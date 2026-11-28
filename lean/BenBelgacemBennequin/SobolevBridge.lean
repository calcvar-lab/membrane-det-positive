import BenBelgacemBennequin.VertexSmoothing
import Homogenization.AffSobolev

/-!
# Bridge to the Sobolev framework of `Homogenization`

The approximation theorem is stated in the Sobolev framework of the
`Homogenization` library (read only): `W1p N m p Ω` with genuine weak
gradients (`HasWeakGrad`) and the piecewise affine class `IsPWAffine`.
Maps `E2 → E3` of this project (Euclidean norms) are transported to the model
`Sp 2 → Tgt 3` (sup norms) by the coordinate equivalences. A map with bounded
derivative is Lipschitz, hence an element of `W^{1,p}(Ω)` on every bounded
measurable `Ω`, with its pointwise derivative as weak gradient.
-/

namespace BenBelgacemBennequin

open MeasureTheory Homogenization
open scoped ENNReal NNReal

noncomputable section

/-- Euclidean plane to the sup-norm model. -/
def toSp2 : E2 ≃L[ℝ] Sp 2 := EuclideanSpace.equiv (Fin 2) ℝ

/-- Euclidean space to the sup-norm model. -/
def toTgt3 : E3 ≃L[ℝ] Tgt 3 := EuclideanSpace.equiv (Fin 3) ℝ

/-- Transport of a map `E2 → E3` to the model `Sp 2 → Tgt 3`. -/
def toModel (F : E2 → E3) : Sp 2 → Tgt 3 := fun y => toTgt3 (F (toSp2.symm y))

theorem contDiff_toModel {n : WithTop ℕ∞} {F : E2 → E3} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (toModel F) :=
  toTgt3.contDiff.comp (hF.comp toSp2.symm.contDiff)

/-- A C¹ map with bounded derivative is Lipschitz. -/
theorem lipschitzWith_of_fderiv_bound {F : E2 → E3} {C : ℝ} (hF : ContDiff ℝ 1 F)
    (hC : ∀ x, ‖fderiv ℝ F x‖ ≤ C) : LipschitzWith C.toNNReal F :=
  lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable one_ne_zero) fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC x).trans (Real.le_coe_toNNReal C)

theorem lipschitz_toModel {F : E2 → E3} {K : ℝ≥0} (hF : LipschitzWith K F) :
    LipschitzWith (‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ * (K * ‖(toSp2.symm : Sp 2 →L[ℝ] E2)‖₊))
      (toModel F) :=
  (toTgt3 : E3 →L[ℝ] Tgt 3).lipschitz.comp
    (hF.comp (toSp2.symm : Sp 2 →L[ℝ] E2).lipschitz)

/-- A Lipschitz map is an element of `W^{1,p}(Ω)` on a bounded measurable set,
with its pointwise derivative as weak gradient. -/
theorem exists_w1p_of_lipschitz {N m : ℕ} {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ) {Ω : Set (Sp N)} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (p : ℝ≥0∞) :
    ∃ u : W1p N m p Ω, u.toFun = φ ∧ u.grad = fderiv ℝ φ := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  have hbound : ∀ y ∈ Ω, ‖φ y‖ ≤ ‖φ 0‖ + K * R := by
    intro y hy
    have h1 : ‖φ y - φ 0‖ ≤ K * ‖y‖ := by
      have := hK.dist_le_mul y 0
      rwa [dist_eq_norm, dist_zero_right] at this
    have h2 : ‖y‖ ≤ R := by simpa using hR hy
    calc ‖φ y‖ ≤ ‖φ 0‖ + ‖φ y - φ 0‖ := by
          rw [add_comm]; exact norm_le_norm_sub_add (φ y) (φ 0) |>.trans (le_of_eq (by ring))
      _ ≤ ‖φ 0‖ + K * R := by gcongr; exact h1.trans (by gcongr)
  have hmem : MemLp φ p (volume.restrict Ω) :=
    MemLp.of_bound hK.continuous.aestronglyMeasurable (‖φ 0‖ + K * R)
      ((ae_restrict_iff' hΩm).mpr (Filter.Eventually.of_forall hbound))
  have hgrad : MemLp (fderiv ℝ φ) p (volume.restrict Ω) :=
    MemLp.of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun y => norm_fderiv_le_of_lipschitz ℝ hK)
  exact ⟨⟨φ, fderiv ℝ φ, hmem, hgrad, hK.hasWeakGrad Ω⟩, rfl, rfl⟩

/-- The smoothings produced by the vertex lemma belong to `W^{1,p}(Ω)` on
every bounded measurable `Ω`, with their pointwise derivative as weak
gradient. -/
theorem exists_w1p_of_bounded_fderiv {F : E2 → E3} {C : ℝ} (hF : ContDiff ℝ 1 F)
    (hC : ∀ x, ‖fderiv ℝ F x‖ ≤ C) {Ω : Set (Sp 2)} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (p : ℝ≥0∞) :
    ∃ u : W1p 2 3 p Ω, u.toFun = toModel F ∧ u.grad = fderiv ℝ (toModel F) :=
  exists_w1p_of_lipschitz (lipschitz_toModel (lipschitzWith_of_fderiv_bound hF hC)) hΩ hΩm p

end

end BenBelgacemBennequin
