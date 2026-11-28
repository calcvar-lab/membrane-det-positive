import BenBelgacemBennequin.BBBStatement
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Reduction of the final statement to Euclidean estimates

The final statement is formulated in the sup-norm model `Sp 2 → Tgt 3`. Here
we transport C¹ regularity, Jacobians and the two `Lᵖ` convergences from the
Euclidean maps `E2 → E3` of this project to the model.
-/

namespace BenBelgacemBennequin

open MeasureTheory Filter Topology Homogenization Set
open scoped ENNReal NNReal

noncomputable section

theorem toSp2_symm_measurePreserving :
    MeasurePreserving (toSp2.symm : Sp 2 → E2) volume volume := by
  have h := PiLp.volume_preserving_toLp (Fin 2)
  exact h

theorem modelJacobian_toModel (F : E2 → E3) (x : Sp 2) :
    modelJacobian (toModel F) x = jacobian2 F (toSp2.symm x) := by
  unfold modelJacobian
  congr 1

theorem fderiv_toModel (F : E2 → E3) (x : Sp 2) :
    fderiv ℝ (toModel F) x =
      (toTgt3 : E3 →L[ℝ] Tgt 3).comp
        ((fderiv ℝ F (toSp2.symm x)).comp (toSp2.symm : Sp 2 →L[ℝ] E2)) := by
  have h : toModel F = toTgt3 ∘ (F ∘ toSp2.symm) := rfl
  rw [h, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]

/-- Transport of an `Lᵖ` norm from the model domain to the Euclidean domain. -/
theorem eLpNorm_comp_toSp2_symm {F : Type*} [NormedAddCommGroup F] {g : E2 → F}
    {Ω : Set (Sp 2)} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞}
    (hg : AEStronglyMeasurable g (volume.restrict (toSp2 ⁻¹' Ω))) :
    eLpNorm (g ∘ toSp2.symm) p (volume.restrict Ω) =
      eLpNorm g p (volume.restrict (toSp2 ⁻¹' Ω)) := by
  have hΩ' : MeasurableSet (toSp2 ⁻¹' Ω) := toSp2.continuous.measurable hΩ
  have hmp := toSp2_symm_measurePreserving.restrict_preimage hΩ'
  have hpre : (toSp2.symm : Sp 2 → E2) ⁻¹' (toSp2 ⁻¹' Ω) = Ω := by
    ext x; simp
  rw [hpre] at hmp
  exact eLpNorm_comp_measurePreserving hg hmp

theorem eLpNorm_toModel_sub_le {Ω : Set (Sp 2)} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞}
    {F G : E2 → E3}
    (hm : AEStronglyMeasurable (F - G) (volume.restrict (toSp2 ⁻¹' Ω))) :
    eLpNorm (toModel F - toModel G) p (volume.restrict Ω) ≤
      ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ • eLpNorm (F - G) p (volume.restrict (toSp2 ⁻¹' Ω)) := by
  rw [← eLpNorm_comp_toSp2_symm hΩ hm]
  apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.sub_apply, toModel, Function.comp_apply]
  rw [← map_sub]
  exact (toTgt3 : E3 →L[ℝ] Tgt 3).le_opNNNorm _

theorem eLpNorm_fderiv_toModel_sub_le {Ω : Set (Sp 2)} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞}
    {F G : E2 → E3}
    (hm : AEStronglyMeasurable (fun y => fderiv ℝ F y - fderiv ℝ G y)
      (volume.restrict (toSp2 ⁻¹' Ω))) :
    eLpNorm (fun x => fderiv ℝ (toModel F) x - fderiv ℝ (toModel G) x) p
        (volume.restrict Ω) ≤
      (‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ * ‖(toSp2.symm : Sp 2 →L[ℝ] E2)‖₊) •
        eLpNorm (fun y => fderiv ℝ F y - fderiv ℝ G y) p
          (volume.restrict (toSp2 ⁻¹' Ω)) := by
  rw [← eLpNorm_comp_toSp2_symm hΩ hm]
  apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
  refine Eventually.of_forall fun x => ?_
  simp only [fderiv_toModel, Function.comp_apply, ← ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.sub_comp]
  calc _ ≤ ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ *
        ‖(fderiv ℝ F (toSp2.symm x) - fderiv ℝ G (toSp2.symm x)).comp
          (toSp2.symm : Sp 2 →L[ℝ] E2)‖₊ := ContinuousLinearMap.opNNNorm_comp_le _ _
    _ ≤ ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ *
        (‖fderiv ℝ F (toSp2.symm x) - fderiv ℝ G (toSp2.symm x)‖₊ *
          ‖(toSp2.symm : Sp 2 →L[ℝ] E2)‖₊) := by
        gcongr; exact ContinuousLinearMap.opNNNorm_comp_le _ _
    _ = _ := by ring

/-- **Reduction of the final statement.** -/
theorem final_of_euclidean {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    {u : W1p 2 3 p Ω} {φ : E2 → E3} (hu : ∀ x ∈ Ω, u.toFun x = toModel φ x)
    (ψ : ℕ → E2 → E3) {δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ n, ContDiff ℝ 1 (ψ n))
    (hJ0 : ∀ n, ∀ y ∈ toSp2 ⁻¹' closure Ω, 0 < jacobian2 (ψ n) y)
    (hJ : ∀ n, ∀ y ∈ toSp2 ⁻¹' Ω, δ ≤ jacobian2 (ψ n) y)
    (hmv : ∀ n, AEStronglyMeasurable (ψ n - φ) (volume.restrict (toSp2 ⁻¹' Ω)))
    (hmg : ∀ n, AEStronglyMeasurable (fun y => fderiv ℝ (ψ n) y - fderiv ℝ φ y)
      (volume.restrict (toSp2 ⁻¹' Ω)))
    (hv : Tendsto (fun n => eLpNorm (ψ n - φ) p (volume.restrict (toSp2 ⁻¹' Ω)))
      atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (fun y => fderiv ℝ (ψ n) y - fderiv ℝ φ y) p
      (volume.restrict (toSp2 ⁻¹' Ω))) atTop (𝓝 0)) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  have hΩm := hΩ.measurableSet
  refine ⟨fun n => toModel (ψ n), δ, hδ, fun n => contDiff_toModel (hC n), ?_, ?_, ?_, ?_⟩
  · intro n x hx
    rw [modelJacobian_toModel]
    exact hJ0 n _ (by simpa using hx)
  · intro n x hx
    rw [modelJacobian_toModel]
    exact hJ n _ (by simpa using hx)
  · -- values
    have hae : ∀ n, eLpNorm (toModel (ψ n) - u.toFun) p (volume.restrict Ω) =
        eLpNorm (toModel (ψ n) - toModel φ) p (volume.restrict Ω) := by
      intro n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hΩm] with x hx
      simp [hu x hx]
    simp_rw [hae]
    have hb := ENNReal.Tendsto.const_mul (a := (‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ : ℝ≥0∞)) hv
      (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => zero_le) (fun n => by
        have := eLpNorm_toModel_sub_le hΩm (p := p) (hmv n)
        simpa [ENNReal.smul_def] using this)
  · -- gradients
    have hae : ∀ n, eLpNorm (fun x => fderiv ℝ (toModel (ψ n)) x - fderiv ℝ u.toFun x) p
          (volume.restrict Ω) =
        eLpNorm (fun x => fderiv ℝ (toModel (ψ n)) x - fderiv ℝ (toModel φ) x) p
          (volume.restrict Ω) := by
      intro n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hΩm] with x hx
      have heq : u.toFun =ᶠ[𝓝 x] toModel φ := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact hu y hy
      rw [heq.fderiv_eq]
    simp_rw [hae]
    have hb := ENNReal.Tendsto.const_mul
      (a := ((‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ * ‖(toSp2.symm : Sp 2 →L[ℝ] E2)‖₊ : ℝ≥0) : ℝ≥0∞))
      hg (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => zero_le) (fun n => by
        have := eLpNorm_fderiv_toModel_sub_le hΩm (p := p) (hmg n)
        simpa [ENNReal.smul_def] using this)

end

end BenBelgacemBennequin
