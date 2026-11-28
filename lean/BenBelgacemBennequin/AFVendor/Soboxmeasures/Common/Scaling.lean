import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Poincare

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}

theorem finrank_Sp : Module.finrank ℝ (Sp N) = N := Module.finrank_fin_fun ℝ


theorem setLIntegral_comp_smul {R : ℝ} (hR : R ≠ 0) {B : Set (Sp N)} (hB : MeasurableSet B)
    (F : Sp N → ℝ≥0∞) :
    ∫⁻ z in (R • ·) ⁻¹' B, F (R • z) = ENNReal.ofReal |(R ^ N)⁻¹| * ∫⁻ y in B, F y := by
  have hpre : MeasurableSet ((R • ·) ⁻¹' B : Set (Sp N)) :=
    (measurable_const_smul R) hB
  rw [← lintegral_indicator hpre, ← lintegral_indicator hB]
  have h1 : ((R • ·) ⁻¹' B).indicator (fun z => F (R • z)) =
      fun z : Sp N => B.indicator F (MeasurableEquiv.smul₀ R hR z) := by
    funext z; rfl
  rw [h1, ← lintegral_map_equiv]
  change ∫⁻ y, B.indicator F y ∂Measure.map (fun x : Sp N => R • x) volume = _
  rw [Measure.map_addHaar_smul _ hR, lintegral_smul_measure, finrank_Sp, smul_eq_mul]













theorem HasWeakGrad.comp_smul {f : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hfg : HasWeakGrad univ f g) {ε : ℝ} (hε : ε ≠ 0) :
    HasWeakGrad univ (fun z => ε⁻¹ • f (ε • z)) (fun z => g (ε • z)) := by
  intro ψ hψ hcs _ v
  let ψ' : Sp N → ℝ := fun x => ψ (ε⁻¹ • x)
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := by
    exact hψ.comp (contDiff_id.const_smul ε⁻¹)
  have hcs' : HasCompactSupport ψ' := hcs.comp_smul (c := ε⁻¹) (inv_ne_zero hε)
  have hweak := hfg ψ' hψ' hcs' (subset_univ _) v
  let c : ℝ := |(ε ^ N)⁻¹|
  have hc : c ≠ 0 := by
    simp [c, hε]
  have hleft :
      (∫ z, fderiv ℝ ψ z v • (ε⁻¹ • f (ε • z))) =
        c • ∫ x, fderiv ℝ ψ' x v • f x := by
    have hchange := MeasureTheory.Measure.integral_comp_smul
      (volume : Measure (Sp N)) (fun x => fderiv ℝ ψ' x v • f x) ε
    rw [finrank_Sp] at hchange
    have heq : (fun z : Sp N =>
        (fun x => fderiv ℝ ψ' x v • f x) (ε • z)) =
        fun z => fderiv ℝ ψ z v • (ε⁻¹ • f (ε • z)) := by
      funext z
      simp only [ψ', fderiv_comp_smul]
      rw [inv_smul_smul₀ hε z]
      change (ε⁻¹ * fderiv ℝ ψ z v) • f (ε • z) =
        fderiv ℝ ψ z v • (ε⁻¹ • f (ε • z))
      rw [smul_smul]
      congr 1
      ring
    rw [← heq, hchange]
  have hright :
      (∫ z, ψ z • g (ε • z) v) = c • ∫ x, ψ' x • g x v := by
    have hchange := MeasureTheory.Measure.integral_comp_smul
      (volume : Measure (Sp N)) (fun x => ψ' x • g x v) ε
    rw [finrank_Sp] at hchange
    have heq : (fun z : Sp N => (fun x => ψ' x • g x v) (ε • z)) =
        fun z => ψ z • g (ε • z) v := by
      funext z
      change ψ (ε⁻¹ • (ε • z)) • g (ε • z) v = ψ z • g (ε • z) v
      rw [inv_smul_smul₀ hε]
    rw [← heq, hchange]
  have hweak' :
      (∫ x, fderiv ℝ ψ' x v • f x) = -∫ x, ψ' x • g x v := by
    simpa [ψ'] using hweak
  have hscaled := congrArg (fun z : Tgt m => c • z) hweak'
  have hcancel := congrArg (fun z : Tgt m => c⁻¹ • z) hscaled
  have hcancel' :
      (∫ x, fderiv ℝ ψ' x v • f x) = -∫ x, ψ' x • g x v := by
    simpa [smul_smul, hc] using hcancel
  rw [hleft, hright]
  calc
    c • ∫ x, fderiv ℝ ψ' x v • f x = c • (-∫ x, ψ' x • g x v) :=
      congrArg (fun z : Tgt m => c • z) hcancel'
    _ = -(c • ∫ x, ψ' x • g x v) := by rw [smul_neg]




theorem W1p0.rescale {p : ℝ≥0∞} {U : Set (Sp N)}
    {u : (Sp N → Tgt m) × (Sp N → Mat m N)} (hu : u ∈ W1p0 p U)
    {ε : ℝ} (hε : ε ≠ 0) :
    ((fun z => ε⁻¹ • u.1 (ε • z)), (fun z => u.2 (ε • z))) ∈
      W1p0 p ((ε • ·) ⁻¹' U) := by
  rcases hu with ⟨hu0, huLp, huGradLp, huweak⟩
  have hmap : Measure.map (fun z : Sp N => ε • z) volume =
      ENNReal.ofReal |(ε ^ N)⁻¹| • volume := by
    rw [Measure.map_addHaar_smul _ hε, finrank_Sp]
  have hcTop : ENNReal.ofReal |(ε ^ N)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfLp : MemLp (fun z => u.1 (ε • z)) p volume := by
    have h := huLp.smul_measure hcTop
    rw [← hmap] at h
    exact h.comp_of_map (measurable_const_smul ε).aemeasurable
  have hgLp : MemLp (fun z => u.2 (ε • z)) p volume := by
    have h := huGradLp.smul_measure hcTop
    rw [← hmap] at h
    exact h.comp_of_map (measurable_const_smul ε).aemeasurable
  refine ⟨?_, ?_, ?_, huweak.comp_smul hε⟩
  · intro z hz
    change ε⁻¹ • u.1 (ε • z) = 0
    rw [hu0 (ε • z) hz, smul_zero]
  · exact hfLp.const_smul ε⁻¹
  · exact hgLp

































end Soboxmeasures


end BenBelgacemBennequin
