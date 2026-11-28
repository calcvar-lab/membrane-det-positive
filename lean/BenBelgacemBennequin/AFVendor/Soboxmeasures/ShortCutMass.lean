import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.TraceLemma
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Decomposition

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/




























open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}


theorem isFiniteMeasure_variation (ν : VectorMeasure (Sp N) (Rl l)) :
    IsFiniteMeasure ν.variation := by
  have hle : ν.variation ≤ ∑ i, (comp ν i).totalVariation := by
    refine VectorMeasure.variation_le_of_forall_enorm_le fun t ht => ?_
    calc ‖ν t‖ₑ ≤ ∑ i, ‖ν t i‖ₑ := enorm_le_sum_rl _
      _ ≤ ∑ i, (comp ν i).totalVariation t := by
        gcongr with i
        exact SignedMeasure.enorm_le_totalVariation (comp ν i) t
      _ = (∑ i, (comp ν i).totalVariation) t := by simp [Measure.coe_finsetSum]
  exact isFiniteMeasure_of_le _ hle


noncomputable abbrev smulPair (l : ℕ) : ℝ →L[ℝ] Rl l →L[ℝ] Rl l := ContinuousLinearMap.lsmul ℝ ℝ


theorem integral_smulPair_apply (ν : VectorMeasure (Sp N) (Rl l)) {φ : Sp N → ℝ}
    (hφ : Integrable φ ν.variation) (i : Fin l) :
    (ν.integral φ (smulPair l)) i =
      ν.integral (fun y => φ y • EuclideanSpace.single i (1 : ℝ)) (innerSL ℝ) := by
  set S : ℝ →L[ℝ] Rl l := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hS : ∀ y, φ y • EuclideanSpace.single i (1 : ℝ) = S (φ y) := fun y => by simp [S]
  have h1 : (ν.integral φ (smulPair l)) i =
      (EuclideanSpace.proj i : Rl l →L[ℝ] ℝ) (ν.integral φ (smulPair l)) := rfl
  rw [h1, VectorMeasure.continuousLinearMap_apply_integral hφ]
  simp_rw [hS]
  rw [VectorMeasure.integral_continuousLinearMap_comp hφ]
  congr 1
  ext v
  simp only [S, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul]
  rw [innerSL_apply_apply]
  simp [PiLp.inner_apply, PiLp.single_apply]


theorem integrable_of_bound (ν : VectorMeasure (Sp N) (Rl l)) {φ : Sp N → ℝ} (hφc : Continuous φ)
    {K : ℝ} (hK : ∀ y, |φ y| ≤ K) : Integrable φ ν.variation := by
  have := isFiniteMeasure_variation ν
  exact Integrable.of_bound hφc.aestronglyMeasurable K (Eventually.of_forall fun y => by
    simpa [Real.norm_eq_abs] using hK y)




























theorem norm_sub_integral_le (ν : VectorMeasure (Sp N) (Rl l)) {s K : Set (Sp N)}
    (hs : MeasurableSet s) (hK : MeasurableSet K) {φ : Sp N → ℝ} (hφc : Continuous φ)
    (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1) (hφs : ∀ y ∉ s, φ y = 0) (hφK : ∀ y ∈ K, φ y = 1) :
    ‖ν s - ν.integral φ (smulPair l)‖ ≤ (ν.variation (s \ K)).toReal := by
  have := isFiniteMeasure_variation ν
  have hφi : Integrable φ ν.variation :=
    integrable_of_bound ν hφc (K := 1) fun y => by rw [abs_of_nonneg (h0 y)]; exact h1 y
  have hind : Integrable (s.indicator fun _ => (1 : ℝ)) ν.variation :=
    (integrable_indicator_iff hs).2 (integrableOn_const (measure_ne_top _ _))
  have hνs : ν.integral (s.indicator fun _ => (1 : ℝ)) (smulPair l) = ν s := by
    rw [VectorMeasure.integral_indicator_const _ hs]
    simp [smulPair]
  set g : Sp N → ℝ := s.indicator (fun _ => (1 : ℝ)) - φ with hg_def
  have hdiff : ν s - ν.integral φ (smulPair l) = ν.integral g (smulPair l) := by
    rw [← hνs, hg_def, VectorMeasure.integral_sub hind hφi]
  have hg0 : ∀ y ∉ s \ K, g y = 0 := by
    intro y hy
    by_cases hys : y ∈ s
    · have hyK : y ∈ K := by
        by_contra h
        exact hy ⟨hys, h⟩
      simp [hg_def, indicator_of_mem hys, hφK y hyK]
    · simp [hg_def, indicator_of_notMem hys, hφs y hys]
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    by_cases hys : y ∈ s
    · simp only [hg_def, Pi.sub_apply, indicator_of_mem hys, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [h0 y, h1 y]
    · simp [hg_def, indicator_of_notMem hys, hφs y hys]
  have hset : ν.integral g (smulPair l) =
      ∫ᵛ y in s \ K, g y ∂[smulPair l; ν] :=
    (VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero (hs.diff hK) hg0).symm
  have hB : ‖smulPair l‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_lsmul_le)
  have hle : ‖ν s - ν.integral φ (smulPair l)‖ₑ ≤ ν.variation (s \ K) := by
    rw [hdiff, hset]
    calc ‖∫ᵛ y in s \ K, g y ∂[smulPair l; ν]‖ₑ
        ≤ ‖smulPair l‖ₑ * ∫⁻ y in s \ K, ‖g y‖ₑ ∂ν.variation :=
          VectorMeasure.enorm_setIntegral_le_lintegral_enorm
      _ ≤ 1 * ∫⁻ y in s \ K, 1 ∂ν.variation := by
          gcongr with y
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hg1 y)
      _ = ν.variation (s \ K) := by
          rw [one_mul, setLIntegral_const, one_mul]
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle








































































































































end Soboxmeasures


end BenBelgacemBennequin
