import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.DacorognaRelax.Identification
import BenBelgacemBennequin.AFVendor.DacorognaRelax.RelaxTheoremHsing
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Relaxation
import BenBelgacemBennequin.AFVendor.Soboxmeasures.RelaxationRegular

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/























open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DacorognaRelax

open Homogenization

variable {m N : ℕ}




noncomputable def frobCoordEquiv : Mat m N ≃L[ℝ] EuclideanSpace ℝ (Fin m × Fin N) :=
  (matCoordEquiv m N).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Fin N => ℝ)).symm

theorem frob_eq_norm_equiv (ξ : Mat m N) : matrixFrobeniusNorm ξ = ‖frobCoordEquiv ξ‖ := rfl


theorem norm_le_frob : ∃ K : ℝ, 0 < K ∧ ∀ ξ : Mat m N, ‖ξ‖ ≤ K * matrixFrobeniusNorm ξ := by
  refine ⟨‖(frobCoordEquiv (m := m) (N := N)).symm.toContinuousLinearMap‖ + 1, by positivity,
    fun ξ => ?_⟩
  calc ‖ξ‖ = ‖frobCoordEquiv.symm.toContinuousLinearMap (frobCoordEquiv ξ)‖ := by simp
    _ ≤ ‖frobCoordEquiv.symm.toContinuousLinearMap‖ * ‖frobCoordEquiv ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
        rw [frob_eq_norm_equiv]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)


theorem frob_le_norm : ∃ K : ℝ, 0 < K ∧ ∀ ξ : Mat m N, matrixFrobeniusNorm ξ ≤ K * ‖ξ‖ := by
  refine ⟨‖(frobCoordEquiv (m := m) (N := N)).toContinuousLinearMap‖ + 1, by positivity,
    fun ξ => ?_⟩
  rw [frob_eq_norm_equiv]
  calc ‖frobCoordEquiv ξ‖ = ‖frobCoordEquiv.toContinuousLinearMap ξ‖ := rfl
    _ ≤ ‖frobCoordEquiv.toContinuousLinearMap‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)




noncomputable def fW (W : Mat m N → ℝ≥0∞) (C : ℝ) :
    Sp N → Mat m N → Soboxmeasures.Rl 1 → ℝ≥0∞ :=
  fun _ ξ v => W ξ + ENNReal.ofReal C + ENNReal.ofReal ‖v‖


theorem growthC1_fW {p c C : ℝ} (hp : 0 < p) {W : Mat m N → ℝ≥0∞} (hWm : Measurable W)
    (hW : HypHWith p c C W) (Ω : Set (Sp N)) :
    Soboxmeasures.GrowthC1 p Ω (fun _ => fW W C) := by
  obtain ⟨hc, hC, hWb⟩ := hW
  obtain ⟨K₁, hK₁, h₁⟩ := norm_le_frob (m := m) (N := N)
  obtain ⟨K₂, hK₂, h₂⟩ := frob_le_norm (m := m) (N := N)
  refine ⟨fun _ _ => ?_, min 1 (c / K₁ ^ p), 2 * C + C * K₂ ^ p + 1, by positivity,
    by positivity, fun _ _ x _ ξ v => ⟨?_, ?_⟩⟩
  · exact ((hWm.comp measurable_snd.fst).add measurable_const).add
      (ENNReal.measurable_ofReal.comp (measurable_norm.comp measurable_snd.snd))
  · -- lower bound
    have hF := frob_nonneg ξ
    have hpow : ‖ξ‖ ^ p ≤ K₁ ^ p * matrixFrobeniusNorm ξ ^ p := by
      rw [← Real.mul_rpow hK₁.le hF]
      exact Real.rpow_le_rpow (norm_nonneg _) (h₁ ξ) hp.le
    have hKp : 0 < K₁ ^ p := Real.rpow_pos_of_pos hK₁ p
    have hreal : min 1 (c / K₁ ^ p) * (‖ξ‖ ^ p + ‖v‖) ≤
        (c * matrixFrobeniusNorm ξ ^ p - C) + C + ‖v‖ := by
      have h1 : min 1 (c / K₁ ^ p) * ‖ξ‖ ^ p ≤ c * matrixFrobeniusNorm ξ ^ p := by
        calc min 1 (c / K₁ ^ p) * ‖ξ‖ ^ p ≤ c / K₁ ^ p * (K₁ ^ p * matrixFrobeniusNorm ξ ^ p) :=
              mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)
          _ = c * matrixFrobeniusNorm ξ ^ p := by field_simp
      have h2 : min 1 (c / K₁ ^ p) * ‖v‖ ≤ ‖v‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
      linarith
    calc ENNReal.ofReal (min 1 (c / K₁ ^ p) * (‖ξ‖ ^ p + ‖v‖))
        ≤ ENNReal.ofReal ((c * matrixFrobeniusNorm ξ ^ p - C) + C + ‖v‖) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (c * matrixFrobeniusNorm ξ ^ p - C) + ENNReal.ofReal C +
          ENNReal.ofReal ‖v‖ :=
          ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
      _ ≤ fW W C x ξ v := add_le_add (add_le_add (hWb ξ).1 le_rfl) le_rfl
  · -- upper bound
    have hF := frob_nonneg ξ
    have hpow : matrixFrobeniusNorm ξ ^ p ≤ K₂ ^ p * ‖ξ‖ ^ p := by
      rw [← Real.mul_rpow hK₂.le (norm_nonneg _)]
      exact Real.rpow_le_rpow hF (h₂ ξ) hp.le
    have hn : 0 ≤ ‖ξ‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    have hreal : C * (1 + matrixFrobeniusNorm ξ ^ p) + C + ‖v‖ ≤
        (2 * C + C * K₂ ^ p + 1) * (1 + ‖ξ‖ ^ p + ‖v‖) := by
      have hK : 0 ≤ K₂ ^ p := (Real.rpow_pos_of_pos hK₂ p).le
      have := mul_le_mul_of_nonneg_left hpow hC.le
      nlinarith [norm_nonneg v, mul_nonneg hC.le hn, mul_nonneg hC.le (norm_nonneg v),
        mul_nonneg (mul_nonneg hC.le hK) (norm_nonneg v), mul_nonneg hC.le hK]
    calc fW W C x ξ v ≤ ENNReal.ofReal (C * (1 + matrixFrobeniusNorm ξ ^ p)) + ENNReal.ofReal C +
          ENNReal.ofReal ‖v‖ := add_le_add (add_le_add (hWb ξ).2 le_rfl) le_rfl
      _ = ENNReal.ofReal (C * (1 + matrixFrobeniusNorm ξ ^ p) + C + ‖v‖) := by
          rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
            ENNReal.ofReal_add (by positivity) hC.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal


theorem spatialControl_fW (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞) (C : ℝ) :
    Soboxmeasures.SpatialControl p Ω (fW W C) :=
  ⟨1, 1, one_pos, one_pos, fun x _ y _ ξ v => by
    simp only [fW, sub_self, abs_zero]
    positivity⟩


theorem lebesgueDecomp_zero (Ω : Set (Sp N)) :
    Soboxmeasures.LebesgueDecomp Ω (0 : VectorMeasure (Sp N) (Soboxmeasures.Rl 1)) 0 0 0 := by
  refine ⟨integrable_zero _ _ _, fun s _ => by simp, ?_, fun s _ => by simp, ?_,
    fun s _ => by simp [VectorMeasure.variation_zero], ?_⟩
  · rw [VectorMeasure.variation_zero]; exact Measure.MutuallySingular.zero_left
  · rw [VectorMeasure.variation_zero]; exact integrable_zero_measure
  · rw [VectorMeasure.variation_zero, ae_zero]; exact Filter.eventually_bot



theorem hsg_zero (p : ℝ) (fε : ℝ → Sp N → Mat m N → Soboxmeasures.Rl 1 → ℝ≥0∞)
    (O : Set (Sp N)) (w : Sp N → Soboxmeasures.Rl 1) :
    ∀ᵐ x ∂((0 : VectorMeasure (Sp N) (Soboxmeasures.Rl 1)).variation.restrict O),
      limsup (fun ρ => limsup (fun ε => Soboxmeasures.ratioSing (ENNReal.ofReal p) (fε ε)
        (0 : VectorMeasure (Sp N) (Soboxmeasures.Rl 1)).variation x (w x) ρ) (𝓝[>] 0)) (𝓝[>] 0) ≤
      liminf (fun ρ => liminf (fun ε => Soboxmeasures.ratioSing (ENNReal.ofReal p) (fε ε)
        (0 : VectorMeasure (Sp N) (Soboxmeasures.Rl 1)).variation x (w x) ρ) (𝓝[>] 0))
        (𝓝[>] 0) := by
  rw [VectorMeasure.variation_zero, Measure.restrict_zero, ae_zero]
  exact Filter.eventually_bot



theorem qcEnvelope_fW (p : ℝ) (W : Mat m N → ℝ≥0∞) (C : ℝ) (x : Sp N) (ξ : Mat m N) :
    Soboxmeasures.qcEnvelope p (fW W C) x ξ 0 = Zp p W ξ + ENNReal.ofReal C := by
  have hY1 : volume (Ycell N) = 1 := by rw [volume_cube]; simp
  have hint : ∀ φg : (Sp N → Tgt m) × (Sp N → Mat m N),
      ∫⁻ y in Ycell N, (W (ξ + φg.2 y) + ENNReal.ofReal C) =
        (∫⁻ y in Ycell N, W (ξ + φg.2 y)) + ENNReal.ofReal C := fun φg => by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, hY1, mul_one]
  simp only [Soboxmeasures.qcEnvelope, Soboxmeasures.cellEnergy, fW, zero_add, Zp, Ytp,
    ENNReal.iInf_add]
  apply le_antisymm
  · refine iInf₂_mono fun φg hφg => ?_
    refine iInf_le_of_le 0 (iInf_le_of_le (integrableOn_zero) (iInf_le_of_le (by simp) ?_))
    simp only [Pi.zero_apply, norm_zero, ENNReal.ofReal_zero, add_zero]
    exact (hint φg).le
  · refine iInf₂_mono fun φg hφg => le_iInf fun ψ => le_iInf₂ fun _ _ => ?_
    rw [← hint φg]
    exact lintegral_mono fun y => le_self_add




noncomputable def relaxW1p (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞)
    (u : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω) : ℝ≥0∞ :=
  ⨅ (us : ℕ → Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω)
    (_ : Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0)),
    liminf (fun n => ∫⁻ x in Ω, W ((us n).grad x)) atTop


theorem relaxedI_fW (p : ℝ) {Ω : Set (Sp N)} (W : Mat m N → ℝ≥0∞) (C : ℝ)
    (u : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω) :
    Soboxmeasures.relaxedI (fW W C) u 0 Ω =
      relaxW1p p Ω W u + ENNReal.ofReal C * volume Ω := by
  set c := ENNReal.ofReal C * volume Ω with hc_def
  have hconst : ∀ v : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω,
      ∫⁻ x in Ω, (W (v.grad x) + ENNReal.ofReal C) = (∫⁻ x in Ω, W (v.grad x)) + c := fun v => by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hlim : ∀ a : ℕ → ℝ≥0∞, liminf (fun n => a n + c) atTop = liminf a atTop + c :=
    fun a => liminf_add_const atTop a c (by isBoundedDefault) (by isBoundedDefault)
  rw [relaxW1p, ENNReal.iInf_add]
  apply le_antisymm
  · -- competitors with `νₙ = 0`
    refine le_iInf fun us => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hus => ?_
    have hadm : Soboxmeasures.AdmissibleSequence (l := 1) Ω u 0 us (fun _ => 0) :=
      ⟨fun _ s _ => by simp, hus, fun φ _ => by simp⟩
    have hle : Soboxmeasures.relaxedI (fW W C) u 0 Ω ≤
        liminf (fun n => Soboxmeasures.Ieps (fW W C) (us n) 0 Ω) atTop :=
      iInf_le_of_le us (iInf_le_of_le (fun _ => 0) (iInf_le_of_le hadm le_rfl))
    refine hle.trans ?_
    rw [← hlim]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    have hI : Soboxmeasures.Ieps (fW W C) (us n) 0 Ω ≤
        ∫⁻ x in Ω, fW W C x ((us n).grad x) ((0 : Sp N → Soboxmeasures.Rl 1) x) :=
      iInf_le_of_le (0 : Sp N → Soboxmeasures.Rl 1)
        (iInf_le_of_le ⟨integrable_zero _ _ _, fun s _ => by simp⟩ le_rfl)
    refine hI.trans (le_of_eq ?_)
    simp only [fW, Pi.zero_apply, norm_zero, ENNReal.ofReal_zero, add_zero]
    exact hconst (us n)
  · refine le_iInf fun us => le_iInf fun νn => le_iInf fun hadm => ?_
    refine iInf_le_of_le us ?_
    rw [ENNReal.iInf_add]
    refine iInf_le_of_le hadm.2.1 ?_
    rw [← hlim]
    refine liminf_le_liminf (Eventually.of_forall fun n => le_iInf₂ fun g _ => ?_)
    rw [← hconst]
    exact lintegral_mono fun x => le_self_add




theorem relaxW1p_eq [NeZero N] [NeZero m] {p c C : ℝ} (hp : 1 < p) {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {W : Mat m N → ℝ≥0∞} (hWm : Measurable W)
    (hW : HypHWith p c C W) (u : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω) :
    relaxW1p p Ω W u = ∫⁻ x in Ω, Zp p W (u.grad x) := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [ENNReal.one_le_ofReal]; linarith⟩
  rcases Ω.eq_empty_or_nonempty with hΩ | hΩne
  · -- `Ω = ∅`: both sides vanish
    subst hΩ
    simp only [Measure.restrict_empty, lintegral_zero_measure]
    refine le_antisymm (iInf_le_of_le (fun _ => u) (iInf_le_of_le ?_ ?_)) bot_le
    · simp
    · simp
  have hgrowth := growthC1_fW hp0 hWm hW Ω
  have hR2 := spatialControl_fW p Ω W C
  have hdec := lebesgueDecomp_zero (N := N) Ω
  obtain ⟨hI, -⟩ := relax_theorem_hsing (fε := fun _ => fW W C) hp hΩo hΩb hgrowth
    (Soboxmeasures.hreg_constant p Ω _) hΩo hΩne subset_rfl u hdec (hsg_zero p _ Ω 0)
  have hrel := Soboxmeasures.Iminus_eq_relaxedI hΩo hΩb hgrowth hΩo subset_rfl u hdec
  rw [hrel, relaxedI_fW, Soboxmeasures.I0, VectorMeasure.variation_zero, Measure.restrict_zero,
    lintegral_zero_measure, add_zero] at hI
  have hf0 : ∫⁻ x in Ω, Soboxmeasures.f0 p (fun _ => fW W C) x (u.grad x) ((0 : Sp N →
      Soboxmeasures.Rl 1) x) = (∫⁻ x in Ω, Zp p W (u.grad x)) + ENNReal.ofReal C * volume Ω := by
    rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
    refine setLIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
    rw [Pi.zero_apply, Soboxmeasures.f0_eq_qcEnvelope hΩo hgrowth hR2 hx, qcEnvelope_fW]
  rw [hf0] at hI
  have hfin : ENNReal.ofReal C * volume Ω ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩb.measure_lt_top.ne
  exact (ENNReal.add_left_inj hfin).1 hI



theorem relaxW1p_eq_QW [NeZero N] [NeZero m] {p c C : ℝ} (hp : 1 < p) {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {W : Mat m N → ℝ≥0∞} (hWm : Measurable W)
    (hW : HypHWith p c C W) (u : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω) :
    relaxW1p p Ω W u = ∫⁻ x in Ω, QW W (u.grad x) := by
  rw [relaxW1p_eq hp hΩo hΩb hWm hW u]
  congr 1
  funext x
  exact ((th_identification hp hW).2.1 _).1.symm

end DacorognaRelax


end BenBelgacemBennequin
