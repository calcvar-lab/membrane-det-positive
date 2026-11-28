import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.ShortCutMass
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Splitting

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/









































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N l : ℕ}





theorem enorm_integral_sub_le_of_partition {O : Set (Sp N)} {ι : Type*} [Countable ι]
    {Q : ι → Set (Sp N)} (hQm : ∀ i, MeasurableSet (Q i)) (hQd : Pairwise (Disjoint on Q))
    (μ₁ μ₂ : VectorMeasure (Sp N) (Rl l)) (hmass : ∀ i, μ₁ (Q i) = μ₂ (Q i))
    (h₁ : μ₁.variation (O \ ⋃ i, Q i) = 0) (h₂ : μ₂.variation (O \ ⋃ i, Q i) = 0)
    {φ : Sp N → Rl l} (hφc : Continuous φ) (hφO : ∀ x ∉ O, φ x = 0) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) {ε : ℝ≥0∞} (hε : ∀ i, ∃ c : Rl l, ∀ x ∈ Q i, ‖φ x - c‖ₑ ≤ ε) :
    ‖μ₁.integral φ (innerSL ℝ) - μ₂.integral φ (innerSL ℝ)‖ₑ ≤
      ε * (μ₁.variation (⋃ i, Q i) + μ₂.variation (⋃ i, Q i)) := by
  set A := ⋃ i, Q i with hA_def
  have hAm : MeasurableSet A := MeasurableSet.iUnion hQm
  have hB : ‖(innerSL ℝ : Rl l →L[ℝ] Rl l →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (norm_innerSL_le ℝ)
  -- the integrals are carried by `A`
  have hint : ∀ μ : VectorMeasure (Sp N) (Rl l), μ.Integrable φ := fun μ => by
    have := isFiniteMeasure_variation μ
    exact Integrable.of_bound hφc.aestronglyMeasurable C (Eventually.of_forall hC)
  have hcarried : ∀ μ : VectorMeasure (Sp N) (Rl l), μ.variation (O \ A) = 0 →
      μ.integral φ (innerSL ℝ) = ∫ᵛ x in A, φ x ∂[innerSL ℝ; μ] := fun μ hμ => by
    refine (VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero hAm ?_).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx hxA
    by_cases hxO : x ∈ O
    · exact absurd ⟨hxO, hxA⟩ hx
    · exact hφO x hxO
  have hsum : ∀ μ : VectorMeasure (Sp N) (Rl l), HasSum
      (fun i => ∫ᵛ x in Q i, φ x ∂[innerSL ℝ; μ]) (∫ᵛ x in A, φ x ∂[innerSL ℝ; μ]) :=
    fun μ => VectorMeasure.hasSum_setIntegral_iUnion hQm hQd (hint μ).integrableOn
  rw [hcarried μ₁ h₁, hcarried μ₂ h₂]
  refine ((hsum μ₁).sub (hsum μ₂)).enorm_le_of_bounded (g := fun i =>
    ε * (μ₁.variation (Q i) + μ₂.variation (Q i))) ?_ fun i => ?_
  · rw [measure_iUnion hQd hQm, measure_iUnion hQd hQm, ← ENNReal.tsum_add,
      ← ENNReal.tsum_mul_left]
    exact ENNReal.summable.hasSum
  -- on each `Qᵢ`, compare with the constant `c`
  obtain ⟨c, hc⟩ := hε i
  have hsplit : ∀ μ : VectorMeasure (Sp N) (Rl l),
      ∫ᵛ x in Q i, φ x ∂[innerSL ℝ; μ] =
        ∫ᵛ x in Q i, (φ x - c) ∂[innerSL ℝ; μ] + innerSL ℝ c (μ (Q i)) := fun μ => by
    have := isFiniteMeasure_variation μ
    have : IsFiniteMeasure ((μ.restrict (Q i)).variation) := by
      rw [VectorMeasure.variation_restrict (hQm i)]; infer_instance
    have : IsFiniteMeasure (μ.variation.restrict (Q i)) := inferInstance
    have h1 : (μ.restrict (Q i)).Integrable fun x => φ x - c :=
      (hint μ).restrict.sub (integrable_const c)
    have h2 : (μ.restrict (Q i)).Integrable fun _ => c := integrable_const c
    rw [← VectorMeasure.setIntegral_const (B := innerSL ℝ) c,
      ← VectorMeasure.integral_fun_add h1 h2]
    simp only [sub_add_cancel]
  have hbound : ∀ μ : VectorMeasure (Sp N) (Rl l),
      ‖∫ᵛ x in Q i, (φ x - c) ∂[innerSL ℝ; μ]‖ₑ ≤ ε * μ.variation (Q i) := fun μ => by
    refine (VectorMeasure.enorm_setIntegral_le_of_enorm_le_const hc).trans ?_
    calc ε * ‖(innerSL ℝ : Rl l →L[ℝ] Rl l →L[ℝ] ℝ)‖ₑ * μ.variation (Q i)
        ≤ ε * 1 * μ.variation (Q i) := by gcongr
      _ = _ := by rw [mul_one]
  rw [hsplit μ₁, hsplit μ₂, hmass i, add_sub_add_right_eq_sub, mul_add]
  exact (enorm_sub_le).trans (add_le_add (hbound μ₁) (hbound μ₂))






theorem micro_macro_measure_of_variation {O : Set (Sp N)} (hOb : Bornology.IsBounded O)
    (ν : VectorMeasure (Sp N) (Rl l)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] (Q : ∀ n, ι n → Set (Sp N))
    (hQm : ∀ n i, MeasurableSet (Q n i)) (hQO : ∀ n i, Q n i ⊆ O)
    (hQd : ∀ n, Pairwise (Disjoint on Q n))
    (hdiam : ∀ n i, Metric.ediam (Q n i) ≤ ENNReal.ofReal (δ n))
    (νn : ℕ → VectorMeasure (Sp N) (Rl l)) (hmass : ∀ n i, νn n (Q n i) = ν (Q n i))
    (hconc : ∀ n, ∀ s, MeasurableSet s → νn n (s \ ⋃ i, Q n i) = 0)
    (hbound : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ n, (νn n).variation O ≤ M)
    (hcover : ∀ n, ν.variation (O \ ⋃ i, Q n i) = 0) :
    ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νn n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ))) := by
  rintro φ ⟨hφc, hφO⟩
  obtain ⟨M, hMT, hM⟩ := hbound
  have := isFiniteMeasure_variation ν
  -- `φ` has compact support, hence is bounded and uniformly continuous
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hOb.isCompact_closure fun x hx =>
      subset_closure (by_contra fun h => hx (hφO x h))
  obtain ⟨C, hC⟩ := (hcs.isCompact_range hφc).isBounded.exists_norm_le
  have hC' : ∀ x, ‖φ x‖ ≤ C := fun x => hC _ (mem_range_self x)
  have hUC := hcs.uniformContinuous_of_continuous hφc
  -- the variations of `νⁿ` vanish off `⋃ᵢ Qᵢⁿ`
  have hvar : ∀ n, (νn n).variation (O \ ⋃ i, Q n i) = 0 := fun n => by
    have hAm : MeasurableSet (⋃ i, Q n i) := MeasurableSet.iUnion (hQm n)
    refine measure_mono_null (sdiff_subset_sdiff_left (subset_univ O)) ?_
    refine (VectorMeasure.variation_apply_eq_zero (MeasurableSet.univ.diff hAm)).2
      fun t ht htm => ?_
    have : t = t \ ⋃ i, Q n i := by
      ext x; exact ⟨fun hx => ⟨hx, (ht hx).2⟩, fun hx => hx.1⟩
    rw [this]
    exact hconc n t htm
  set K : ℝ≥0∞ := M + ν.variation O with hK_def
  have hKT : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hMT, measure_ne_top _ _⟩
  rw [Metric.tendsto_atTop]
  intro e he
  set ε : ℝ := e / (2 * (K.toReal + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨η, hη, hηφ⟩ := Metric.uniformContinuous_iff.1 hUC ε hε
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hδ) η hη
  refine ⟨n₀, fun n hn => ?_⟩
  have hδn : δ n < η := by
    have := hn₀ n hn
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  -- oscillation of `φ` on each `Qᵢⁿ`
  have hosc : ∀ i, ∃ c : Rl l, ∀ x ∈ Q n i, ‖φ x - c‖ₑ ≤ ENNReal.ofReal ε := by
    intro i
    rcases (Q n i).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => by rw [h] at hx; exact absurd hx (notMem_empty x)⟩
    refine ⟨φ x₀, fun x hx => ?_⟩
    have hd : dist x x₀ < η := by
      have h1 : edist x x₀ ≤ ENNReal.ofReal (δ n) :=
        (Metric.edist_le_ediam_of_mem hx hx₀).trans (hdiam n i)
      rw [edist_dist] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff' ).1 h1
      rcases h2 with h2 | h2
      · exact h2.trans_lt hδn
      · linarith [dist_nonneg (x := x) (y := x₀)]
    rw [← edist_eq_enorm_sub, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hηφ hd).le
  have hest := enorm_integral_sub_le_of_partition (O := O) (hQm n) (hQd n) (νn n) ν (hmass n)
    (hvar n) (hcover n) hφc hφO hC' hosc
  have hle : (νn n).variation (⋃ i, Q n i) + ν.variation (⋃ i, Q n i) ≤ K :=
    add_le_add ((measure_mono (iUnion_subset (hQO n))).trans (hM n))
      (measure_mono (iUnion_subset (hQO n)))
  have hfin : ENNReal.ofReal ε * K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKT
  rw [dist_eq_norm, ← toReal_enorm]
  calc (‖(νn n).integral φ (innerSL ℝ) - ν.integral φ (innerSL ℝ)‖ₑ).toReal
      ≤ (ENNReal.ofReal ε * K).toReal :=
        ENNReal.toReal_mono hfin (hest.trans (by gcongr))
    _ = ε * K.toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
    _ < e := by
        rw [hε_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := K)]


theorem variation_absolutelyContinuous_muOf {Ω : Set (Sp N)} {ν : VectorMeasure (Sp N) (Rl l)}
    {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)} {w : Sp N → Rl l}
    (hdec : LebesgueDecomp Ω ν g νs w) : ν.variation ≪ muOf νs := by
  obtain ⟨-, -, -, hν, -⟩ := hdec
  have hle : ν.variation ≤ volume.withDensity (fun x => ‖g x‖ₑ) + νs.variation := by
    refine VectorMeasure.variation_le_of_forall_enorm_le fun t ht => ?_
    rw [hν t ht, Measure.add_apply, withDensity_apply _ ht]
    exact (enorm_add_le _ _).trans (add_le_add (enorm_integral_le_lintegral_enorm _)
      (VectorMeasure.enorm_measure_le_variation _ _))
  refine (Measure.absolutelyContinuous_of_le hle).trans ?_
  refine Measure.AbsolutelyContinuous.add ?_ ?_
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl





end Soboxmeasures


end BenBelgacemBennequin
