import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MicroMacro
import BenBelgacemBennequin.AFVendor.Soboxmeasures.VitaliPre

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/



















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}




noncomputable def cellKey (s : ℝ) (y : Sp N) : Fin N → ℤ := fun i => ⌊y i / s⌋


def cell (Ω : Set (Sp N)) (s : ℝ) (k : Fin N → ℤ) : Set (Sp N) := {y | y ∈ Ω ∧ cellKey s y = k}

theorem measurable_cellKey (s : ℝ) : Measurable (cellKey (N := N) s) :=
  measurable_pi_lambda _ fun i => by
    simp only [cellKey]
    exact ((measurable_pi_apply (X := fun _ : Fin N => ℝ) i).div_const s).floor

theorem measurableSet_cell {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) (s : ℝ) (k : Fin N → ℤ) :
    MeasurableSet (cell Ω s k) :=
  hΩ.inter (measurable_cellKey s (measurableSet_singleton k))

theorem pairwise_disjoint_cell (Ω : Set (Sp N)) (s : ℝ) :
    Pairwise (Disjoint on cell Ω s) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ hy hy' => hne (hy.2.symm.trans hy'.2)

theorem iUnion_cell (Ω : Set (Sp N)) (s : ℝ) : (⋃ k, cell Ω s k) = Ω := by
  ext y
  simp only [mem_iUnion, cell, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨cellKey s y, h, rfl⟩⟩

theorem cell_subset (Ω : Set (Sp N)) (s : ℝ) (k : Fin N → ℤ) : cell Ω s k ⊆ Ω := fun _ h => h.1

theorem ediam_cell_le (Ω : Set (Sp N)) {s : ℝ} (hs : 0 < s) (k : Fin N → ℤ) :
    Metric.ediam (cell Ω s k) ≤ ENNReal.ofReal s := by
  refine Metric.ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff hs.le).2 fun i => ?_)
  have hk : ⌊y i / s⌋ = ⌊z i / s⌋ := by
    have := congrFun (hy.2.trans hz.2.symm) i
    exact this
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hk
  rw [Real.dist_eq]
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
  exact h1.le


theorem volume_cell_pos {Ω : Set (Sp N)} (hΩ : IsOpen Ω) {s : ℝ} (hs : 0 < s) {y : Sp N}
    (hy : y ∈ Ω) : 0 < volume (cell Ω s (cellKey s y)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ y hy
  set t : Fin N → ℝ := fun i => min (r / 2) (((⌊y i / s⌋ : ℝ) + 1) * s - y i) with ht_def
  have hfl : ∀ i, y i < ((⌊y i / s⌋ : ℝ) + 1) * s := fun i => by
    have := Int.lt_floor_add_one (y i / s)
    rwa [div_lt_iff₀ hs] at this
  have ht : ∀ i, 0 < t i := fun i => lt_min (by linarith) (by linarith [hfl i])
  have hB : (Set.pi univ fun i => Ico (y i) (y i + t i)) ⊆ cell Ω s (cellKey s y) := by
    intro z hz
    have hzi : ∀ i, y i ≤ z i ∧ z i < y i + t i := fun i => hz i (mem_univ i)
    refine ⟨hball ?_, ?_⟩
    · rw [mem_ball, dist_pi_lt_iff hr]
      intro i
      rw [Real.dist_eq, abs_lt]
      have := (hzi i).2
      have : t i ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [(hzi i).1, (hzi i).2]
    · funext i
      simp only [cellKey]
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hs]
        have := Int.floor_le (y i / s)
        rw [le_div_iff₀ hs] at this
        linarith [(hzi i).1]
      · rw [div_lt_iff₀ hs]
        have : t i ≤ ((⌊y i / s⌋ : ℝ) + 1) * s - y i := min_le_right _ _
        linarith [(hzi i).2]
  refine lt_of_lt_of_le ?_ (measure_mono hB)
  rw [Real.volume_pi_Ico, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [add_sub_cancel_left]
  exact (ENNReal.ofReal_pos.2 (ht i)).ne'




noncomputable def cellValue (ν : VectorMeasure (Sp N) (Rl l)) (Ω : Set (Sp N)) (s : ℝ)
    (k : Fin N → ℤ) : Rl l :=
  ((volume (cell Ω s k)).toReal)⁻¹ • ν (cell Ω s k)


noncomputable def cellDensity (ν : VectorMeasure (Sp N) (Rl l)) (Ω : Set (Sp N)) (s : ℝ) :
    Sp N → Rl l :=
  Ω.indicator fun y => cellValue ν Ω s (cellKey s y)

theorem measurable_cellDensity (ν : VectorMeasure (Sp N) (Rl l)) {Ω : Set (Sp N)}
    (hΩ : MeasurableSet Ω) (s : ℝ) : Measurable (cellDensity ν Ω s) :=
  ((measurable_of_countable (cellValue ν Ω s)).comp (measurable_cellKey s)).indicator hΩ

theorem cellDensity_eq_on_cell (ν : VectorMeasure (Sp N) (Rl l)) (Ω : Set (Sp N)) (s : ℝ)
    (k : Fin N → ℤ) : ∀ y ∈ cell Ω s k, cellDensity ν Ω s y = cellValue ν Ω s k := by
  intro y hy
  rw [cellDensity, indicator_of_mem hy.1, hy.2]

theorem lintegral_enorm_cellDensity_le (ν : VectorMeasure (Sp N) (Rl l)) {Ω : Set (Sp N)}
    (hΩ : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) (s : ℝ) :
    ∫⁻ y, ‖cellDensity ν Ω s y‖ₑ ≤ ν.variation Ω := by
  have hm : ∀ k, MeasurableSet (cell Ω s k) := measurableSet_cell hΩ s
  have hfin : ∀ k, volume (cell Ω s k) ≠ ⊤ := fun k =>
    measure_ne_top_of_subset (cell_subset Ω s k) hΩfin
  calc ∫⁻ y, ‖cellDensity ν Ω s y‖ₑ = ∫⁻ y in ⋃ k, cell Ω s k, ‖cellDensity ν Ω s y‖ₑ := by
        rw [iUnion_cell, ← lintegral_indicator hΩ]
        congr 1; ext y
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy, cellDensity, indicator_of_notMem hy, enorm_zero]
    _ = ∑' k, ∫⁻ y in cell Ω s k, ‖cellDensity ν Ω s y‖ₑ :=
        lintegral_iUnion hm (pairwise_disjoint_cell Ω s) _
    _ = ∑' k, ‖cellValue ν Ω s k‖ₑ * volume (cell Ω s k) := by
        congr 1; ext k
        rw [setLIntegral_congr_fun (hm k) fun y hy => by rw [cellDensity_eq_on_cell ν Ω s k y hy],
          setLIntegral_const]
    _ ≤ ∑' k, ν.variation (cell Ω s k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        by_cases h0 : volume (cell Ω s k) = 0
        · rw [h0, mul_zero]; exact zero_le
        have ht : 0 < (volume (cell Ω s k)).toReal := ENNReal.toReal_pos h0 (hfin k)
        have hv : volume (cell Ω s k) = ENNReal.ofReal (volume (cell Ω s k)).toReal :=
          (ENNReal.ofReal_toReal (hfin k)).symm
        rw [cellValue, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 ht.le)]
        nth_rewrite 2 [hv]
        rw [mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
          inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]
        exact VectorMeasure.enorm_measure_le_variation _ _
    _ = ν.variation Ω := by
        rw [← measure_iUnion (pairwise_disjoint_cell Ω s) hm, iUnion_cell]

theorem integrable_cellDensity (ν : VectorMeasure (Sp N) (Rl l)) {Ω : Set (Sp N)}
    (hΩ : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) (s : ℝ) : Integrable (cellDensity ν Ω s) := by
  have := isFiniteMeasure_variation ν
  refine ⟨(measurable_cellDensity ν hΩ s).aestronglyMeasurable, ?_⟩
  exact ((lintegral_enorm_cellDensity_le ν hΩ hΩfin s).trans_lt (measure_lt_top _ _))


noncomputable def cellMeasure (ν : VectorMeasure (Sp N) (Rl l)) (Ω : Set (Sp N)) (s : ℝ) :
    VectorMeasure (Sp N) (Rl l) :=
  volume.withDensityᵥ (cellDensity ν Ω s)

theorem cellMeasure_apply (ν : VectorMeasure (Sp N) (Rl l)) {Ω : Set (Sp N)}
    (hΩ : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) (s : ℝ) {t : Set (Sp N)}
    (ht : MeasurableSet t) : cellMeasure ν Ω s t = ∫ y in t, cellDensity ν Ω s y :=
  withDensityᵥ_apply (integrable_cellDensity ν hΩ hΩfin s) ht

theorem cellMeasure_cell (ν : VectorMeasure (Sp N) (Rl l)) {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    (hΩfin : volume Ω ≠ ⊤) {s : ℝ} (hs : 0 < s) (k : Fin N → ℤ) :
    cellMeasure ν Ω s (cell Ω s k) = ν (cell Ω s k) := by
  have hΩ := hΩo.measurableSet
  rw [cellMeasure_apply ν hΩ hΩfin s (measurableSet_cell hΩ s k),
    setIntegral_congr_fun (measurableSet_cell hΩ s k) (cellDensity_eq_on_cell ν Ω s k),
    setIntegral_const]
  rcases (cell Ω s k).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, measureReal_empty, zero_smul, VectorMeasure.empty]
  have hk : cellKey s y = k := hy.2
  have hpos : 0 < volume (cell Ω s k) := hk ▸ volume_cell_pos hΩo hs hy.1
  have hfin : volume (cell Ω s k) ≠ ⊤ := measure_ne_top_of_subset (cell_subset Ω s k) hΩfin
  rw [cellValue, measureReal_def, smul_smul,
    mul_inv_cancel₀ (ENNReal.toReal_pos hpos.ne' hfin).ne', one_smul]

theorem cellMeasure_diff (ν : VectorMeasure (Sp N) (Rl l)) {Ω : Set (Sp N)}
    (hΩ : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) (s : ℝ) {t : Set (Sp N)}
    (ht : MeasurableSet t) : cellMeasure ν Ω s (t \ Ω) = 0 := by
  rw [cellMeasure_apply ν hΩ hΩfin s (ht.diff hΩ)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  rw [cellDensity, indicator_of_notMem hy.2]

theorem variation_cellMeasure_le (ν : VectorMeasure (Sp N) (Rl l)) {Ω : Set (Sp N)}
    (hΩ : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) (s : ℝ) :
    (cellMeasure ν Ω s).variation univ ≤ ν.variation Ω := by
  have hle : (cellMeasure ν Ω s).variation ≤
      volume.withDensity fun y => ‖cellDensity ν Ω s y‖ₑ := by
    refine VectorMeasure.variation_le_of_forall_enorm_le fun t ht => ?_
    rw [cellMeasure_apply ν hΩ hΩfin s ht, withDensity_apply _ ht]
    exact enorm_integral_le_lintegral_enorm _
  refine (hle univ).trans ?_
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_enorm_cellDensity_le ν hΩ hΩfin s




noncomputable def sideOf (ε : ℝ) : ℝ := if 0 < ε then ε else 1

theorem sideOf_pos (ε : ℝ) : 0 < sideOf ε := by
  unfold sideOf; split_ifs with h
  · exact h
  · exact one_pos


theorem weakStarTendsto_cellMeasure (ν : VectorMeasure (Sp N) (Rl l)) {Ω O : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hOΩ : O ⊆ Ω) :
    WeakStarTendsto O (fun ε => cellMeasure ν Ω (sideOf ε)) ν := by
  have hΩ := hΩo.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  intro φ hφ
  have hφΩ : IsTestFn Ω φ := ⟨hφ.1, fun x hx => hφ.2 x fun h => hx (hOΩ h)⟩
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  set δ : ℕ → ℝ := fun n => sideOf (x n) with hδ_def
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hpos : ∀ᶠ n in atTop, 0 < x n := hx.eventually self_mem_nhdsWithin
    refine (tendsto_nhdsWithin_iff.1 hx).1.congr' ?_
    filter_upwards [hpos] with n hn
    simp [hδ_def, sideOf, hn]
  exact micro_macro_measure_of_variation hΩb ν hδ (ι := fun _ => Fin N → ℤ)
    (fun n k => cell Ω (δ n) k) (fun n k => measurableSet_cell hΩ _ k)
    (fun n k => cell_subset Ω _ k) (fun n => pairwise_disjoint_cell Ω _)
    (fun n k => ediam_cell_le Ω (sideOf_pos _) k) (fun n => cellMeasure ν Ω (δ n))
    (fun n k => cellMeasure_cell ν hΩo hΩfin (sideOf_pos _) k)
    (fun n t ht => by rw [iUnion_cell]; exact cellMeasure_diff ν hΩ hΩfin _ ht)
    ⟨ν.variation Ω, by have := isFiniteMeasure_variation ν; exact measure_ne_top _ _,
      fun n => (measure_mono (subset_univ Ω)).trans (variation_cellMeasure_le ν hΩ hΩfin _)⟩
    (fun n => by rw [iUnion_cell, sdiff_self, measure_empty]) φ hφΩ






theorem finiteness [NeZero N] {p : ℝ} (hp : 0 < p) {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞}
    (hgrowth : GrowthC1 p Ω fε) (u : W1p N m (ENNReal.ofReal p) Ω)
    (ν : VectorMeasure (Sp N) (Rl l)) {O : Set (Sp N)} (hO : IsOpen O) (hOΩ : O ⊆ Ω) :
    Iminus fε u ν O ≤ Iplus fε u ν O ∧ Iplus fε u ν O < ⊤ := by
  refine ⟨Iminus_le_Iplus fε u ν O, ?_⟩
  have hΩ := hΩo.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  obtain ⟨-, c, C, -, hC, hgr⟩ := hgrowth
  set Λ : ℝ → VectorMeasure (Sp N) (Rl l) := fun ε => cellMeasure ν Ω (sideOf ε) with hΛ_def
  set A : ℝ≥0∞ := ∫⁻ x in Ω, (1 + ENNReal.ofReal (‖u.grad x‖ ^ p)) with hA_def
  set K : ℝ≥0∞ := ENNReal.ofReal C * (A + ν.variation Ω) with hK_def
  have hKfin : K < ⊤ := by
    have := isFiniteMeasure_alphaUNu (C := C) hp hΩfin u.memLp_grad ν
    have h := measure_lt_top (alphaUNu p C Ω u.grad ν) univ
    rwa [alphaUNu, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.restrict_apply_univ] at h
  have hadm : AdmissibleFamily O u ν (fun _ => u) Λ := by
    refine ⟨fun ε _ t ht => cellMeasure_diff ν hΩ hΩfin _ ht, ?_,
      weakStarTendsto_cellMeasure ν hΩo hΩb hOΩ⟩
    unfold LpTendsto
    simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds
  have hFm : AEMeasurable (fun x => 1 + ENNReal.ofReal (‖u.grad x‖ ^ p)) (volume.restrict O) :=
    aemeasurable_const.add
      (((u.memLp_grad.1.mono_measure (Measure.restrict_mono hOΩ le_rfl)).norm.aemeasurable.pow_const
        p).ennreal_ofReal)
  have hbound : ∀ ε > 0, Ieps (fε ε) u (Λ ε) O ≤ K := by
    intro ε hε
    set g := cellDensity ν Ω (sideOf ε) with hg_def
    have hgd : HasDensity (Λ ε) g :=
      ⟨integrable_cellDensity ν hΩ hΩfin _, fun t ht => cellMeasure_apply ν hΩ hΩfin _ ht⟩
    refine (iInf₂_le g hgd).trans ?_
    calc ∫⁻ x in O, fε ε x (u.grad x) (g x)
        ≤ ∫⁻ x in O, ENNReal.ofReal C *
            ((1 + ENNReal.ofReal (‖u.grad x‖ ^ p)) + ‖g x‖ₑ) := by
          refine setLIntegral_mono' hO.measurableSet fun x hx =>
            (hgr ε hε x (hOΩ hx) _ _).2.trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (norm_nonneg _),
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ofReal_norm]
      _ = ENNReal.ofReal C * ((∫⁻ x in O, (1 + ENNReal.ofReal (‖u.grad x‖ ^ p))) +
            ∫⁻ x in O, ‖g x‖ₑ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hFm]
      _ ≤ K := by
          rw [hK_def]
          gcongr
          · exact lintegral_mono_set hOΩ
          · exact (setLIntegral_le_lintegral _ _).trans
              (lintegral_enorm_cellDensity_le ν hΩ hΩfin _)
  calc Iplus fε u ν O ≤ limsup (fun ε => Ieps (fε ε) u (Λ ε) O) (𝓝[>] 0) :=
        iInf_le_of_le (fun _ => u) (iInf_le_of_le Λ (iInf_le _ hadm))
    _ ≤ K := limsup_le_of_le (by isBoundedDefault) (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hbound ε hε)
    _ < ⊤ := hKfin

end Soboxmeasures


end BenBelgacemBennequin
