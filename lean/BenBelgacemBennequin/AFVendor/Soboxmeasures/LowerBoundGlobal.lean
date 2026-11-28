import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.UpperBoundGlobal
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Finiteness
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Soboxmeasures

variable {N m l : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
theorem normalize_toMeasure_of_mass_eq_zero {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (μ : FiniteMeasure Ω) (h : μ.mass = 0) :
    (μ.normalize : Measure Ω) = Measure.dirac (inferInstance : Nonempty Ω).some := by
  simp only [FiniteMeasure.normalize, dif_pos h]
  rfl





theorem exists_subseq_tendsto_lintegral {μs : ℕ → Measure (Sp N)} [∀ n, IsFiniteMeasure (μs n)]
    {K : Set (Sp N)} (hK : IsCompact K) (hKc : ∀ n, μs n Kᶜ = 0) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hmass : ∀ n, μs n univ ≤ M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : Measure (Sp N), IsFiniteMeasure μ ∧
      ∀ f : Sp N →ᵇ ℝ≥0, Tendsto (fun k => ∫⁻ x, f x ∂(μs (ψ k))) atTop
        (𝓝 (∫⁻ x, f x ∂μ)) := by
  classical
  let μf : ℕ → FiniteMeasure (Sp N) := fun n => ⟨μs n, inferInstance⟩
  have hμf : ∀ n, ((μf n : FiniteMeasure (Sp N)) : Measure (Sp N)) = μs n := fun n => rfl
  -- the masses
  have hbd : Bornology.IsBounded (Icc (0 : ℝ) M.toReal) := Metric.isBounded_Icc _ _
  have hin : ∀ n, ((μf n).mass : ℝ) ∈ Icc (0 : ℝ) M.toReal := fun n => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    have h : ((μf n).mass : ℝ≥0∞) ≤ M := by
      rw [FiniteMeasure.ennreal_mass]; exact hmass n
    have := ENNReal.toReal_mono hM h
    rwa [ENNReal.coe_toReal] at this
  obtain ⟨mInf, -, ψ1, hψ1, hm⟩ := tendsto_subseq_of_bounded hbd hin
  -- the normalized measures are tight
  set x0 : Sp N := (inferInstance : Nonempty (Sp N)).some with hx0_def
  set K' : Set (Sp N) := K ∪ {x0} with hK'_def
  have hK' : IsCompact K' := hK.union isCompact_singleton
  set P : ℕ → ProbabilityMeasure (Sp N) := fun k => (μf (ψ1 k)).normalize with hP_def
  have hPK : ∀ k, (P k : Measure (Sp N)) K'ᶜ = 0 := by
    intro k
    by_cases h0 : μf (ψ1 k) = 0
    · have hmass0 : (μf (ψ1 k)).mass = 0 := by rw [h0]; simp
      have hd : (P k : Measure (Sp N)) = Measure.dirac x0 := by
        simp only [hP_def]; exact normalize_toMeasure_of_mass_eq_zero _ hmass0
      rw [hd, Measure.dirac_apply' _ hK'.isClosed.isOpen_compl.measurableSet]
      simp [hK'_def, x0]
    · have h := FiniteMeasure.normalize_eq_of_nonzero (μf (ψ1 k)) h0 K'ᶜ
      have h' : (μf (ψ1 k)) K'ᶜ = 0 := by
        have : μs (ψ1 k) K'ᶜ = 0 := measure_mono_null
          (compl_subset_compl.2 subset_union_left) (hKc _)
        simp [μf, this]
      rw [h', mul_zero] at h
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h]; simp
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (Sp N)) : Measure (Sp N)) | μ ∈ range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨K', hK', ?_⟩
    rintro μ ⟨ν, ⟨k, rfl⟩, rfl⟩
    rw [hPK k]; exact bot_le
  have hcomp := (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact
  obtain ⟨PInf, -, ψ2, hψ2, hP⟩ := hcomp fun k => subset_closure (mem_range_self k)
  refine ⟨ψ1 ∘ ψ2, hψ1.comp hψ2, mInf.toNNReal • (PInf : Measure (Sp N)), inferInstance,
    fun f => ?_⟩
  have hsplit : ∀ k, ∫⁻ x, f x ∂(μs ((ψ1 ∘ ψ2) k)) =
      ((μf (ψ1 (ψ2 k))).mass : ℝ≥0∞) * ∫⁻ x, f x ∂(P (ψ2 k) : Measure (Sp N)) := by
    intro k
    have h := congrArg (fun ν : FiniteMeasure (Sp N) => (ν : Measure (Sp N)))
      (FiniteMeasure.self_eq_mass_smul_normalize (μf (ψ1 (ψ2 k))))
    simp only [FiniteMeasure.toMeasure_smul] at h
    rw [Function.comp_apply, ← hμf, h, lintegral_smul_measure]
    rfl
  have hm' : Tendsto (fun k => ((μf (ψ1 (ψ2 k))).mass : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal mInf)) := by
    have h := (ENNReal.tendsto_ofReal hm).comp hψ2.tendsto_atTop
    refine h.congr fun k => ?_
    simp [Function.comp_apply]
  have hint : Tendsto (fun k => ∫⁻ x, f x ∂(P (ψ2 k) : Measure (Sp N))) atTop
      (𝓝 (∫⁻ x, f x ∂(PInf : Measure (Sp N)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hP) f
  have hfin : ∫⁻ x, f x ∂(PInf : Measure (Sp N)) ≠ ⊤ :=
    (f.lintegral_lt_top_of_nnreal _).ne
  rw [lintegral_smul_measure]
  simp_rw [hsplit]
  exact ENNReal.Tendsto.mul hm' (Or.inr hfin) hint (Or.inr ENNReal.ofReal_ne_top)


theorem exists_bcf_ofReal {φ : Sp N → ℝ} (hφc : Continuous φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K) :
    ∃ f : Sp N →ᵇ ℝ≥0, ∀ x, (f x : ℝ≥0∞) = ENNReal.ofReal (φ x) := by
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨fun x => Real.toNNReal (φ x),
    continuous_real_toNNReal.comp hφc⟩ (2 * K) fun x y => ?_, fun x => rfl⟩
  change dist (Real.toNNReal (φ x)) (Real.toNNReal (φ y)) ≤ 2 * K
  rw [NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal']
  calc |max (φ x) 0 - max (φ y) 0| ≤ |φ x - φ y| := abs_max_sub_max_le_abs _ _ _
    _ ≤ |φ x| + |φ y| := abs_sub _ _
    _ ≤ 2 * K := by linarith [hK x, hK y]



theorem measure_open_le_of_tendsto {O : Set (Sp N)} (hOo : IsOpen O) (hOc : Oᶜ.Nonempty)
    {Θs : ℕ → Measure (Sp N)} {Θ : Measure (Sp N)}
    (hconv : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (φ y) ∂Θs n) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)))
    {L : ℝ≥0∞} (hbd : ∀ n, Θs n univ ≤ L) : Θ O ≤ L := by
  set φ : ℕ → Sp N → ℝ := fun k y => min 1 ((k : ℝ) * Metric.infDist y Oᶜ) with hφ_def
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
  have hφO : ∀ k, ∀ y ∉ O, φ k y = 0 := fun k y hy => by
    simp [hφ_def, Metric.infDist_zero_of_mem (show y ∈ Oᶜ from hy)]
  have hφ1 : ∀ k y, φ k y ≤ 1 := fun k y => min_le_left _ _
  have hk : ∀ k, ∫⁻ y, ENNReal.ofReal (φ k y) ∂Θ ≤ L := by
    intro k
    refine le_of_tendsto' (hconv _ (hφc k) (hφO k)) fun n => ?_
    calc ∫⁻ y, ENNReal.ofReal (φ k y) ∂Θs n ≤ ∫⁻ _, 1 ∂Θs n := lintegral_mono fun y => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hφ1 k y)
      _ = Θs n univ := by rw [lintegral_const, one_mul]
      _ ≤ L := hbd n
  have hmono : Monotone fun k y => ENNReal.ofReal (φ k y) := by
    intro k k' hkk' y
    refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkk') Metric.infDist_nonneg
  have hlim : ∀ y, Tendsto (fun k => ENNReal.ofReal (φ k y)) atTop
      (𝓝 (O.indicator 1 y)) := by
    intro y
    by_cases hy : y ∈ O
    · rw [indicator_of_mem hy, Pi.one_apply]
      have hd : 0 < Metric.infDist y Oᶜ :=
        (hOo.isClosed_compl.notMem_iff_infDist_pos hOc).1 (fun h => h hy)
      obtain ⟨k0, hk0⟩ := exists_nat_ge (1 / Metric.infDist y Oᶜ)
      refine tendsto_atTop_of_eventually_const (i₀ := k0) fun k hk => ?_
      have : 1 ≤ (k : ℝ) * Metric.infDist y Oᶜ := by
        have hk' : (k0 : ℝ) ≤ k := by exact_mod_cast hk
        rw [div_le_iff₀ hd] at hk0
        nlinarith
      simp [hφ_def, min_eq_left this]
    · rw [indicator_of_notMem hy]
      simp [hφO _ y hy]
  have hT := lintegral_tendsto_of_tendsto_of_monotone (μ := Θ)
    (fun k => (ENNReal.measurable_ofReal.comp (hφc k).measurable).aemeasurable)
    (Eventually.of_forall fun y => fun k k' hkk' => hmono hkk' y) (Eventually.of_forall hlim)
  rw [lintegral_indicator_one hOo.measurableSet] at hT
  exact le_of_tendsto' hT hk












theorem lower_bound_global [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω fε) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) {η : ℝ} (hη : 0 < η) :
    ∃ (εs : ℕ → ℝ) (us : ℕ → W1p N m (ENNReal.ofReal p) Ω)
      (νn : ℕ → VectorMeasure (Sp N) (Rl l)) (gn : ℕ → Sp N → Rl l) (Θ νbar : Measure (Sp N)),
      (∀ n, 0 < εs n) ∧ Tendsto εs atTop (𝓝 0) ∧ (∀ n, SupportedIn (νn n) Ω) ∧
      Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ φ : Sp N → Rl l, IsTestFn O φ →
        Tendsto (fun n => (νn n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ)))) ∧
      (∀ n, HasDensity (νn n) (gn n)) ∧
      (∀ n, Ieps (fε (εs n)) (us n) (νn n) O ≤ Iminus fε u ν O + ENNReal.ofReal η) ∧
      Iminus fε u ν O + ENNReal.ofReal η < ⊤ ∧
      IsFiniteMeasure Θ ∧ IsFiniteMeasure νbar ∧
      (∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
        Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) * fε (εs n) y ((us n).grad y) (gn n y))
          atTop (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ))) ∧
      (∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
        Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) ∂(νn n).variation) atTop
          (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂νbar))) ∧
      (∫⁻ x in O, Θ.rnDeriv volume x) + ∫⁻ x in O, Θ.rnDeriv νs.variation x ∂νs.variation ≤
        Iminus fε u ν O + ENNReal.ofReal η ∧
      (∀ᵐ x ∂(volume.restrict O), hSigma fε εs us νn volume x = Θ.rnDeriv volume x) ∧
      (∀ᵐ x ∂(νs.variation.restrict O),
        hSigma fε εs us νn νs.variation x = Θ.rnDeriv νs.variation x) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have hfinI := (Soboxmeasures.finiteness hp0 hΩo hΩb hgrowth u ν hOo hOΩ)
  obtain ⟨hmeas, c, C, hc, hC, hgr⟩ := hgrowth
  set L' := Iminus fε u ν O + ENNReal.ofReal η with hL'_def
  have hLT : Iminus fε u ν O < ⊤ := hfinI.1.trans_lt hfinI.2
  have hL'T : L' < ⊤ := ENNReal.add_lt_top.2 ⟨hLT, ENNReal.ofReal_lt_top⟩
  have hLL' : Iminus fε u ν O < L' := ENNReal.lt_add_right hLT.ne (by simpa using hη)
  -- Step A: a near-optimal admissible family
  have hA : (⨅ (U : ℝ → W1p N m (ENNReal.ofReal p) Ω) (Λ : ℝ → VectorMeasure (Sp N) (Rl l))
      (_ : AdmissibleFamily O u ν U Λ),
        liminf (fun ε => Ieps (fε ε) (U ε) (Λ ε) O) (𝓝[>] 0)) < L' := hLL'
  obtain ⟨U, hU⟩ := iInf_lt_iff.1 hA
  obtain ⟨Λ, hΛ⟩ := iInf_lt_iff.1 hU
  obtain ⟨hadm, hlt⟩ := iInf_lt_iff.1 hΛ
  -- Step B: a sequence `ε_n → 0⁺` with `I_{ε_n} < I_- + η`
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hchoose : ∀ n : ℕ, ∃ ε, ε ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∧
      Ieps (fε ε) (U ε) (Λ ε) O < L' := fun n =>
    (hfreq.and_eventually (Ioo_mem_nhdsGT (by positivity))).exists.imp fun ε h => ⟨h.2, h.1⟩
  choose ε0 hε0 hIε0 using hchoose
  -- Step C: the densities
  have hdens : ∀ n, ∃ g' : Sp N → Rl l, HasDensity (Λ (ε0 n)) g' := by
    intro n
    have h := hIε0 n
    rw [Ieps] at h
    obtain ⟨g', hg'⟩ := iInf_lt_iff.1 (h.trans hL'T)
    obtain ⟨hg'd, -⟩ := iInf_lt_iff.1 hg'
    exact ⟨g', hg'd⟩
  choose g0 hg0 using hdens
  have hε0pos : ∀ n, 0 < ε0 n := fun n => (hε0 n).1
  -- Step D: the measures `Θ_n` and `|ν_n|⌊O`, and the extractions
  set dens : ℕ → Sp N → ℝ≥0∞ := fun n y => fε (ε0 n) y ((U (ε0 n)).grad y) (g0 n y)
    with hdens_def
  set Θs : ℕ → Measure (Sp N) := fun n => (volume.restrict O).withDensity (dens n) with hΘs_def
  set Vs : ℕ → Measure (Sp N) := fun n => (Λ (ε0 n)).variation.restrict O with hVs_def
  have hdensm : ∀ n, AEMeasurable (dens n) (volume.restrict O) := fun n =>
    (aemeasurable_integrand hΩo.measurableSet (hmeas _ (hε0pos n))
      (U (ε0 n)).memLp_grad.1.aemeasurable (hg0 n).1.1.aemeasurable.restrict).mono_measure
      (Measure.restrict_mono hOΩ le_rfl)
  have hΘsI : ∀ n (A : Set (Sp N)), MeasurableSet A → A ⊆ O →
      Θs n A = Ieps (fε (ε0 n)) (U (ε0 n)) (Λ (ε0 n)) A := by
    intro n A hA hAO
    rw [Ieps_eq_of_hasDensity _ _ (hg0 n), hΘs_def]
    simp only
    rw [withDensity_apply _ hA, Measure.restrict_restrict hA, inter_eq_left.2 hAO]
  have hΘsuniv : ∀ n, Θs n univ ≤ L' := by
    intro n
    rw [hΘs_def]; simp only
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← Ieps_eq_of_hasDensity _ _ (hg0 n)]
    exact (hIε0 n).le
  have hcinv : (ENNReal.ofReal c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using hc)
  have hVsuniv : ∀ n, Vs n univ ≤ (ENNReal.ofReal c)⁻¹ * L' := by
    intro n
    rw [hVs_def]; simp only
    rw [Measure.restrict_apply_univ, (hg0 n).eq_withDensityᵥ,
      Measure.variation_withDensityᵥ (hg0 n).1, withDensity_apply _ hOo.measurableSet]
    refine le_trans ?_ (mul_le_mul' le_rfl (hΘsuniv n))
    rw [hΘs_def]; simp only
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_const_mul' _ _ hcinv]
    refine setLIntegral_mono' hOo.measurableSet fun y hy => ?_
    have hco := (hgr _ (hε0pos n) y (hOΩ hy) ((U (ε0 n)).grad y) (g0 n y)).1
    have hle : ENNReal.ofReal c * ‖g0 n y‖ₑ ≤ dens n y := by
      refine le_trans ?_ hco
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) hc.le)
    have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
    calc ‖g0 n y‖ₑ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ‖g0 n y‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal c)⁻¹ * dens n y := by gcongr
  have hΘsfin : ∀ n, IsFiniteMeasure (Θs n) := fun n => ⟨(hΘsuniv n).trans_lt hL'T⟩
  have hVsfin : ∀ n, IsFiniteMeasure (Vs n) := fun n =>
    ⟨(hVsuniv n).trans_lt (ENNReal.mul_lt_top hcinv.lt_top hL'T)⟩
  have hK : IsCompact (closure O) := (hΩb.subset hOΩ).isCompact_closure
  have hOK : ∀ ν' : Measure (Sp N), ν'.restrict O (closure O)ᶜ = 0 := fun ν' => by
    rw [Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet]
    convert measure_empty (μ := ν')
    ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun h hy => h (subset_closure hy)
  have hΘsK : ∀ n, Θs n (closure O)ᶜ = 0 := fun n =>
    withDensity_absolutelyContinuous _ _ (hOK volume)
  obtain ⟨ψ1, hψ1, Θ, hΘfin, hΘconv⟩ := exists_subseq_tendsto_lintegral hK hΘsK hL'T.ne hΘsuniv
  have hVsfin' : ∀ k, IsFiniteMeasure (Vs (ψ1 k)) := fun k => hVsfin _
  obtain ⟨ψ2, hψ2, νbar, hνbarfin, hνbarconv⟩ := exists_subseq_tendsto_lintegral
    (μs := fun k => Vs (ψ1 k)) hK (fun k => hOK _)
    (ENNReal.mul_lt_top hcinv.lt_top hL'T).ne fun k => hVsuniv _
  set ψ : ℕ → ℕ := ψ1 ∘ ψ2 with hψ_def
  have hψ : StrictMono ψ := hψ1.comp hψ2
  -- Step E: the subsequence
  obtain ⟨hsupp, hLp, hweak⟩ := hadm
  obtain ⟨hgi, -, hsing, -⟩ := hdec
  set εs : ℕ → ℝ := fun n => ε0 (ψ n) with hεs_def
  have hε0lim : Tendsto ε0 atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun n => (hε0 n).1.le)
      fun n => (hε0 n).2.le
  have hεs0 : Tendsto εs atTop (𝓝 0) := hε0lim.comp hψ.tendsto_atTop
  have hεs' : Tendsto εs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hεs0, Eventually.of_forall fun n => hε0pos _⟩
  -- the test functions
  have htest : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      ∃ f : Sp N →ᵇ ℝ≥0, ∀ x, (f x : ℝ≥0∞) = ENNReal.ofReal (φ x) := by
    intro φ hφc hφO
    have hcs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
        subset_closure (by_contra fun h => hx (hφO x h))
    obtain ⟨K, hKb⟩ := hφc.bounded_above_of_compact_support hcs
    exact exists_bcf_ofReal hφc fun x => by rw [← Real.norm_eq_abs]; exact hKb x
  have hconvΘ : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (φ y) ∂Θs (ψ n)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)) := by
    intro φ hφc hφO
    obtain ⟨f, hf⟩ := htest φ hφc hφO
    have h := (hΘconv f).comp hψ2.tendsto_atTop
    simp only [hf] at h
    exact h
  have hOc : Oᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ (Sp N) (h ▸ hΩb.subset hOΩ)
  have hΘO : Θ O ≤ L' := measure_open_le_of_tendsto hOo hOc hconvΘ fun n => hΘsuniv _
  have hlbe : (∫⁻ x in O, Θ.rnDeriv volume x) +
      ∫⁻ x in O, Θ.rnDeriv νs.variation x ∂νs.variation ≤ L' := by
    obtain ⟨-, -, hsplit⟩ := splitting_rnDeriv νs hsing Θ
    rw [← (hsplit O).1]
    exact (hsplit O).2.trans hΘO
  have hI : ∀ n r x, cube r x ⊆ O →
      Ieps (fε (εs n)) (U (εs n)) (Λ (εs n)) (cube r x) = Θs (ψ n) (cube r x) :=
    fun n r x h => (hΘsI _ _ (isOpen_cube r x).measurableSet h).symm
  have hae : ∀ (σ : Measure (Sp N)) [IsLocallyFiniteMeasure σ],
      (∀ᵐ x ∂(σ.restrict O), ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ N) ≤
        limsup (fun ρ => σ (cube (s * ρ) x) / σ (cube ρ x)) (𝓝[>] 0)) →
      ∀ᵐ x ∂(σ.restrict O), hSigma fε εs (fun n => U (εs n)) (fun n => Λ (εs n)) σ x =
        Θ.rnDeriv σ x := by
    intro σ _ hreg
    filter_upwards [ae_lower_conditions hp1 hOo hc Θ ν σ (fun _ => (0 : Mat m N)), hreg,
      ae_restrict_of_ae (ae_tendsto_rnDeriv_cube σ Θ),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top Θ σ)] with x hx hxreg hxlim hxT
    obtain ⟨hxO, hσ, _⟩ := hx
    exact hSigma_eq_at hOo fε εs (fun n => U (εs n)) (fun n => Λ (εs n))
      (fun n => Θs (ψ n)) Θ hI hconvΘ σ hxO hσ hxT.ne hxlim hxreg
  have hae1 := hae volume (ae_of_all _ fun x s hs =>
    le_limsup_of_frequently_le (Eventually.frequently (eventually_nhdsWithin_of_forall
      fun ρ hρ => (volume_cube_ratio hs.1 hρ x).ge)) (by isBoundedDefault))
  have := isFiniteMeasure_variation νs
  have hae2 := hae νs.variation
    (measure_regular_of_isOpen hOo νs.variation fun K hK _ => hK.measure_lt_top)
  refine ⟨εs, fun n => U (εs n), fun n => Λ (εs n), fun n => g0 (ψ n), Θ, νbar,
    fun n => hε0pos _, hεs0, fun n => hsupp _ (hε0pos _), hLp.comp hεs',
    fun φ hφ => (hweak φ hφ).comp hεs', fun n => hg0 _, fun n => (hIε0 _).le, hL'T,
    hΘfin, hνbarfin, fun φ hφc hφO => ?_, fun φ hφc hφO => ?_, hlbe, hae1, hae2⟩
  · refine (hconvΘ φ hφc hφO).congr fun n => ?_
    rw [hΘs_def]; simp only
    rw [lintegral_withDensity_eq_lintegral_mul₀ (hdensm _)
      (ENNReal.measurable_ofReal.comp hφc.measurable).aemeasurable
      (g := fun y => ENNReal.ofReal (φ y))]
    exact lintegral_congr fun y => mul_comm _ _
  · obtain ⟨f, hf⟩ := htest φ hφc hφO
    have h := hνbarconv f
    simp only [hf] at h
    exact h

end Soboxmeasures


end BenBelgacemBennequin
