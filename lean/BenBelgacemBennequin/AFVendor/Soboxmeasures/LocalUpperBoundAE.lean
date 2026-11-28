import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.LocalUpperBound
import BenBelgacemBennequin.AFVendor.Soboxmeasures.SingularMeasure

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

























open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}



theorem ae_tendsto_lintegral_enorm_sub_rpow_cube_measure [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] (σ : Measure (Sp N))
    [IsLocallyFiniteMeasure σ] {p : ℝ} (hp : 1 ≤ p) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {g : Sp N → E} (hg : MemLp g (ENNReal.ofReal p) (σ.restrict Ω)) :
    ∀ᵐ x ∂(σ.restrict Ω), Tendsto
      (fun ρ => (∫⁻ y in cube ρ x, ‖g y - g x‖ₑ ^ p ∂σ) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hΩm := hΩ.measurableSet
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  set h : E → Sp N → ℝ≥0∞ := fun c => Ω.indicator fun y => ‖g y - c‖ₑ ^ p with hh_def
  have hhm : ∀ c, AEMeasurable (h c) σ := fun c =>
    (aemeasurable_indicator_iff hΩm).2 ((hg.1.sub aestronglyMeasurable_const).enorm.pow_const p)
  have hgfin : ∫⁻ y in Ω, ‖g y‖ₑ ^ p ∂σ ≠ ⊤ := by
    have h1 := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le] at h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h1 |>.ne
  have h2top : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hlamfin : ∀ c, ∀ K, IsCompact K → K ⊆ Ω → σ.withDensity (h c) K < ⊤ := by
    intro c K hK hKΩ
    rw [withDensity_apply' _ K]
    calc ∫⁻ y in K, h c y ∂σ ≤ ∫⁻ y in K, 2 ^ (p - 1) * (‖g y‖ₑ ^ p + ‖(0 : E) - c‖ₑ ^ p) ∂σ := by
          refine lintegral_mono fun y => ?_
          simp only [hh_def]
          by_cases hy : y ∈ Ω
          · rw [indicator_of_mem hy]
            simpa using enorm_sub_rpow_le hp (g y) c 0
          · rw [indicator_of_notMem hy]; exact zero_le
      _ = 2 ^ (p - 1) * ((∫⁻ y in K, ‖g y‖ₑ ^ p ∂σ) + ‖(0 : E) - c‖ₑ ^ p * σ K) := by
          rw [lintegral_const_mul' _ _ h2top, lintegral_add_right _ measurable_const,
            setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top h2top.lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
          · exact lt_of_le_of_lt (lintegral_mono_set hKΩ) hgfin.lt_top
          · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le enorm_ne_top)
              hK.measure_lt_top
  have hsf : ∀ c, SigmaFinite (σ.withDensity (h c)) := fun c =>
    SigmaFinite.withDensity_of_ne_top' fun y => by
      simp only [hh_def]
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy]; exact ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top
      · rw [indicator_of_notMem hy]; exact ENNReal.zero_ne_top
  have hall : ∀ᵐ x ∂(σ.restrict Ω), ∀ c ∈ D, Tendsto
      (fun ρ => σ.withDensity (h c) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)
      (𝓝 (h c x)) := by
    rw [ae_ball_iff hDc]
    intro c _
    filter_upwards [ae_tendsto_rnDeriv_cube_of_isOpen hΩ σ (σ.withDensity (h c))
      (hlamfin c), ae_restrict_of_ae (Measure.rnDeriv_withDensity₀ σ (hhm c))] with x hx hr
    rwa [hr] at hx
  filter_upwards [hall, ae_restrict_mem hΩm, ae_restrict_of_ae σ.support_mem_ae] with x hx hxΩ hxs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ cube ρ x ⊆ Ω := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 2 * r by linarith))] with ρ hρ hρr
    refine ⟨hρ, ?_⟩
    rw [cube_eq_ball hρ]
    exact (ball_subset_ball (by linarith)).trans hball
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose `c ∈ D` close to `g x`
  obtain ⟨η, hη0, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < ε := by
    rcases ENNReal.lt_iff_exists_real_btwn.1 hε with ⟨η, h0, h1, h2⟩
    exact ⟨η, ENNReal.ofReal_pos.1 h1, h2⟩
  set δ : ℝ := (η / 2 ^ (p + 1)) ^ (1 / p) with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hcD, hc⟩ := hDd.exists_dist_lt (g x) hδ
  have hcx : ‖g x - c‖ₑ ^ p ≤ ENNReal.ofReal (η / 2 ^ (p + 1)) := by
    rw [← edist_eq_enorm_sub, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (g x) c ^ p ≤ δ ^ p := Real.rpow_le_rpow dist_nonneg hc.le hp0.le
      _ = η / 2 ^ (p + 1) := by
          rw [hδ_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hlim := hx c hcD
  rw [show h c x = ‖g x - c‖ₑ ^ p by simp [hh_def, indicator_of_mem hxΩ]] at hlim
  -- the bound `2^{p-1} (λ_c(Q)/|Q| + |c - g(x)|ᵖ)` tends to `2^p |g(x) - c|ᵖ < ε`
  have hT : Tendsto (fun ρ => 2 ^ (p - 1) * (σ.withDensity (h c) (cube ρ x) /
      σ (cube ρ x) + ‖c - g x‖ₑ ^ p)) (𝓝[>] 0)
      (𝓝 (2 ^ (p - 1) * (‖g x - c‖ₑ ^ p + ‖c - g x‖ₑ ^ p))) :=
    ENNReal.Tendsto.const_mul (hlim.add tendsto_const_nhds) (Or.inr h2top)
  have hlt : 2 ^ (p - 1) * (‖g x - c‖ₑ ^ p + ‖c - g x‖ₑ ^ p) < ε := by
    have h22 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
      calc (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = 2 ^ p := by
          rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]
    rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub, edist_comm c, ← two_mul, ← mul_assoc, h22,
      edist_eq_enorm_sub]
    refine lt_of_le_of_lt ?_ hηε
    calc (2 : ℝ≥0∞) ^ p * ‖g x - c‖ₑ ^ p ≤ 2 ^ p * ENNReal.ofReal (η / 2 ^ (p + 1)) := by gcongr
      _ ≤ ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) p]
  filter_upwards [hsmall, hT.eventually (gt_mem_nhds hlt)] with ρ ⟨hρ, hsub⟩ hρlt
  refine le_trans ?_ hρlt.le
  have hQ0 : σ (cube ρ x) ≠ 0 := by
    refine ((Measure.mem_support_iff_forall x).1 hxs _ ((isOpen_cube ρ x).mem_nhds ?_)).ne'
    rw [cube_eq_ball hρ]
    exact mem_ball_self (by linarith)
  have hQT : σ (cube ρ x) ≠ ⊤ := (isBounded_cube ρ x).measure_lt_top.ne
  have hQm := (isOpen_cube ρ x).measurableSet
  have hlam : σ.withDensity (h c) (cube ρ x) = ∫⁻ y in cube ρ x, ‖g y - c‖ₑ ^ p ∂σ := by
    rw [withDensity_apply _ hQm]
    exact setLIntegral_congr_fun hQm fun y hy => by
      simp only [hh_def, indicator_of_mem (hsub hy)]
  rw [hlam]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in cube ρ x, ‖g y - g x‖ₑ ^ p ∂σ
      ≤ ∫⁻ y in cube ρ x, 2 ^ (p - 1) * (‖g y - c‖ₑ ^ p + ‖c - g x‖ₑ ^ p) ∂σ :=
        lintegral_mono fun y => enorm_sub_rpow_le hp (g y) (g x) c
    _ = 2 ^ (p - 1) * ((∫⁻ y in cube ρ x, ‖g y - c‖ₑ ^ p ∂σ) +
          ‖c - g x‖ₑ ^ p * σ (cube ρ x)) := by
        rw [lintegral_const_mul' _ _ h2top, lintegral_add_right _ measurable_const,
          setLIntegral_const]
    _ = 2 ^ (p - 1) * ((∫⁻ y in cube ρ x, ‖g y - c‖ₑ ^ p ∂σ) / σ (cube ρ x) +
          ‖c - g x‖ₑ ^ p) * σ (cube ρ x) := by
        rw [mul_assoc, add_mul, ENNReal.div_mul_cancel hQ0 hQT]



theorem meps_le_alphaUNu {p : ℝ} {Ω : Set (Sp N)} (hΩfin : volume Ω ≠ ⊤)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l), f y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : AEStronglyMeasurable F (volume.restrict Ω))
    (ν : VectorMeasure (Sp N) (Rl l)) {U : Set (Sp N)} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) : meps (ENNReal.ofReal p) f F (ν U) U ≤ alphaUNu p C Ω F ν U := by
  rw [alphaUNu_apply hU.measurableSet hUΩ]
  refine (meps_le_alpha hU.measurableSet (hU.measure_ne_zero volume hne)
    (measure_ne_top_of_subset hUΩ hΩfin) hC (fun y hy => hgr y (hUΩ hy))
    (hF.mono_measure (Measure.restrict_mono hUΩ le_rfl)) (ν U)).trans ?_
  gcongr
  exact VectorMeasure.enorm_measure_le_variation _ _




theorem ae_tendsto_density [NeZero N] (σ lam : Measure (Sp N)) [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure lam] (hls : lam ⟂ₘ σ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {d : Sp N → Rl l} (hd : Integrable d σ) (ν : VectorMeasure (Sp N) (Rl l))
    (hν : ∀ ρ x, ‖ν (cube ρ x) - ∫ y in cube ρ x, d y ∂σ‖ ≤ (lam (cube ρ x)).toReal) :
    ∀ᵐ x ∂(σ.restrict Ω), Tendsto
      (fun ρ => ‖d x - ((σ (cube ρ x)).toReal)⁻¹ • ν (cube ρ x)‖) (𝓝[>] 0) (𝓝 0) := by
  have hd1 : MemLp d (ENNReal.ofReal 1) (σ.restrict Ω) := by
    simpa using (memLp_one_iff_integrable.2 hd).restrict Ω
  filter_upwards [ae_tendsto_lintegral_enorm_sub_rpow_cube_measure σ le_rfl hΩ hd1,
    ae_restrict_of_ae (ae_tendsto_rnDeriv_cube σ lam),
    ae_restrict_of_ae ((Measure.rnDeriv_eq_zero lam σ).2 hls),
    ae_restrict_of_ae σ.support_mem_ae] with x hL hR h0 hxs
  rw [h0, Pi.zero_apply] at hR
  simp only [ENNReal.rpow_one] at hL
  have hA := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  have hB := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR
  simp only [ENNReal.toReal_zero] at hA hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hA.add hB) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hQ0 : σ (cube ρ x) ≠ 0 := by
    refine ((Measure.mem_support_iff_forall x).1 hxs _ ((isOpen_cube ρ x).mem_nhds ?_)).ne'
    rw [cube_eq_ball hρ0]
    exact mem_ball_self (by linarith)
  have hQT : σ (cube ρ x) ≠ ⊤ := (isBounded_cube ρ x).measure_lt_top.ne
  have hpos : 0 < (σ (cube ρ x)).toReal := ENNReal.toReal_pos hQ0 hQT
  have : IsFiniteMeasure (σ.restrict (cube ρ x)) := isFiniteMeasure_restrict.2 hQT
  set I := ∫ y in cube ρ x, d y ∂σ with hI_def
  have hId : (σ (cube ρ x)).toReal • d x - I = ∫ y in cube ρ x, (d x - d y) ∂σ := by
    rw [integral_sub (integrable_const _) hd.integrableOn, setIntegral_const, measureReal_def]
  have hnI : ‖∫ y in cube ρ x, (d x - d y) ∂σ‖ ≤
      (∫⁻ y in cube ρ x, ‖d y - d x‖ₑ ∂σ).toReal := by
    have hm : AEStronglyMeasurable (fun y => d x - d y) (σ.restrict (cube ρ x)) :=
      aestronglyMeasurable_const.sub hd.1.restrict
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [integral_norm_eq_lintegral_enorm hm]
    congr 1
    exact lintegral_congr fun y => by rw [← enorm_neg, neg_sub]
  calc ‖d x - ((σ (cube ρ x)).toReal)⁻¹ • ν (cube ρ x)‖
      = ((σ (cube ρ x)).toReal)⁻¹ * ‖((σ (cube ρ x)).toReal • d x - I) + (I - ν (cube ρ x))‖ := by
        rw [sub_add_sub_cancel, ← norm_smul_of_nonneg (inv_nonneg.2 hpos.le), smul_sub, smul_smul,
          inv_mul_cancel₀ hpos.ne', one_smul]
    _ ≤ ((σ (cube ρ x)).toReal)⁻¹ * ((∫⁻ y in cube ρ x, ‖d y - d x‖ₑ ∂σ).toReal +
          (lam (cube ρ x)).toReal) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [hId]; exact hnI
        · rw [norm_sub_rev]; exact hν ρ x
    _ = (∫⁻ y in cube ρ x, ‖d y - d x‖ₑ ∂σ).toReal / (σ (cube ρ x)).toReal +
          (lam (cube ρ x)).toReal / (σ (cube ρ x)).toReal := by
        rw [mul_add, inv_mul_eq_div, inv_mul_eq_div]

theorem isFiniteMeasure_gammaM {p : ℝ} (hp : 0 < p) {Ω : Set (Sp N)} (hΩfin : volume Ω ≠ ⊤)
    {F : Sp N → Mat m N} (hF : MemLp F (ENNReal.ofReal p) (volume.restrict Ω))
    (ν : VectorMeasure (Sp N) (Rl l)) : IsFiniteMeasure (gammaM p Ω F ν) := by
  have := isFiniteMeasure_variation ν
  refine ⟨?_⟩
  rw [gammaM, Measure.add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ENNReal.add_lt_top.2 ⟨?_, measure_lt_top _ _⟩
  rw [lintegral_add_left' aemeasurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have h := lintegral_ofReal_norm_rpow_eq hp F (volume.restrict Ω)
  have heq : (∫⁻ y in Ω, ‖F y‖ₑ ^ p) = ∫⁻ y in Ω, ENNReal.ofReal (‖F y‖ ^ p) :=
    lintegral_congr fun y => (ofReal_norm_rpow hp.le (F y)).symm
  rw [heq, h]
  exact ENNReal.add_lt_top.2 ⟨hΩfin.lt_top,
    ENNReal.rpow_lt_top_of_nonneg hp.le hF.eLpNorm_lt_top.ne⟩






theorem local_upper_bound_ae [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω fε)
    (u : W1p N m (ENNReal.ofReal p) Ω) (ν νs : VectorMeasure (Sp N) (Rl l))
    (σ : Measure (Sp N)) [IsLocallyFiniteMeasure σ] (A : Sp N → Mat m N) (d : Sp N → Rl l)
    (D : Sp N → ℝ)
    (hlim : ∀ᵐ x ∂(σ.restrict Ω), Tendsto
      (fun ρ => mplusReal p fε u.grad ν (cube ρ x) / (σ (cube ρ x)).toReal)
      (𝓝[{ρ : ℝ | 0 < ρ ∧ (muOf νs).restrict Ω (frontier (cube ρ x)) = 0}] 0) (𝓝 (D x)))
    (h4 : ∀ᵐ x ∂(σ.restrict Ω), Tendsto (fun s => (∫⁻ z in cube s x,
      ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) (A x) x z‖ₑ ^ p) /
        (ENNReal.ofReal (s ^ p) * σ (cube s x))) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᵐ x ∂(σ.restrict Ω), Tendsto
      (fun ρ => ‖d x - ((σ (cube ρ x)).toReal)⁻¹ • ν (cube ρ x)‖) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x ∂(σ.restrict Ω), ENNReal.ofReal (D x) ≤
      limsup (fun ρ => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A x)
        ((σ (cube ρ x)).toReal • d x) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)) (𝓝[>] 0) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have hΩm := hΩo.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  obtain ⟨-, c, C, hc, hC, hgr⟩ := hgrowth
  have hgr' : ∀ ε > 0, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)) :=
    fun ε hε y hy ξ v => (hgr ε hε y hy ξ v).2
  have := isFiniteMeasure_variation νs
  have hμfin : IsFiniteMeasure ((muOf νs).restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ, muOf, Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨hΩfin.lt_top, measure_lt_top _ _⟩⟩
  have hγfin := isFiniteMeasure_gammaM hp0 hΩfin u.memLp_grad ν
  have hαfin := isFiniteMeasure_alphaUNu (C := C) hp0 hΩfin u.memLp_grad ν
  filter_upwards [hlim, h4, hd, ae_restrict_mem hΩm, ae_restrict_of_ae σ.support_mem_ae,
    ae_restrict_of_ae (ae_tendsto_rnDeriv_cube σ (gammaM p Ω u.grad ν)),
    ae_restrict_of_ae (Measure.rnDeriv_lt_top (gammaM p Ω u.grad ν) σ),
    measure_regular_of_isOpen hΩo σ (fun K hK _ => hK.measure_lt_top)]
    with x hx1 hx4 hxd hxΩ hxs hxγ hxγT hreg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo x hxΩ
  have hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤ := by
    intro ρ hρ
    refine ⟨(Measure.mem_support_iff_forall x).1 hxs _ ((isOpen_cube ρ x).mem_nhds ?_),
      (isBounded_cube ρ x).measure_lt_top.ne⟩
    rw [cube_eq_ball hρ]
    exact mem_ball_self (by linarith)
  set G : Set ℝ := {ρ : ℝ | 0 < ρ ∧ (muOf νs).restrict Ω (frontier (cube ρ x)) = 0} with hG_def
  have hG : {r : ℝ | 0 < r ∧ r ∉ G}.Countable := by
    refine (countable_positive_cube_frontier_measure (μ := (muOf νs).restrict Ω) x).mono ?_
    rintro ρ ⟨hρ, hρG⟩
    exact ⟨hρ, pos_iff_ne_zero.2 fun h => hρG ⟨hρ, h⟩⟩
  -- `cond-x-0`, in `[0, ∞]`
  have h0 : Tendsto (fun s => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) u.grad
      (ν (cube s x)) (cube s x) / σ (cube s x)) (𝓝[>] 0)) (𝓝[G] 0)
      (𝓝 (ENNReal.ofReal (D x))) := by
    refine (ENNReal.tendsto_ofReal hx1).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (eventually_lt_nhds (show (0 : ℝ) < 2 * r by linarith))] with s hsG hsr
    have hs : 0 < s := hsG.1
    have hsub : cube s x ⊆ Ω := by
      rw [cube_eq_ball hs]; exact (ball_subset_ball (by linarith)).trans hball
    have hne : (cube s x).Nonempty :=
      ⟨x, by rw [cube_eq_ball hs]; exact mem_ball_self (by linarith)⟩
    have hfin : limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) u.grad (ν (cube s x)) (cube s x) /
        σ (cube s x)) (𝓝[>] 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.div_ne_top (measure_ne_top (alphaUNu p C Ω u.grad ν)
        (cube s x)) (hσ s hs).1.ne') (limsup_le_of_le (by isBoundedDefault) ?_)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ENNReal.div_le_div_right (meps_le_alphaUNu hΩfin hC.le (hgr' ε hε) u.memLp_grad.1 ν
        (isOpen_cube s x) hne hsub) _
    rw [mplusReal_div_eq p fε u.grad ν _ (hσ s hs).1.ne', ENNReal.ofReal_toReal hfin]
  have hmain := local_upper_bound_at hΩo hΩb u hC.le hgr' ν σ (A x) hxΩ hG h0 hσ hxγT.ne hxγ hx4
    hreg
  -- localization (Corollary 7.1)
  obtain ⟨e, he, hev⟩ := localization_measure hΩo hc hC.le hgr σ ν (fun _ _ => A x)
    (fun _ => aestronglyMeasurable_const) hxΩ
    (eventually_nhdsWithin_of_forall fun ρ hρ => hσ ρ hρ) (d x) hxd
  refine hmain.trans ?_
  calc limsup (fun ρ => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A x)
        (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)) (𝓝[>] 0)
      ≤ limsup (fun ρ => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A x)
          ((σ (cube ρ x)).toReal • d x) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) + e ρ) (𝓝[>] 0) := by
        refine limsup_le_limsup (hev.mono fun ρ hρ => ?_)
        dsimp only
        rw [← limsup_add_const (𝓝[>] (0 : ℝ)) _ (e ρ) (by isBoundedDefault)
          (by isBoundedDefault)]
        exact limsup_le_limsup (eventually_nhdsWithin_of_forall (s := Ioi 0)
          fun ε hε => (hρ ε hε).2)
    _ ≤ _ := by
        refine (ENNReal.limsup_add_le' _ _).trans ?_
        rw [he.limsup_eq, add_zero]









theorem local_bound_upper [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞}
    (hgrowth : GrowthC1 p Ω fε) (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) :
    (∀ᵐ x ∂(volume.restrict Ω),
      ENNReal.ofReal (Dlower ((muOf νs).restrict Ω) Ω
        (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal ≤
      limsup (fun ρ => limsup (fun ε => ratioReg (ENNReal.ofReal p) (fε ε) x (u.grad x) (g x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0)) ∧
    (∀ᵐ x ∂(νs.variation.restrict Ω),
      ENNReal.ofReal (Dlower ((muOf νs).restrict Ω) Ω
        (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal ≤
      limsup (fun ρ => limsup (fun ε => ratioSing (ENNReal.ofReal p) (fε ε) νs.variation x (w x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0)) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have hVP := vitali_pre hΩo hΩb hgrowth u hdec
  obtain ⟨hgi, -, hsing, hν, hwi, hνs, -⟩ := hdec
  have := isFiniteMeasure_variation νs
  set Dm : Sp N → ℝ := fun x => (Dlower ((muOf νs).restrict Ω) Ω
    (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal with hDm_def
  constructor
  · -- `σ = 𝓛_N`: `A = ∇u(x)`, `d = g`
    have hlim := (hVP.2.2.1 volume (by simp)).1
    have h4 : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun s => (∫⁻ z in cube s x,
        ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) (u.grad x) x z‖ₑ ^ p) /
          (ENNReal.ofReal (s ^ p) * volume (cube s x))) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [ae_tendsto_affine_mean hΩo u] with x hx
      refine hx.congr fun s => ?_
      congr 1
      refine lintegral_congr fun z => ?_
      rw [ofReal_norm_rpow hp0.le, enorm_sub_rev]
      simp [affineMap]
    have hd := ae_tendsto_density volume νs.variation hsing hΩo hgi ν fun ρ x => by
      rw [hν _ (isOpen_cube ρ x).measurableSet, add_sub_cancel_left, ← toReal_enorm]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.enorm_measure_le_variation _ _)
    filter_upwards [local_upper_bound_ae hΩo hΩb hgrowth u ν νs volume (fun x => u.grad x) g Dm
      hlim h4 hd] with x hx
    simp only [ratioReg]
    exact hx
  · -- `σ = |νˢ|`: `A = 0`, `d = w`
    have hlim := (hVP.2.2.1 νs.variation (by simp)).1
    have h4 : ∀ᵐ x ∂(νs.variation.restrict Ω), Tendsto (fun s => (∫⁻ z in cube s x,
        ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) 0 x z‖ₑ ^ p) /
          (ENNReal.ofReal (s ^ p) * νs.variation (cube s x))) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [lemme_mesure_singuliere hp1 hΩo u νs.variation
        (fun K hK _ => hK.measure_lt_top) hsing] with x hx
      refine hx.congr fun s => ?_
      congr 1
      refine lintegral_congr fun z => ?_
      rw [ofReal_norm_rpow hp0.le, enorm_sub_rev]
      simp [affineMap]
    set lam : Measure (Sp N) := volume.withDensity fun y => ‖g y‖ₑ with hlam_def
    have hlamfin : IsFiniteMeasure lam := by
      refine ⟨?_⟩
      rw [hlam_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hgi.2
    have hls : lam ⟂ₘ νs.variation :=
      hsing.symm.mono_ac (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl
    have hd := ae_tendsto_density νs.variation lam hls hΩo hwi ν fun ρ x => by
      rw [hν _ (isOpen_cube ρ x).measurableSet, hνs _ (isOpen_cube ρ x).measurableSet,
        add_sub_cancel_right, hlam_def, withDensity_apply _ (isOpen_cube ρ x).measurableSet]
      exact (norm_integral_le_lintegral_norm _).trans (le_of_eq (by
        congr 1; exact lintegral_congr fun y => ofReal_norm _))
    filter_upwards [local_upper_bound_ae hΩo hΩb hgrowth u ν νs νs.variation (fun _ => 0) w Dm
      hlim h4 hd] with x hx
    simp only [ratioSing]
    exact hx

end Soboxmeasures


end BenBelgacemBennequin
