import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Mollification

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/






















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal Convolution

namespace Soboxmeasures

variable {N m : ℕ}

theorem convex_cube (ρ : ℝ) (x : Sp N) : Convex ℝ (cube ρ x) := by
  unfold cube
  exact convex_pi fun i _ => convex_Ioo _ _

theorem norm_sub_le_of_mem_cube {ρ : ℝ} (hρ : 0 ≤ ρ) {x y z : Sp N} (hy : y ∈ cube ρ x)
    (hz : z ∈ cube ρ x) : ‖y - z‖ ≤ ρ := by
  refine (pi_norm_le_iff_of_nonneg hρ).2 fun i => ?_
  have h1 := hy i (mem_univ i)
  have h2 := hz i (mem_univ i)
  simp only [mem_Ioo] at h1 h2
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith



theorem norm_sub_rpow_le_segment {p : ℝ} (hp : 1 ≤ p) {φ : Sp N → Tgt m}
    (hφ : ContDiff ℝ 1 φ) {ρ : ℝ} (hρ : 0 ≤ ρ) {x y z : Sp N} (hy : y ∈ cube ρ x)
    (hz : z ∈ cube ρ x) :
    ENNReal.ofReal (‖φ y - φ z‖ ^ p) ≤ ENNReal.ofReal (ρ ^ p) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ φ (z + t • (y - z))‖ ^ p) := by
  set γ : ℝ → Sp N := fun t => z + t • (y - z) with hγ_def
  set g : ℝ → Tgt m := fun t => fderiv ℝ φ (γ t) (y - z) with hg_def
  have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hdf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hgc : Continuous g := (hdf.comp hγc).clm_apply continuous_const
  have hderiv : ∀ t, HasDerivAt (fun t => φ (γ t)) (g t) t := by
    intro t
    have hγd : HasDerivAt γ (y - z) t := by
      have h := ((hasDerivAt_id t).smul_const (y - z)).const_add z
      rw [one_smul] at h
      exact h
    exact ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hγd
  have hFTC : φ y - φ z = ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hgc.intervalIntegrable 0 1)]
    simp [hγ_def]
  -- Jensen on the probability measure `𝓛¹⌊]0,1]`
  have hprob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hgi : Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hgc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have hgp : Integrable (fun t => ‖g t‖ ^ p) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((hgc.norm.rpow_const fun _ => Or.inr (by linarith)).integrableOn_Icc (a := 0)
      (b := 1)).mono_set Ioc_subset_Icc_self
  have hJ := norm_rpow_integral_le hp hgi hgp
  rw [← intervalIntegral.integral_of_le zero_le_one, ← hFTC] at hJ
  have hyz : ‖y - z‖ ≤ ρ := norm_sub_le_of_mem_cube hρ hy hz
  have hpt : ∀ t, ‖g t‖ ^ p ≤ ρ ^ p * ‖fderiv ℝ φ (γ t)‖ ^ p := by
    intro t
    rw [← Real.mul_rpow hρ (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
    calc ‖g t‖ ≤ ‖fderiv ℝ φ (γ t)‖ * ‖y - z‖ := (fderiv ℝ φ (γ t)).le_opNorm _
      _ ≤ ‖fderiv ℝ φ (γ t)‖ * ρ := by gcongr
      _ = ρ * ‖fderiv ℝ φ (γ t)‖ := mul_comm _ _
  calc ENNReal.ofReal (‖φ y - φ z‖ ^ p)
      ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖g t‖ ^ p) := ENNReal.ofReal_le_ofReal hJ
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖g t‖ ^ p) :=
        ofReal_integral_eq_lintegral_ofReal hgp (Eventually.of_forall fun t => by positivity)
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ ^ p) *
          ENNReal.ofReal (‖fderiv ℝ φ (γ t)‖ ^ p) := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt t)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top


theorem lintegral_indicator_comp_homothety_le {G : Sp N → ℝ≥0∞} {s : ℝ}
    (hs : 1 / 2 ≤ s) (x₀ : Sp N) {Q : Set (Sp N)} (hQ : MeasurableSet Q) (A : Set (Sp N)) :
    ∫⁻ y in A, Q.indicator G (homothety x₀ s y) ≤
      ENNReal.ofReal (2 ^ N) * ∫⁻ w in Q, G w := by
  have hs0 : 0 < s := by linarith
  have hm : Measurable (homothety (N := N) x₀ s) := by
    unfold homothety; fun_prop
  calc ∫⁻ y in A, Q.indicator G (homothety x₀ s y)
      ≤ ∫⁻ y, Q.indicator G (homothety x₀ s y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in homothety x₀ s ⁻¹' Q, G (homothety x₀ s y) := by
        rw [← lintegral_indicator (hm hQ)]
        rfl
    _ = ENNReal.ofReal |(s ^ N)⁻¹| * ∫⁻ w in Q, G w := setLIntegral_comp_homothety G hs0 x₀ hQ
    _ ≤ ENNReal.ofReal (2 ^ N) * ∫⁻ w in Q, G w := by
        gcongr
        rw [abs_of_pos (by positivity), ← inv_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ N
        rw [inv_le_comm₀ hs0 two_pos]
        linarith



theorem lintegral_lintegral_norm_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) {φ : Sp N → Tgt m}
    (hφ : ContDiff ℝ 1 φ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Sp N) :
    ∫⁻ y in cube ρ x, ∫⁻ z in cube ρ x, ENNReal.ofReal (‖φ y - φ z‖ ^ p) ≤
      ENNReal.ofReal (ρ ^ p) * (ENNReal.ofReal (2 ^ N) * volume (cube ρ x) *
        ∫⁻ w in cube ρ x, ENNReal.ofReal (‖fderiv ℝ φ w‖ ^ p)) := by
  set Q := cube ρ x with hQ_def
  have hQm : MeasurableSet Q := (isOpen_cube ρ x).measurableSet
  set G : Sp N → ℝ≥0∞ := fun w => ENNReal.ofReal (‖fderiv ℝ φ w‖ ^ p) with hG_def
  have hdf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp
      ((hdf.norm.rpow_const fun _ => Or.inr (by linarith)).measurable)
  set H : Sp N → Sp N → ℝ → ℝ≥0∞ := fun y z t => Q.indicator G (z + t • (y - z)) with hH_def
  have hHm : Measurable fun q : (Sp N × Sp N) × ℝ => H q.1.1 q.1.2 q.2 := by
    refine (hGm.indicator hQm).comp ?_
    fun_prop
  -- Step A: pointwise bound
  have hA : ∀ y ∈ Q, ∀ z ∈ Q, ENNReal.ofReal (‖φ y - φ z‖ ^ p) ≤
      ENNReal.ofReal (ρ ^ p) * ∫⁻ t in Ioc (0 : ℝ) 1, H y z t := by
    intro y hy z hz
    refine (norm_sub_rpow_le_segment hp hφ hρ hy hz).trans_eq ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hmem : z + t • (y - z) ∈ Q :=
      (convex_cube ρ x).add_smul_sub_mem hz hy ⟨ht.1.le, ht.2⟩
    simp only [hH_def, indicator_of_mem hmem, hG_def]
  -- Step C: bound for fixed `t`
  have hC : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ y in Q, ∫⁻ z in Q, H y z t ≤
      ENNReal.ofReal (2 ^ N) * volume Q * ∫⁻ w in Q, G w := by
    intro t ht
    rcases le_or_gt t (1 / 2) with h | h
    · calc ∫⁻ y in Q, ∫⁻ z in Q, H y z t
          ≤ ∫⁻ _ in Q, ENNReal.ofReal (2 ^ N) * ∫⁻ w in Q, G w := by
            refine lintegral_mono fun y => ?_
            have hh : ∀ z, H y z t = Q.indicator G (homothety y (1 - t) z) := by
              intro z
              simp only [hH_def, homothety]
              congr 1
              module
            simp only [hh]
            exact lintegral_indicator_comp_homothety_le (by linarith) y hQm Q
        _ = _ := by rw [setLIntegral_const]; ring
    · have hsw : ∫⁻ y in Q, ∫⁻ z in Q, H y z t = ∫⁻ z in Q, ∫⁻ y in Q, H y z t := by
        refine lintegral_lintegral_swap ?_
        exact (hHm.comp (measurable_id.prodMk measurable_const)).aemeasurable
      rw [hsw]
      calc ∫⁻ z in Q, ∫⁻ y in Q, H y z t
          ≤ ∫⁻ _ in Q, ENNReal.ofReal (2 ^ N) * ∫⁻ w in Q, G w := by
            refine lintegral_mono fun z => ?_
            have hh : ∀ y, H y z t = Q.indicator G (homothety z t y) := fun y => rfl
            simp only [hh]
            exact lintegral_indicator_comp_homothety_le h.le z hQm Q
        _ = _ := by rw [setLIntegral_const]; ring
  -- Step B: Tonelli
  have hB : ∫⁻ y in Q, ∫⁻ z in Q, ∫⁻ t in Ioc (0 : ℝ) 1, H y z t =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in Q, ∫⁻ z in Q, H y z t := by
    have h1 : ∀ y, ∫⁻ z in Q, ∫⁻ t in Ioc (0 : ℝ) 1, H y z t =
        ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in Q, H y z t := by
      intro y
      refine lintegral_lintegral_swap ?_
      exact (hHm.comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)).aemeasurable
    simp only [h1]
    refine lintegral_lintegral_swap ?_
    refine Measurable.aemeasurable ?_
    refine Measurable.lintegral_prod_right' (f := fun (q : (Sp N × ℝ) × Sp N) =>
      H q.1.1 q.2 q.1.2) ?_
    exact hHm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  calc ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (‖φ y - φ z‖ ^ p)
      ≤ ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (ρ ^ p) * ∫⁻ t in Ioc (0 : ℝ) 1, H y z t := by
        refine setLIntegral_mono' hQm fun y hy => ?_
        exact setLIntegral_mono' hQm fun z hz => hA y hy z hz
    _ = ENNReal.ofReal (ρ ^ p) * ∫⁻ y in Q, ∫⁻ z in Q, ∫⁻ t in Ioc (0 : ℝ) 1, H y z t := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext y
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        rw [hB]
        gcongr
        calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in Q, ∫⁻ z in Q, H y z t
            ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 ^ N) * volume Q * ∫⁻ w in Q, G w :=
              setLIntegral_mono' measurableSet_Ioc hC
          _ = _ := by simp


theorem lintegral_ofReal_norm_rpow_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (f : α → E) (μ : Measure α) :
    ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ p) ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]
  congr 1; ext y
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]


theorem memLp_indicator_of_restrict {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f : α → E} {p : ℝ≥0∞}
    (hf : MemLp f p (μ.restrict s)) : MemLp (s.indicator f) p μ :=
  (memLp_indicator_iff_restrict hs).2 hf


theorem eLpNorm_restrict_le_add_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : α → E} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (s : Set α) :
    eLpNorm f p (μ.restrict s) ≤ eLpNorm g p (μ.restrict s) + eLpNorm (f - g) p μ := by
  calc eLpNorm f p (μ.restrict s) = eLpNorm (g + (f - g)) p (μ.restrict s) := by
        rw [add_sub_cancel]
    _ ≤ eLpNorm g p (μ.restrict s) + eLpNorm (f - g) p (μ.restrict s) :=
        eLpNorm_add_le hg.restrict (hf.sub hg).restrict hp
    _ ≤ _ := by
        gcongr
        exact Measure.restrict_le_self


theorem closedBall_subset_cube {ρ ρ' r : ℝ} (hr : r < (ρ' - ρ) / 2) {x z : Sp N}
    (hz : z ∈ cube ρ x) : closedBall z r ⊆ cube ρ' x := by
  intro w hw i _
  have hzi := hz i (mem_univ i)
  simp only [mem_Ioo] at hzi ⊢
  rw [mem_closedBall, dist_eq_norm] at hw
  have hi : |w i - z i| ≤ r := by
    have := norm_le_pi_norm (w - z) i
    rw [Real.norm_eq_abs] at this
    exact this.trans hw
  rw [abs_le] at hi
  constructor <;> linarith [hi.1, hi.2]



theorem lintegral_lintegral_norm_sub_rpow_le_liminf {μ : Measure (Sp N)} [SFinite μ] {p : ℝ}
    (hp : 0 < p) {φ : ℕ → Sp N → Tgt m} (hφc : ∀ i, Continuous (φ i)) {f : Sp N → Tgt m}
    (hae : ∀ᵐ y ∂μ, Tendsto (fun i => φ i y) atTop (𝓝 (f y))) :
    ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖f y - f z‖ ^ p) ∂μ ∂μ ≤
      liminf (fun i => ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖φ i y - φ i z‖ ^ p) ∂μ ∂μ) atTop := by
  set F : ℕ → Sp N → Sp N → ℝ≥0∞ := fun k y z => ENNReal.ofReal (‖φ k y - φ k z‖ ^ p)
    with hF_def
  have hFc : ∀ k, Continuous fun q : Sp N × Sp N => F k q.1 q.2 := fun k =>
    ENNReal.continuous_ofReal.comp
      ((((hφc k).comp continuous_fst).sub ((hφc k).comp continuous_snd)).norm.rpow_const
        fun _ => Or.inr hp.le)
  have hpt : ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
      ENNReal.ofReal (‖f y - f z‖ ^ p) = liminf (fun i => F i y z) atTop := by
    filter_upwards [hae] with y hy
    filter_upwards [hae] with z hz
    exact (((ENNReal.continuous_ofReal.tendsto _).comp
      (((hy.sub hz).norm).rpow_const (Or.inr hp.le))).liminf_eq).symm
  calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖f y - f z‖ ^ p) ∂μ ∂μ
      = ∫⁻ y, ∫⁻ z, liminf (fun i => F i y z) atTop ∂μ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hpt] with y hy
        exact lintegral_congr_ae hy
    _ ≤ ∫⁻ y, liminf (fun i => ∫⁻ z, F i y z ∂μ) atTop ∂μ := by
        refine lintegral_mono fun y => lintegral_liminf_le' fun i => ?_
        exact ((hFc i).comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
    _ ≤ liminf (fun i => ∫⁻ y, ∫⁻ z, F i y z ∂μ ∂μ) atTop := by
        refine lintegral_liminf_le' fun i => ?_
        exact ((hFc i).measurable.lintegral_prod_right').aemeasurable




theorem lintegral_lintegral_norm_sub_rpow_le_of_hasWeakGrad {p : ℝ} (hp : 1 ≤ p)
    {U : Set (Sp N)} {u : Sp N → Tgt m} {g : Sp N → Mat m N} (hweak : HasWeakGrad U u g)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict U))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict U)) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ)
    (hρρ' : ρ < ρ') (x : Sp N) (hV : cube ρ' x ⊆ U) :
    ∫⁻ y in cube ρ x, ∫⁻ z in cube ρ x, ENNReal.ofReal (‖u y - u z‖ ^ p) ≤
      ENNReal.ofReal (ρ ^ p) * (ENNReal.ofReal (2 ^ N) * volume (cube ρ x) *
        ∫⁻ w in cube ρ x, ENNReal.ofReal (‖g w‖ ^ p)) := by
  set Q := cube ρ x with hQ_def
  set V := cube ρ' x with hV_def
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hVm : MeasurableSet V := (isOpen_cube ρ' x).measurableSet
  have hQm : MeasurableSet Q := (isOpen_cube ρ x).measurableSet
  have hQV : Q ⊆ V := SubaddCube.cube_subset_cube hρρ'.le x
  -- extension by zero off `V`
  obtain ⟨f, hfm, hfu, hfloc, G, hGm, hGg, hGloc, hweakV⟩ :
      ∃ f : Sp N → Tgt m, MemLp f (ENNReal.ofReal p) volume ∧ (∀ y ∈ Q, f y = u y) ∧
        LocallyIntegrable f volume ∧ ∃ G : Sp N → Mat m N,
        MemLp G (ENNReal.ofReal p) volume ∧ (∀ y ∈ Q, G y = g y) ∧
        LocallyIntegrable G volume ∧ HasWeakGrad V f G := by
    have hfm : MemLp (V.indicator u) (ENNReal.ofReal p) volume :=
      memLp_indicator_of_restrict hVm (hu.mono_measure (Measure.restrict_mono hV le_rfl))
    have hGm : MemLp (V.indicator g) (ENNReal.ofReal p) volume :=
      memLp_indicator_of_restrict hVm (hg.mono_measure (Measure.restrict_mono hV le_rfl))
    exact ⟨V.indicator u, hfm, fun y hy => indicator_of_mem (hQV hy) u,
      hfm.locallyIntegrable hp1, V.indicator g, hGm, fun y hy => indicator_of_mem (hQV hy) g,
      hGm.locallyIntegrable hp1,
      HasWeakGrad.indicator fun ψ h1 h2 h3 => hweak ψ h1 h2 (h3.trans hV)⟩
  -- mollifiers with radii `δ / (k + 2) → 0`, `δ = (ρ' - ρ) / 2`
  set δ : ℝ := (ρ' - ρ) / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  let η : ℕ → ContDiffBump (0 : Sp N) := fun k =>
    ⟨δ / (2 * (k + 2)), δ / (k + 2), by positivity,
      div_lt_div_of_pos_left hδ (by positivity) (by linarith)⟩
  have hηr : ∀ k, (η k).rOut < δ := fun k =>
    (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hηt : Tendsto (fun k => (η k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨φ, ψ, hφs, hψc, hconvf, hconvG, hdφ⟩ : ∃ (φ : ℕ → Sp N → Tgt m)
      (ψ : ℕ → Sp N → Mat m N), (∀ k, ContDiff ℝ 1 (φ k)) ∧ (∀ k, Continuous (ψ k)) ∧
      Tendsto (fun k => eLpNorm (φ k - f) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (ψ k - G) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      ∀ k, ∀ w ∈ Q, fderiv ℝ (φ k) w = ψ k w :=
    ⟨fun k => (η k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f,
      fun k => (η k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G,
      fun k => (η k).hasCompactSupport_normed.contDiff_convolution_left _
        (η k).contDiff_normed hfloc,
      fun k => (η k).hasCompactSupport_normed.continuous_convolution_left _
        (η k).continuous_normed hGloc,
      tendsto_eLpNorm_bump_convolution_sub hp hfm hηt,
      tendsto_eLpNorm_bump_convolution_sub hp hGm hηt,
      fun k w hw => fderiv_convolution_eq_convolution_grad_local (φg := (f, G)) hfloc hGloc
        hweakV (η k) (closedBall_subset_cube (by rw [← hδ_def]; exact hηr k) hw)⟩
  have hφc : ∀ k, Continuous (φ k) := fun k => (hφs k).continuous
  -- a subsequence of `φ k` converging a.e. to `f`
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hp0)
    (fun k => (hφc k).aestronglyMeasurable) hfm.1 hconvf).exists_seq_tendsto_ae
  -- the smooth estimate for each mollification
  set K : ℝ≥0∞ := ENNReal.ofReal (ρ ^ p) * (ENNReal.ofReal (2 ^ N) * volume Q) with hK_def
  have hsmooth : ∀ k, ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (‖φ k y - φ k z‖ ^ p) ≤
      K * (eLpNorm G (ENNReal.ofReal p) (volume.restrict Q) +
        eLpNorm (ψ k - G) (ENNReal.ofReal p) volume) ^ p := by
    intro k
    calc ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (‖φ k y - φ k z‖ ^ p)
        ≤ ENNReal.ofReal (ρ ^ p) * (ENNReal.ofReal (2 ^ N) * volume Q *
            ∫⁻ w in Q, ENNReal.ofReal (‖fderiv ℝ (φ k) w‖ ^ p)) :=
          lintegral_lintegral_norm_sub_rpow_le hp (hφs k) hρ x
      _ = K * ∫⁻ w in Q, ENNReal.ofReal (‖ψ k w‖ ^ p) := by
          rw [hK_def, mul_assoc, mul_assoc, mul_assoc]
          congr 3
          exact setLIntegral_congr_fun hQm fun w hw => by rw [hdφ k w hw]
      _ ≤ _ := by
          rw [lintegral_ofReal_norm_rpow_eq hp0]
          gcongr
          exact eLpNorm_restrict_le_add_sub hp1 (hψc k).aestronglyMeasurable hGm.1 Q
  -- pass to the limit
  have hlim : Tendsto (fun i => K * (eLpNorm G (ENNReal.ofReal p) (volume.restrict Q) +
      eLpNorm (ψ (ns i) - G) (ENNReal.ofReal p) volume) ^ p) atTop
      (𝓝 (K * eLpNorm G (ENNReal.ofReal p) (volume.restrict Q) ^ p)) := by
    have hK : K ≠ ⊤ := by
      rw [hK_def]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_cube_ne_top ρ x))
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hK)
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    simpa using tendsto_const_nhds.add (hconvG.comp hns.tendsto_atTop)
  have hB : eLpNorm G (ENNReal.ofReal p) (volume.restrict Q) ^ p =
      ∫⁻ w in Q, ENNReal.ofReal (‖g w‖ ^ p) := by
    rw [← lintegral_ofReal_norm_rpow_eq hp0]
    exact setLIntegral_congr_fun hQm fun w hw => by rw [hGg w hw]
  have hLHS : ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (‖u y - u z‖ ^ p) =
      ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (‖f y - f z‖ ^ p) := by
    refine setLIntegral_congr_fun hQm fun y hy => ?_
    refine setLIntegral_congr_fun hQm fun z hz => ?_
    rw [hfu y hy, hfu z hz]
  calc ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (‖u y - u z‖ ^ p)
      ≤ liminf (fun i => ∫⁻ y in Q, ∫⁻ z in Q,
          ENNReal.ofReal (‖φ (ns i) y - φ (ns i) z‖ ^ p)) atTop := by
        rw [hLHS]
        exact lintegral_lintegral_norm_sub_rpow_le_liminf hp0 (fun i => hφc (ns i))
          (ae_restrict_of_ae hae)
    _ ≤ liminf (fun i => K * (eLpNorm G (ENNReal.ofReal p) (volume.restrict Q) +
          eLpNorm (ψ (ns i) - G) (ENNReal.ofReal p) volume) ^ p) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i => hsmooth (ns i))
    _ = K * eLpNorm G (ENNReal.ofReal p) (volume.restrict Q) ^ p := hlim.liminf_eq
    _ = _ := by rw [hB, hK_def]; ring





theorem lintegral_norm_average_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) {U : Set (Sp N)}
    {u : Sp N → Tgt m} {g : Sp N → Mat m N} (hweak : HasWeakGrad U u g)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict U))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict U)) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρρ' : ρ < ρ') (x : Sp N) (hV : cube ρ' x ⊆ U) :
    ∫⁻ z in cube ρ x, ENNReal.ofReal (‖(⨍ y in cube ρ x, u y) - u z‖ ^ p) ≤
      ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (ρ ^ p) *
        ∫⁻ w in cube ρ x, ENNReal.ofReal (‖g w‖ ^ p) := by
  set Q := cube ρ x with hQ_def
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hQm : MeasurableSet Q := (isOpen_cube ρ x).measurableSet
  have hQ0 : volume Q ≠ 0 := volume_cube_ne_zero' hρ x
  have hQT : volume Q ≠ ⊤ := volume_cube_ne_top ρ x
  have hQU : Q ⊆ U := (SubaddCube.cube_subset_cube hρρ'.le x).trans hV
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQT
  have huQ : MemLp u (ENNReal.ofReal p) (volume.restrict Q) :=
    hu.mono_measure (Measure.restrict_mono hQU le_rfl)
  set ν : Measure (Sp N) := (volume Q)⁻¹ • volume.restrict Q with hν_def
  have hν : IsProbabilityMeasure ν :=
    ⟨by rw [hν_def, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hQ0 hQT]⟩
  have hcT : (volume Q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hQ0
  have hpt : ∀ z, ENNReal.ofReal (‖(⨍ y in Q, u y) - u z‖ ^ p) ≤
      (volume Q)⁻¹ * ∫⁻ y in Q, ENNReal.ofReal (‖u y - u z‖ ^ p) := by
    intro z
    have hmz : MemLp (fun y => u y - u z) (ENNReal.ofReal p) (volume.restrict Q) :=
      huQ.sub (memLp_const _)
    have hi : Integrable (fun y => u y - u z) ν :=
      (hmz.integrable hp1).smul_measure hcT
    have hip : Integrable (fun y => ‖u y - u z‖ ^ p) ν := by
      have := (hmz.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top).smul_measure
        hcT
      simpa [ENNReal.toReal_ofReal hp0.le] using this
    have hJ := norm_rpow_integral_le hp hi hip
    have hav : ∫ y, (u y - u z) ∂ν = (⨍ y in Q, u y) - u z := by
      rw [integral_sub ((huQ.integrable hp1).smul_measure hcT) (integrable_const _),
        integral_const, probReal_univ, one_smul, setAverage_eq']
    rw [hav] at hJ
    calc ENNReal.ofReal (‖(⨍ y in Q, u y) - u z‖ ^ p)
        ≤ ENNReal.ofReal (∫ y, ‖u y - u z‖ ^ p ∂ν) := ENNReal.ofReal_le_ofReal hJ
      _ = ∫⁻ y, ENNReal.ofReal (‖u y - u z‖ ^ p) ∂ν :=
          ofReal_integral_eq_lintegral_ofReal hip (Eventually.of_forall fun y => by positivity)
      _ = _ := by rw [hν_def, lintegral_smul_measure, smul_eq_mul]
  have hdouble := lintegral_lintegral_norm_sub_rpow_le_of_hasWeakGrad hp hweak hu hg hρ.le hρρ' x hV
  calc ∫⁻ z in Q, ENNReal.ofReal (‖(⨍ y in Q, u y) - u z‖ ^ p)
      ≤ ∫⁻ z in Q, (volume Q)⁻¹ * ∫⁻ y in Q, ENNReal.ofReal (‖u y - u z‖ ^ p) :=
        lintegral_mono hpt
    _ = (volume Q)⁻¹ * ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (‖u y - u z‖ ^ p) := by
        rw [lintegral_const_mul' _ _ hcT]
        congr 1
        refine lintegral_congr fun a => lintegral_congr fun b => ?_
        rw [norm_sub_rev]
    _ ≤ (volume Q)⁻¹ * (ENNReal.ofReal (ρ ^ p) * (ENNReal.ofReal (2 ^ N) * volume Q *
          ∫⁻ w in Q, ENNReal.ofReal (‖g w‖ ^ p))) := by gcongr
    _ = _ := by
        rw [show (volume Q)⁻¹ * (ENNReal.ofReal (ρ ^ p) * (ENNReal.ofReal (2 ^ N) * volume Q *
            ∫⁻ w in Q, ENNReal.ofReal (‖g w‖ ^ p))) = ((volume Q)⁻¹ * volume Q) *
            (ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (ρ ^ p) *
              ∫⁻ w in Q, ENNReal.ofReal (‖g w‖ ^ p)) by ring,
          ENNReal.inv_mul_cancel hQ0 hQT, one_mul]

end Soboxmeasures


end BenBelgacemBennequin
