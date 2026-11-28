import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.CubeDifferentiation

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/



















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}


theorem setLIntegral_comp_smul_add (g : Sp N → ℝ≥0∞) {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N)
    {V : Set (Sp N)} (hV : MeasurableSet V) :
    ∫⁻ w in V, g (ρ • w + x) = ENNReal.ofReal |(ρ ^ N)⁻¹| *
      ∫⁻ y, {y | ρ⁻¹ • (y + -x) ∈ V}.indicator g y := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  set B : Set (Sp N) := (ρ⁻¹ • ·) ⁻¹' V
  have hB : MeasurableSet B := (measurable_const_smul ρ⁻¹) hV
  have hBV : (ρ • ·) ⁻¹' B = V := by
    ext z; simp [B, inv_smul_smul₀ hρ0]
  have h1 := setLIntegral_comp_smul hρ0 hB (fun z => g (z + x))
  rw [hBV] at h1
  rw [h1]
  congr 1
  have hS : MeasurableSet ((· + -x) ⁻¹' B) := (measurable_add_const _) hB
  have e : {y | ρ⁻¹ • (y + -x) ∈ V} = (· + -x) ⁻¹' B := rfl
  rw [e, lintegral_indicator hS]
  have hmp := measurePreserving_add_right (volume : Measure (Sp N)) x
  have hemb : MeasurableEmbedding (fun y : Sp N => y + x) :=
    (MeasurableEquiv.addRight x).measurableEmbedding
  have h := hmp.setLIntegral_comp_preimage_emb hemb g ((· + -x) ⁻¹' B)
  have e2 : (fun y => y + x) ⁻¹' ((fun y => y + -x) ⁻¹' B) = B := by
    ext z; simp
  rw [e2] at h
  exact h

end Soboxmeasures



open MeasureTheory Filter Topology Set Function Metric

open scoped ENNReal NNReal Convolution

namespace Soboxmeasures

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]


theorem eLpNorm_bump_convolution_le [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p)
    {g : Sp N → E} (hg : MemLp g (ENNReal.ofReal p) volume) (η : ContDiffBump (0 : Sp N)) :
    eLpNorm (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (ENNReal.ofReal p)
      volume ≤ eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]
  exact ENNReal.rpow_le_rpow (W1p0.convolution_lintegral_norm_rpow_le hp hg η)
    (by positivity)



theorem tendsto_eLpNorm_bump_convolution_sub_of_continuous [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} {c : Sp N → E} (hc : Continuous c) (hcs : HasCompactSupport c)
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : Sp N)}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] c - c)
      p volume) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ y, R < ‖y‖ → c y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR h; rw [mem_closedBall, dist_zero_right] at this; linarith
  set B : Set (Sp N) := closedBall 0 (R + 1)
  have hVB : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  set V : ℝ≥0∞ := volume B ^ p.toReal⁻¹
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hVB
  have hUC := hcs.uniformContinuous_of_continuous hc
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hV hε.ne'
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuous_iff.1 hUC η hη
  filter_upwards [hφ.eventually (gt_mem_nhds (lt_min hδ one_pos))] with i hi
  have hr1 : (φ i).rOut < 1 := lt_of_lt_of_le hi (min_le_right _ _)
  have hrδ : (φ i).rOut < δ := lt_of_lt_of_le hi (min_le_left _ _)
  have hmc : AEStronglyMeasurable c volume := hc.aestronglyMeasurable
  have hsupp : support ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] c - c) ⊆
      B := by
    intro x hx
    by_contra hxB
    rw [mem_closedBall, dist_zero_right, not_le] at hxB
    apply hx
    have hcx : c x = 0 := hzero x (by linarith)
    have h0 := (φ i).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := 0) hmc
      fun y hy => by
        rw [mem_ball, dist_eq_norm] at hy
        have : R < ‖y‖ := by
          have h1 := norm_sub_norm_le x y
          rw [norm_sub_rev] at h1
          linarith
        rw [hzero y this, hcx, dist_self]
    rw [dist_le_zero] at h0
    simp only [Pi.sub_apply, h0, sub_self]
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  refine (eLpNorm_le_of_ae_bound (C := η) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Pi.sub_apply, ← dist_eq_norm]
    exact (φ i).dist_normed_convolution_le hmc fun y hy =>
      (hδU (lt_trans (mem_ball.1 hy) hrδ)).le
  · rw [Measure.restrict_apply_univ, ENNReal.ofReal_coe_nnreal, mul_comm]
    exact hηε.le



theorem tendsto_eLpNorm_bump_convolution_sub [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ}
    (hp : 1 ≤ p) {g : Sp N → E} (hg : MemLp g (ENNReal.ofReal p) volume)
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : Sp N)}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g)
      (ENNReal.ofReal p) volume) l (𝓝 0) := by
  have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  set δ : ℝ≥0∞ := ε / 3
  have hδ : δ ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  obtain ⟨c, hcs, hgc, hcc, hcLp⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le hpT hδ
  have hcpart := (ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_bump_convolution_sub_of_continuous (p := ENNReal.ofReal p) hcc hcs hφ))
    δ (pos_iff_ne_zero.2 hδ)
  filter_upwards [hcpart] with i hi
  set K := fun h : Sp N → E => (φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hgcLp : MemLp (g - c) (ENNReal.ofReal p) volume := hg.sub hcLp
  have hloc : ∀ h : Sp N → E, MemLp h (ENNReal.ofReal p) volume → LocallyIntegrable h volume :=
    fun h hh => hh.locallyIntegrable hp1
  have hex : ∀ h : Sp N → E, MemLp h (ENNReal.ofReal p) volume →
      ConvolutionExists ((φ i).normed volume) h (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    fun h hh => (φ i).hasCompactSupport_normed.convolutionExists_left _
      (φ i).continuous_normed (hloc h hh)
  have hcont : ∀ h : Sp N → E, MemLp h (ENNReal.ofReal p) volume → Continuous (K h) :=
    fun h hh => (φ i).hasCompactSupport_normed.continuous_convolution_left _
      (φ i).continuous_normed (hloc h hh)
  have hsplit : K g = K (g - c) + K c := by
    have := (hex _ hgcLp).distrib_add (hex _ hcLp)
    rwa [sub_add_cancel] at this
  have e : K g - g = K (g - c) + (K c - c) + (c - g) := by
    rw [hsplit]; abel
  rw [e]
  have hm1 := (hcont _ hgcLp).aestronglyMeasurable (μ := volume)
  have hm2 := ((hcont _ hcLp).sub hcc).aestronglyMeasurable (μ := volume)
  have hm3 : AEStronglyMeasurable (c - g) volume := hcc.aestronglyMeasurable.sub hg.1
  calc eLpNorm (K (g - c) + (K c - c) + (c - g)) (ENNReal.ofReal p) volume
      ≤ eLpNorm (K (g - c)) (ENNReal.ofReal p) volume +
          eLpNorm (K c - c) (ENNReal.ofReal p) volume +
          eLpNorm (c - g) (ENNReal.ofReal p) volume := by
        refine (eLpNorm_add_le (hm1.add hm2) hm3 hp1).trans ?_
        gcongr
        exact eLpNorm_add_le hm1 hm2 hp1
    _ ≤ δ + δ + δ := by
        gcongr
        · exact (eLpNorm_bump_convolution_le hp hgcLp _).trans hgc
        · rw [← eLpNorm_neg, neg_sub]; exact hgc
    _ = ε := by
        simp only [δ]
        rw [show ε / 3 + ε / 3 + ε / 3 = 3 * (ε / 3) by ring]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end Soboxmeasures



open MeasureTheory Filter Topology Set Function Metric

open scoped ENNReal NNReal Convolution

namespace Soboxmeasures

variable {N m : ℕ}



theorem HasWeakGrad.bump_test_identity_local {U : Set (Sp N)} {φ : Sp N → Tgt m}
    {g : Sp N → Mat m N} (hweak : HasWeakGrad U φ g)
    (η : ContDiffBump (0 : Sp N)) {x : Sp N} (hball : closedBall x η.rOut ⊆ U) (v : Sp N) :
    ∫ y, fderiv ℝ (η.normed volume) (x - y) v • φ y =
      ∫ y, η.normed volume (x - y) • g y v := by
  let k : Sp N → ℝ := η.normed volume
  let ψ : Sp N → ℝ := fun y => k (x - y)
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := η.contDiff_normed
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    change ContDiff ℝ (⊤ : ℕ∞) (k ∘ fun y : Sp N => x - y)
    exact hk.comp (contDiff_const.sub contDiff_id)
  have hψcs : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x η.rOut)
    intro y hy
    have hy' : ψ y ≠ 0 := by
      simp only [Function.mem_support] at hy
      exact hy
    have hys : k (x - y) ≠ 0 := by simpa only [ψ] using hy'
    have hball : x - y ∈ Metric.ball (0 : Sp N) η.rOut := by
      have : x - y ∈ Function.support k := by
        simpa only [Function.mem_support] using hys
      simpa [k, η.support_normed_eq] using this
    rw [Metric.mem_closedBall, dist_eq_norm_sub']
    simpa [norm_sub_rev] using (Metric.mem_ball.mp hball).le
  have htest : ∀ y, fderiv ℝ ψ y v = -(fderiv ℝ k (x - y) v) := by
    intro y
    have hsub : HasFDerivAt (fun z : Sp N => x - z)
        (-ContinuousLinearMap.id ℝ (Sp N)) y := by
      exact (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hkd : HasFDerivAt k (fderiv ℝ k (x - y)) (x - y) :=
      (hk.differentiable (by simp) (x - y)).hasFDerivAt
    have hc := hkd.comp y hsub
    have := congrArg (fun A : Sp N →L[ℝ] ℝ => A v) hc.fderiv
    change fderiv ℝ (k ∘ fun z : Sp N => x - z) y v = _
    simpa [ContinuousLinearMap.comp_apply] using this
  have hts : tsupport ψ ⊆ U := by
    refine (closure_minimal (fun y hy => ?_) isClosed_closedBall).trans hball
    have hys : k (x - y) ≠ 0 := by simpa only [ψ, Function.mem_support] using hy
    have hball' : x - y ∈ Metric.ball (0 : Sp N) η.rOut := by
      have : x - y ∈ Function.support k := by simpa only [Function.mem_support] using hys
      simpa [k, η.support_normed_eq] using this
    rw [Metric.mem_closedBall, dist_eq_norm_sub']
    simpa [norm_sub_rev] using (Metric.mem_ball.mp hball').le
  have h := hweak ψ hψ hψcs hts v
  rw [show (fun y => fderiv ℝ ψ y v • φ y) =
      fun y => -(fderiv ℝ k (x - y) v • φ y) by
        funext y
        rw [htest y, neg_smul]] at h
  rw [integral_neg] at h
  exact neg_injective h



theorem fderiv_convolution_eq_convolution_grad_local {U : Set (Sp N)}
    {φg : (Sp N → Tgt m) × (Sp N → Mat m N)} (hφloc : LocallyIntegrable φg.1 volume)
    (hgLoc : LocallyIntegrable φg.2 volume) (hweak : HasWeakGrad U φg.1 φg.2)
    (η : ContDiffBump (0 : Sp N)) {z : Sp N} (hball : closedBall z η.rOut ⊆ U) :
    fderiv ℝ (((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φg.1)) z =
      ((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φg.2) z := by
  let k : Sp N → ℝ := η.normed volume
  have hkcd : ContDiff ℝ (1 : ℕ∞) k := by
    exact (η.contDiff_normed (μ := volume) (n := ⊤)).of_le
      (show (↑(1 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
  have hkcs : HasCompactSupport k := η.hasCompactSupport_normed
  have hderiv := hkcs.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hkcd hφloc z
  have hderiv' := hderiv.fderiv
  ext v i
  have htest := HasWeakGrad.bump_test_identity_local hweak η hball v
  let F : Sp N → Tgt m := fun y => fderiv ℝ k y v • φg.1 (z - y)
  have hchange :
      ∫ y, fderiv ℝ k y v • φg.1 (z - y) =
        ∫ y, fderiv ℝ k (z - y) v • φg.1 y := by
    simpa only [F, sub_sub_cancel] using
      (integral_sub_left_eq_self F volume z).symm
  have hvec := hchange.trans htest
  have hdkcs : HasCompactSupport (fderiv ℝ k) := hkcs.fderiv ℝ
  have hdkcont : Continuous (fderiv ℝ k) := hkcd.continuous_fderiv (by norm_num)
  have hdkconv := hdkcs.convolutionExists_left
    (ContinuousLinearMap.precompL (Sp N) (ContinuousLinearMap.lsmul ℝ ℝ)) hdkcont hφloc z
  have hdkInt : Integrable
      (fun y => (ContinuousLinearMap.precompL (Sp N) (ContinuousLinearMap.lsmul ℝ ℝ)
        (fderiv ℝ k y)) (φg.1 (z - y))) volume := hdkconv.integrable
  have hgconv := hkcs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (η.continuous_normed (μ := volume)) hgLoc z
  have hgInt : Integrable (fun y => k y • φg.2 (z - y)) volume := hgconv.integrable
  have hleft :
      (fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φg.1) z) v =
        ∫ y, fderiv ℝ k y v • φg.1 (z - y) := by
    rw [hderiv', MeasureTheory.convolution_def,
      ContinuousLinearMap.integral_apply hdkInt]
    apply integral_congr_ae
    filter_upwards with y
    simp [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply]
  have hright :
      ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φg.2) z) v =
        ∫ y, k (z - y) • φg.2 y v := by
    rw [MeasureTheory.convolution_lsmul, ContinuousLinearMap.integral_apply hgInt]
    simpa only [smul_apply, sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun y => k y • (φg.2 (z - y)) v) volume z).symm
  rw [hleft, hright]
  exact congrArg (fun w : Tgt m => w i) hvec


theorem HasWeakGrad.indicator {U : Set (Sp N)} {f : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hfg : HasWeakGrad U f g) : HasWeakGrad U (U.indicator f) (U.indicator g) := by
  intro ψ hψ hcs hsupp v
  have h := hfg ψ hψ hcs hsupp v
  have e1 : (fun y => fderiv ℝ ψ y v • U.indicator f y) = fun y => fderiv ℝ ψ y v • f y := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
    · have hyt : y ∉ tsupport ψ := fun h => hy (hsupp h)
      rw [(HasFDerivAt.of_notMem_tsupport ℝ hyt).fderiv]
      simp
  have e2 : (fun y => ψ y • U.indicator g y v) = fun y => ψ y • g y v := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
    · have hyt : y ∉ tsupport ψ := fun h => hy (hsupp h)
      rw [image_eq_zero_of_notMem_tsupport hyt]
      simp
  rw [e1, e2, h]


def homothety (x₀ : Sp N) (s : ℝ) (x : Sp N) : Sp N := x₀ + s • (x - x₀)


theorem homothety_eq (x₀ : Sp N) (s : ℝ) (x : Sp N) :
    homothety x₀ s x = s • x + (1 - s) • x₀ := by
  simp only [homothety, smul_sub, sub_smul, one_smul]; abel


theorem setLIntegral_comp_homothety (F : Sp N → ℝ≥0∞) {s : ℝ} (hs : 0 < s) (x₀ : Sp N)
    {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) :
    ∫⁻ z in homothety x₀ s ⁻¹' Ω, F (homothety x₀ s z) =
      ENNReal.ofReal |(s ^ N)⁻¹| * ∫⁻ y in Ω, F y := by
  have hm : Measurable (homothety (N := N) x₀ s) := by
    unfold homothety; fun_prop
  simp_rw [homothety_eq]
  have hpre : homothety x₀ s ⁻¹' Ω = (fun z : Sp N => s • z + (1 - s) • x₀) ⁻¹' Ω := by
    ext z; simp [homothety_eq]
  rw [hpre, setLIntegral_comp_smul_add F hs _ (by
    exact (show Measurable fun z : Sp N => s • z + (1 - s) • x₀ by fun_prop) hΩ),
    ← lintegral_indicator hΩ]
  have hset : {y : Sp N | s⁻¹ • (y + -((1 - s) • x₀)) ∈
      (fun z : Sp N => s • z + (1 - s) • x₀) ⁻¹' Ω} = Ω := by
    ext y
    change s • (s⁻¹ • (y + -((1 - s) • x₀))) + (1 - s) • x₀ ∈ Ω ↔ y ∈ Ω
    rw [smul_inv_smul₀ hs.ne', neg_add_cancel_right]
  rw [hset]












end Soboxmeasures


end BenBelgacemBennequin
