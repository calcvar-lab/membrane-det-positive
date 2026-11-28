import BenBelgacemBennequin.GEStatement
import BenBelgacemBennequin.SobolevBridge
import Homogenization
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import BenBelgacemBennequin.Scaling

/-!
# Smooth `Lᵖ` approximation for the two Sobolev fields

This file records the first analytic reduction for the Gromov--Eliashberg
density theorem.  Mathlib's compactly supported smooth approximation theorem
applies to the function and weak-gradient fields separately.  The substantially
stronger domain theorem, which must approximate the function by smooth maps
whose derivatives approximate the weak gradient, is not asserted here.
-/

namespace BenBelgacemBennequin

open MeasureTheory Homogenization Filter Topology
open scoped ENNReal NNReal Convolution

noncomputable section

/-- Translation is strongly continuous on `Lᵖ(ℝ²)`: shifting an ambient
`Lᵖ` field by a vector tending to zero changes it by an amount tending to zero
in the `Lᵖ` norm. This is the convergence input for the localized inward
translations in the segment-property argument. -/
theorem tendsto_eLpNorm_translate_sub {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {F : Type*}
    [NormedAddCommGroup F] {g : Sp 2 → F}
    (hg : MemLp g p volume) :
    Tendsto (fun a : Sp 2 => eLpNorm (fun x => g (x + a) - g x) p volume)
      (𝓝 0) (𝓝 0) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  letI : Fact (p ≠ ⊤) := ⟨hpTop⟩
  let f : Lp F p volume := hg.toLp g
  have hact : Continuous (fun a : Sp 2 => DomAddAct.mk a +ᵥ f) := by
    exact continuous_vadd.comp (DomAddAct.continuous_mk.prodMk continuous_const)
  have hpair : Continuous (fun a : Sp 2 => (DomAddAct.mk a +ᵥ f, f)) :=
    hact.prodMk (continuous_const : Continuous (fun _ : Sp 2 => f))
  have hdist : Tendsto (fun a : Sp 2 => edist (DomAddAct.mk a +ᵥ f) f)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : Sp 2 => edist (DomAddAct.mk a +ᵥ f) f) :=
      continuous_edist.comp hpair
    have hct := hc.tendsto (0 : Sp 2)
    simpa using hct
  have heq (a : Sp 2) :
      eLpNorm (fun x => g (x + a) - g x) p volume =
        edist (DomAddAct.mk a +ᵥ f) f := by
    rw [show (fun x => g (x + a) - g x) =
        (fun x => g (a + x) - g x) by
          funext x
          rw [add_comm x a]]
    rw [DomAddAct.mk_vadd_toLp a hg, Lp.edist_toLp_toLp]
    rfl
  simpa [heq] using hdist

/-- A pointwise bounded scalar weight multiplies the `Lᵖ` error by at most its
uniform bound. This is the quantitative estimate needed for the derivatives
of the fixed partition functions in the segment-property localization. -/
theorem eLpNorm_smul_le_of_norm_bound {p : ℝ≥0∞} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Sp 2 → ℝ} {g : Sp 2 → F} {C : ℝ}
    (hw : ∀ x, ‖w x‖ ≤ ‖C‖) :
    eLpNorm (fun x => w x • g x) p volume ≤ ‖C‖ₑ * eLpNorm g p volume := by
  calc
    eLpNorm (fun x => w x • g x) p volume ≤
        eLpNorm (fun x => C • g x) p volume := by
      apply eLpNorm_mono
      intro x
      rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)
    _ = ‖C‖ₑ * eLpNorm g p volume := eLpNorm_const_smul C g p volume

/-- A continuous compactly supported field on the Euclidean plane is bounded.
We use this for the derivatives of the finite partition weights. -/
theorem exists_uniform_norm_bound_of_continuous_compact_support
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (hcompact : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  have hK : IsCompact (tsupport f) := hcompact
  let fnorm : E → ℝ := fun x => ‖f x‖
  have hbdd : BddAbove (fnorm '' tsupport f) :=
    hK.bddAbove_image (f := fnorm) (by simpa [fnorm] using hf.norm.continuousOn)
  obtain ⟨C, hC⟩ := bddAbove_def.mp hbdd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- Derivatives of smooth compactly supported scalar weights are uniformly
bounded, with a bound obtained from compactness of their support. -/
theorem exists_uniform_fderiv_bound_of_smooth_compact_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  apply exists_uniform_norm_bound_of_continuous_compact_support
  · exact hf.continuous_fderiv (𝕜 := ℝ)
      (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  · exact hcompact.fderiv (𝕜 := ℝ)

/-- The `Lᵖ` norm of a finite sum of weighted fields is bounded by the sum of
the `Lᵖ` norms of its weighted terms. -/
theorem eLpNorm_finset_weighted_sum_le {ι : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (w : ι → Sp 2 → ℝ) (g : ι → Sp 2 → F)
    (hweighted : ∀ i ∈ s,
      AEStronglyMeasurable (fun x => w i x • g i x) volume) :
    eLpNorm (fun x => ∑ i ∈ s, w i x • g i x) p volume ≤
      ∑ i ∈ s, eLpNorm (fun x => w i x • g i x) p volume := by
  calc
    eLpNorm (fun x => ∑ i ∈ s, w i x • g i x) p volume =
        eLpNorm (∑ i ∈ s, fun x => w i x • g i x) p volume := by
      congr 1
      funext x
      simp
    _ ≤ ∑ i ∈ s, eLpNorm (fun x => w i x • g i x) p volume :=
      eLpNorm_sum_le hweighted Fact.out

/-- The sum of two `Lᵖ` errors tends to zero when each error does. This is the
triangle-inequality step used to combine the translated weak-gradient error
with the derivative-of-partition correction. -/
theorem tendsto_eLpNorm_add_of_tendsto_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Type*} [NormedAddCommGroup F]
    {ι : Type*} {l : Filter ι} {f g : ι → α → F}
    (hfmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hgmeas : ∀ i, AEStronglyMeasurable (g i) μ)
    (hf : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0))
    (hg : Tendsto (fun i => eLpNorm (g i) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i + g i) p μ) l (𝓝 0) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  have hfsmall := (ENNReal.tendsto_nhds_zero.mp hf) (ε / 2) hε2
  have hgsmall := (ENNReal.tendsto_nhds_zero.mp hg) (ε / 2) hε2
  filter_upwards [hfsmall, hgsmall] with i hfi hgi
  calc
    eLpNorm (f i + g i) p μ ≤ eLpNorm (f i) p μ + eLpNorm (g i) p μ :=
      eLpNorm_add_le (hfmeas i) (hgmeas i) hp
    _ ≤ ε / 2 + ε / 2 := add_le_add hfi hgi
    _ = ε := ENNReal.add_halves ε

/-- The triangle estimate only needs strong measurability on a set of
parameters belonging to the filter. This version is useful for inward
translations: their support argument applies for small positive translation
times, which is exactly the neighborhood filter used for convergence. -/
theorem tendsto_eLpNorm_add_of_tendsto_zero_eventually_meas
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {F : Type*} [NormedAddCommGroup F] {ι : Type*}
    {l : Filter ι} {f g : ι → α → F}
    (hfmeas : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hgmeas : ∀ᶠ i in l, AEStronglyMeasurable (g i) μ)
    (hf : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0))
    (hg : Tendsto (fun i => eLpNorm (g i) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i + g i) p μ) l (𝓝 0) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  have hfsmall := (ENNReal.tendsto_nhds_zero.mp hf) (ε / 2) hε2
  have hgsmall := (ENNReal.tendsto_nhds_zero.mp hg) (ε / 2) hε2
  filter_upwards [hfsmall, hgsmall, hfmeas, hgmeas] with i hfi hgi hfm hgm
  calc
    eLpNorm (f i + g i) p μ ≤ eLpNorm (f i) p μ + eLpNorm (g i) p μ :=
      eLpNorm_add_le hfm hgm hp
    _ ≤ ε / 2 + ε / 2 := add_le_add hfi hgi
    _ = ε := ENNReal.add_halves ε

/-- If the sum of a finite family of covectors is zero, then applying those
covectors to differences is unchanged by subtracting a common vector inside
each term. -/
theorem sum_covector_smulRight_sub_of_sum_eq_zero
    {ι V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (A : ι → V →L[ℝ] ℝ) (v : ι → F) (u : F)
    (hA : ∑ i ∈ s, A i = 0) :
    ∑ i ∈ s, (A i).smulRight (v i - u) =
      ∑ i ∈ s, (A i).smulRight (v i) := by
  ext x
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hx : ∑ i ∈ s, A i x = 0 := by
    have h := congrArg (fun L : V →L[ℝ] ℝ => L x) hA
    simpa using h
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hx]
  simp

/-- Pointwise gradient-error decomposition for a finite partition. The
partition derivatives sum to zero, so their action on the translated values
is exactly the correction acting on translated-minus-original values. -/
theorem partition_gradient_error_decomposition
    {ι α V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    (w : ι → α → ℝ) (D : ι → α → V →L[ℝ] ℝ)
    (f : ι → α → F) (g : ι → α → V →L[ℝ] F)
    (u : α → F) (v : α → V →L[ℝ] F)
    (hD : ∀ x, ∑ i ∈ s, D i x = 0) :
    ∀ x, (∑ i ∈ s, w i x • g i x) +
        (∑ i ∈ s, (D i x).smulRight (f i x)) - v x =
      (∑ i ∈ s, w i x • g i x - v x) +
        ∑ i ∈ s, (D i x).smulRight (f i x - u x) := by
  intro x
  have hcor := sum_covector_smulRight_sub_of_sum_eq_zero s
    (fun i => D i x) (fun i => f i x) (u x) (hD x)
  rw [hcor]
  abel

/-- Combining the finite-element gradient error with the partition-derivative
correction preserves convergence in `Lᵖ`. This is the norm-convergence form of
`partition_gradient_error_decomposition`. -/
theorem tendsto_eLpNorm_partition_gradient_error
    {ι α V F : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι)
    (w : ι → α → ℝ) (D : ι → α → V →L[ℝ] ℝ)
    {κ : Type*} (l : Filter κ)
    (f : ι → κ → α → F) (g : ι → κ → α → V →L[ℝ] F)
    (u : α → F) (v : α → V →L[ℝ] F)
    (hD : ∀ x, ∑ i ∈ s, D i x = 0)
    (hbase : Tendsto (fun t => eLpNorm
      (fun x => (∑ i ∈ s, w i x • g i t x) - v x) p μ) l (𝓝 0))
    (hcorr : Tendsto (fun t => eLpNorm
      (fun x => ∑ i ∈ s, (D i x).smulRight (f i t x - u x)) p μ) l (𝓝 0))
    (hbaseMeas : ∀ t, AEStronglyMeasurable
      (fun x => (∑ i ∈ s, w i x • g i t x) - v x) μ)
    (hcorrMeas : ∀ t, AEStronglyMeasurable
      (fun x => ∑ i ∈ s, (D i x).smulRight (f i t x - u x)) μ) :
    Tendsto (fun t => eLpNorm (fun x =>
      (∑ i ∈ s, w i x • g i t x) +
        (∑ i ∈ s, (D i x).smulRight (f i t x)) - v x) p μ) l (𝓝 0) := by
  have hsum := tendsto_eLpNorm_add_of_tendsto_zero hp hbaseMeas hcorrMeas hbase hcorr
  apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsum
  filter_upwards [] with t
  apply eLpNorm_congr_ae
  filter_upwards [] with x
  exact (partition_gradient_error_decomposition s w D (fun i y => f i t y)
    (fun i y => g i t y) u v hD x).symm

/-- Eventual-measurability variant of the partition gradient estimate. -/
theorem tendsto_eLpNorm_partition_gradient_error_eventually_meas
    {ι α V F : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι)
    (w : ι → α → ℝ) (D : ι → α → V →L[ℝ] ℝ)
    {κ : Type*} (l : Filter κ)
    (f : ι → κ → α → F) (g : ι → κ → α → V →L[ℝ] F)
    (u : α → F) (v : α → V →L[ℝ] F)
    (hD : ∀ᵐ x ∂μ, ∑ i ∈ s, D i x = 0)
    (hbase : Tendsto (fun t => eLpNorm
      (fun x => (∑ i ∈ s, w i x • g i t x) - v x) p μ) l (𝓝 0))
    (hcorr : Tendsto (fun t => eLpNorm
      (fun x => ∑ i ∈ s, (D i x).smulRight (f i t x - u x)) p μ) l (𝓝 0))
    (hbaseMeas : ∀ᶠ t in l, AEStronglyMeasurable
      (fun x => (∑ i ∈ s, w i x • g i t x) - v x) μ)
    (hcorrMeas : ∀ᶠ t in l, AEStronglyMeasurable
      (fun x => ∑ i ∈ s, (D i x).smulRight (f i t x - u x)) μ) :
    Tendsto (fun t => eLpNorm (fun x =>
      (∑ i ∈ s, w i x • g i t x) +
        (∑ i ∈ s, (D i x).smulRight (f i t x)) - v x) p μ) l (𝓝 0) := by
  have hsum := tendsto_eLpNorm_add_of_tendsto_zero_eventually_meas hp
    hbaseMeas hcorrMeas hbase hcorr
  apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsum
  filter_upwards [] with t
  apply eLpNorm_congr_ae
  filter_upwards [hD] with x hxD
  have hcor := sum_covector_smulRight_sub_of_sum_eq_zero s
    (fun i => D i x) (fun i => f i t x) (u x) hxD
  simp only [Pi.add_apply]
  rw [hcor]
  abel

/-- A fixed scalar cutoff bounded by one preserves the strong continuity of
translations in `Lᵖ`. This estimate applies separately to the value and weak
gradient fields in the segment-property localization. -/
theorem tendsto_eLpNorm_cutoff_translate_sub {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Sp 2 → F}
    (hg : MemLp g p volume) (w : Sp 2 → ℝ)
    (hw : ∀ x, |w x| ≤ 1) :
    Tendsto (fun a : Sp 2 =>
      eLpNorm (fun x => w x • (g (x + a) - g x)) p volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hbase := (ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_translate_sub hp hpTop hg)) ε hε
  filter_upwards [hbase] with a ha
  exact (eLpNorm_mono fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw x)).trans ha

/-- A fixed cutoff supported where the translated point stays inside `Ω`
inherits strong translation continuity from the zero extension of a restricted
`Lᵖ` field. This is the inward-translation estimate for one partition piece. -/
theorem tendsto_eLpNorm_restricted_cutoff_translate_sub {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set (Sp 2)}
    (hΩ : MeasurableSet Ω) {g : Sp 2 → F}
    (hg : MemLp g p (volume.restrict Ω)) (w : Sp 2 → ℝ)
    (hw : ∀ x, |w x| ≤ 1) {α : Type*} {l : Filter α}
    {a : α → Sp 2} (ha : Tendsto a l (𝓝 0))
    (hsupport : ∀ᶠ i in l, ∀ x ∈ Ω, w x ≠ 0 → x + a i ∈ Ω) :
    Tendsto (fun i => eLpNorm
      (fun x => w x • (g (x + a i) - g x)) p (volume.restrict Ω)) l (𝓝 0) := by
  let G : Sp 2 → F := Ω.indicator g
  have hG : MemLp G p volume := (MeasureTheory.memLp_indicator_iff_restrict hΩ).2 hg
  have hbase := (tendsto_eLpNorm_cutoff_translate_sub hp hpTop hG w hw).comp ha
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hbase' := (ENNReal.tendsto_nhds_zero.mp hbase) ε hε
  filter_upwards [hbase', hsupport] with i hi his
  have heq : (fun x => w x • (g (x + a i) - g x)) =ᵐ[volume.restrict Ω]
      (fun x => w x • (G (x + a i) - G x)) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
    by_cases hwx : w x = 0
    · simp [hwx]
    · have hxi : x + a i ∈ Ω := his x hx hwx
      simp [G, hx, hxi]
  calc
    eLpNorm (fun x => w x • (g (x + a i) - g x)) p (volume.restrict Ω) =
        eLpNorm (fun x => w x • (G (x + a i) - G x)) p (volume.restrict Ω) :=
      eLpNorm_congr_ae heq
    _ ≤ eLpNorm (fun x => w x • (G (x + a i) - G x)) p volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ε := hi

/-- Restricting a translated Sobolev field to the preimage of its domain
preserves `Lᵖ` membership. The proof uses the zero extension and translation
invariance of Lebesgue measure, so no global measurability of the original
representative is needed. -/
theorem memLp_translate_restrict_preimage {p : ℝ≥0∞} {Ω : Set (Sp 2)}
    (hΩ : MeasurableSet Ω) {F : Type*} [NormedAddCommGroup F]
    {g : Sp 2 → F} (hg : MemLp g p (volume.restrict Ω)) (a : Sp 2) :
    MemLp (fun x => g (x + a)) p
      (volume.restrict ((fun x : Sp 2 => x + a) ⁻¹' Ω)) := by
  let G : Sp 2 → F := Ω.indicator g
  have hG : MemLp G p volume := (MeasureTheory.memLp_indicator_iff_restrict hΩ).2 hg
  have hshift : MemLp (fun x => G (x + a)) p volume :=
    hG.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume a)
  let V : Set (Sp 2) := (fun x : Sp 2 => x + a) ⁻¹' Ω
  have hV : MeasurableSet V :=
    hΩ.preimage (continuous_id.add continuous_const).measurable
  have heq : (fun x => G (x + a)) =ᵐ[volume.restrict V]
      (fun x => g (x + a)) := by
    apply (MeasureTheory.ae_restrict_iff' hV).2
    filter_upwards [] with x hx
    change x + a ∈ Ω at hx
    simp [G, hx]
  have hshiftV := hshift.restrict V
  exact (MeasureTheory.memLp_congr_ae heq).mp hshiftV

/-- Multiplication by a measurable weight supported in an open set turns a
field known to be measurable only on that open set into a measurable field on
any measurable domain. This is used for the translated gradient terms. -/
theorem aestronglyMeasurable_smul_of_memLp_restrict
    {p : ℝ≥0∞} {Ω V : Set (Sp 2)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hΩ : MeasurableSet Ω)
    (hV : MeasurableSet V) {g : Sp 2 → F}
    (hg : MemLp g p (volume.restrict V)) {w : Sp 2 → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hsupp : ∀ x ∈ Ω, w x ≠ 0 → x ∈ V) :
    AEStronglyMeasurable (fun x => w x • g x) (volume.restrict Ω) := by
  let G : Sp 2 → F := V.indicator g
  have hG : MemLp G p volume :=
    (MeasureTheory.memLp_indicator_iff_restrict hV).2 hg
  have hprod : AEStronglyMeasurable (fun x => w x • G x) volume := hw.smul hG.1
  have heq : (fun x => w x • g x) =ᵐ[volume.restrict Ω]
      (fun x => w x • G x) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
    by_cases hwx : w x = 0
    · simp [hwx]
    · have hxV := hsupp x hx hwx
      simp [G, hxV]
  exact hprod.restrict.congr heq.symm

/-- A measurable covector field with support in the translated domain acts on a
Sobolev field defined there and gives a measurable `smulRight` correction on
Ω. -/
theorem aestronglyMeasurable_smulRight_of_memLp_restrict
    {p : ℝ≥0∞} {Ω V : Set (Sp 2)} (hΩ : MeasurableSet Ω)
    (hV : MeasurableSet V) {g : Sp 2 → Tgt 3}
    (hg : MemLp g p (volume.restrict V))
    {D : Sp 2 → Sp 2 →L[ℝ] ℝ}
    (hD : AEStronglyMeasurable D volume)
    (hsupp : ∀ x ∈ Ω, x ∉ V → D x = 0) :
    AEStronglyMeasurable (fun x => (D x).smulRight (g x))
      (volume.restrict Ω) := by
  let G : Sp 2 → Tgt 3 := V.indicator g
  have hG : MemLp G p volume :=
    (MeasureTheory.memLp_indicator_iff_restrict hV).2 hg
  have hprod : AEStronglyMeasurable
      (fun x => (D x).smulRight (G x)) volume := by
    exact (ContinuousLinearMap.smulRightL ℝ (Sp 2) (Tgt 3)).continuous₂
      |>.comp_aestronglyMeasurable₂ hD hG.1
  have heq : (fun x => (D x).smulRight (g x)) =ᵐ[volume.restrict Ω]
      (fun x => (D x).smulRight (G x)) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
    by_cases hxV : x ∈ V
    · simp [G, hxV]
    · rw [hsupp x hx hxV]
      simp
  exact hprod.restrict.congr heq.symm

/-- A uniformly bounded continuous family of linear maps preserves the
one-sided translation convergence. This estimate controls the differentiated
partition weights, viewed as linear operators applied to the value error. -/
theorem tendsto_eLpNorm_bounded_operator_translate_sub {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {Ω : Set (Sp 2)}
    (hΩ : MeasurableSet Ω) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Sp 2 → F} (hg : MemLp g p (volume.restrict Ω))
    (T : Sp 2 → F →L[ℝ] G) (hT : Continuous T) {C : ℝ} (hC : 0 < C)
    (hTbound : ∀ x, ‖T x‖ ≤ C) {d : Sp 2}
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Ω, T x ≠ 0 → x + t • d ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => T x (g (x + t • d) - g x)) p (volume.restrict Ω))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let χ : Sp 2 → ℝ := fun x => ‖T x‖ / C
  have hχcont : Continuous χ := by
    exact (continuous_norm.comp hT).div_const C
  have hχbound : ∀ x, |χ x| ≤ 1 := by
    intro x
    change |‖T x‖ / C| ≤ 1
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hC.le)]
    exact (div_le_one hC).2 (hTbound x)
  have hχsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Ω, χ x ≠ 0 → x + t • d ∈ Ω := by
    filter_upwards [hsupport] with t ht x hx hχx
    apply ht x hx
    intro hzero
    apply hχx
    simp [χ, hzero]
  have hmap : Tendsto (fun t : ℝ => t • d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
    have ht := hc.tendsto 0
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hbase := tendsto_eLpNorm_restricted_cutoff_translate_sub hp hpTop
    hΩ hg χ hχbound hmap hχsupport
  have hle (t : ℝ) : eLpNorm
      (fun x => T x (g (x + t • d) - g x)) p (volume.restrict Ω) ≤
        ‖C‖ₑ * eLpNorm
          (fun x => χ x • (g (x + t • d) - g x)) p (volume.restrict Ω) := by
    rw [← eLpNorm_norm]
    calc
      eLpNorm (fun x => ‖T x (g (x + t • d) - g x)‖) p
          (volume.restrict Ω) ≤
        eLpNorm (fun x => C * ‖χ x • (g (x + t • d) - g x)‖) p
          (volume.restrict Ω) := by
            apply eLpNorm_mono
            intro x
            have hnonneg₁ : 0 ≤ ‖T x (g (x + t • d) - g x)‖ := norm_nonneg _
            have hnonneg₂ : 0 ≤ C * ‖χ x • (g (x + t • d) - g x)‖ :=
              mul_nonneg hC.le (norm_nonneg _)
            rw [Real.norm_eq_abs, abs_of_nonneg hnonneg₁,
              Real.norm_eq_abs, abs_of_nonneg hnonneg₂]
            calc
              ‖T x (g (x + t • d) - g x)‖ ≤
                  ‖T x‖ * ‖g (x + t • d) - g x‖ := (T x).le_opNorm _
              _ = C * ‖χ x • (g (x + t • d) - g x)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
                  (div_nonneg (norm_nonneg _) hC.le)]
                field_simp
      _ = ‖C‖ₑ * eLpNorm
          (fun x => χ x • (g (x + t • d) - g x)) p (volume.restrict Ω) := by
            rw [show (fun x => C * ‖χ x • (g (x + t • d) - g x)‖) =
                C • (fun x => ‖χ x • (g (x + t • d) - g x)‖) by
                  funext x
                  simp]
            rw [eLpNorm_const_smul, eLpNorm_norm]
  have hmul : Tendsto (fun t : ℝ => ‖C‖ₑ * eLpNorm
      (fun x => χ x • (g (x + t • d) - g x)) p (volume.restrict Ω))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hfinite : ‖C‖ₑ ≠ ∞ := by simp
    simpa using (ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hbase (Or.inr hfinite))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hev := (ENNReal.tendsto_nhds_zero.mp hmul) ε hε
  filter_upwards [hev] with t ht
  exact (hle t).trans ht

/-- A finite sum of differentiated-weight corrections converges to zero in
`Lᵖ`. Each summand may use its own inward direction; compact support guarantees
that its translated value is only sampled inside the domain where its operator
is nonzero. -/
theorem tendsto_eLpNorm_finite_bounded_operator_translation_sub
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {Ω : Set (Sp 2)}
    (hΩ : MeasurableSet Ω) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Sp 2 → F} (hg : MemLp g p (volume.restrict Ω))
    {ι : Type*} (s : Finset ι) (T : ι → Sp 2 → F →L[ℝ] G)
    (hT : ∀ i ∈ s, Continuous (T i)) (C : ι → ℝ)
    (hC : ∀ i ∈ s, 0 < C i)
    (hTbound : ∀ i ∈ s, ∀ x, ‖T i x‖ ≤ C i)
    (d : ι → Sp 2)
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ i ∈ s,
      T i x ≠ 0 → x + t • d i ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => ∑ i ∈ s, T i x (g (x + t • d i) - g x)) p
      (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let G₀ : Sp 2 → F := Ω.indicator g
  have hG₀ : MemLp G₀ p volume := (MeasureTheory.memLp_indicator_iff_restrict hΩ).2 hg
  have hG₀univ : MemLp G₀ p (volume.restrict Set.univ) := by
    simpa using hG₀
  have hterms : ∀ i ∈ s, Tendsto
      (fun t : ℝ => eLpNorm
        (fun x => T i x (G₀ (x + t • d i) - G₀ x)) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro i hi
    have hsup : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∀ x ∈ Set.univ, (T i x) ≠ 0 → x + t • d i ∈ Set.univ := by
      filter_upwards [] with t
      intro x hx hTx
      exact Set.mem_univ _
    have h := tendsto_eLpNorm_bounded_operator_translate_sub hp hpTop
      MeasurableSet.univ hG₀univ (T i) (hT i hi) (C := C i) (hC i hi)
      (hTbound i hi) (d := d i) hsup
    simpa using h
  have hsumNorm : Tendsto
      (fun t : ℝ => ∑ i ∈ s, eLpNorm
        (fun x => T i x (G₀ (x + t • d i) - G₀ x)) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_finset_sum s hterms
    simpa using h
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hsmall := (ENNReal.tendsto_nhds_zero.mp hsumNorm) ε hε
  filter_upwards [hsmall, hsupport] with t ht hst
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hshift : ∀ i ∈ s, AEStronglyMeasurable
      (fun x => G₀ (x + t • d i) - G₀ x) volume := by
    intro i hi
    have hpres : MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : Sp 2 => x + t • d i) volume volume :=
      (MeasureTheory.measurePreserving_add_right volume (t • d i)).quasiMeasurePreserving
    exact (hG₀.1.comp_quasiMeasurePreserving hpres).sub hG₀.1
  let eval : (F →L[ℝ] G) →L[ℝ] F →L[ℝ] G :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ G)
  have hmeas : ∀ i ∈ s, AEStronglyMeasurable
      (fun x => T i x (G₀ (x + t • d i) - G₀ x)) volume := by
    intro i hi
    exact (eval.aestronglyMeasurable_comp₂
      (hT i hi).aestronglyMeasurable (hshift i hi))
  have heq : (fun x => ∑ i ∈ s, T i x (g (x + t • d i) - g x)) =ᵐ[
      volume.restrict Ω] (fun x => ∑ i ∈ s,
        T i x (G₀ (x + t • d i) - G₀ x)) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hTi : T i x = 0
    · simp [hTi]
    · have hxi : x + t • d i ∈ Ω := hst x hx i hi hTi
      simp [G₀, hx, hxi]
  calc
    eLpNorm (fun x => ∑ i ∈ s, T i x (g (x + t • d i) - g x)) p
        (volume.restrict Ω) = eLpNorm (fun x => ∑ i ∈ s,
          T i x (G₀ (x + t • d i) - G₀ x)) p (volume.restrict Ω) :=
      eLpNorm_congr_ae heq
    _ ≤ eLpNorm (fun x => ∑ i ∈ s,
          T i x (G₀ (x + t • d i) - G₀ x)) p volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ∑ i ∈ s, eLpNorm (fun x =>
          T i x (G₀ (x + t • d i) - G₀ x)) p volume := by
      calc
        eLpNorm (fun x => ∑ i ∈ s,
            T i x (G₀ (x + t • d i) - G₀ x)) p volume =
            eLpNorm (fun x => ∑ i ∈ s, (1 : ℝ) •
              T i x (G₀ (x + t • d i) - G₀ x)) p volume := by
                congr 1
                funext x
                simp
        _ ≤ ∑ i ∈ s, eLpNorm (fun x => (1 : ℝ) •
              T i x (G₀ (x + t • d i) - G₀ x)) p volume :=
            eLpNorm_finset_weighted_sum_le s (fun _ _ => (1 : ℝ))
              (fun i x => T i x (G₀ (x + t • d i) - G₀ x)) (by
                intro i hi
                simpa using (hmeas i hi))
        _ = ∑ i ∈ s, eLpNorm (fun x =>
              T i x (G₀ (x + t • d i) - G₀ x)) p volume := by simp
    _ ≤ ε := ht

/-- The partition-derivative correction associated with a finite smooth
partition tends to zero in `Lᵖ`.  The derivative of each weight is supported
inside the same patch as the weight, so its corresponding inward direction is
valid wherever that correction is nonzero. -/
theorem tendsto_eLpNorm_segment_partition_derivative_correction
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) (u : W1p 2 3 p Ω)
    {U : {x // x ∈ closure Ω} → Set (Sp 2)}
    {d : {x // x ∈ closure Ω} → Sp 2}
    {J : Finset (toSp2.symm '' closure Ω)}
    (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
    (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ)
    (hmove : ∀ i, ∀ z ∈ closure Ω, z ∈ U i → ∀ t : ℝ,
      0 < t → t < 1 → z + t • d i ∈ Ω)
    (hw : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (w j))
    (hts : ∀ j, tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j))
    (B : {x : toSp2.symm '' closure Ω // x ∈ J} → ℝ)
    (hB : ∀ j x, ‖fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x‖ ≤ B j) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => ∑ j ∈ J.attach,
        (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
          (u.toFun (x + t • d (idx j)) - u.toFun x)) p
      (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let T : {x : toSp2.symm '' closure Ω // x ∈ J} →
      Sp 2 → Tgt 3 →L[ℝ] Mat 3 2 := fun j x =>
        ContinuousLinearMap.smulRightL ℝ (Sp 2) (Tgt 3)
          (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x)
  let C : {x : toSp2.symm '' closure Ω // x ∈ J} → ℝ := fun j => B j + 1
  have hTcont : ∀ j, Continuous (T j) := by
    intro j
    exact (ContinuousLinearMap.smulRightL ℝ (Sp 2) (Tgt 3)).continuous.comp
      (((hw j).comp toSp2.symm.contDiff).continuous_fderiv
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
  have hCpos : ∀ j, 0 < C j := by
    intro j
    dsimp [C]
    linarith [hB j 0, norm_nonneg
      (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) (0 : Sp 2))]
  have hTbound : ∀ j x, ‖T j x‖ ≤ C j := by
    intro j x
    change ‖ContinuousLinearMap.smulRightL ℝ (Sp 2) (Tgt 3)
      (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x)‖ ≤ B j + 1
    rw [ContinuousLinearMap.norm_smulRightL]
    linarith [hB j x]
  have hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Ω, ∀ j ∈ J.attach, T j x ≠ 0 →
        x + t • d (idx j) ∈ Ω := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with t ht1 ht0 x hx j hj hTne
    have hderiv : fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x ≠ 0 := by
      intro hzero
      apply hTne
      simp [T, hzero]
    have hxderiv : x ∈ Function.support
        (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y))) :=
      Function.mem_support.mpr hderiv
    have hxw : toSp2.symm x ∈ tsupport (w j) := by
      have hcomp := tsupport_comp_eq_preimage (w j) toSp2.symm.toHomeomorph
      have hx' : x ∈ tsupport (w j ∘ toSp2.symm.toHomeomorph) :=
        support_fderiv_subset ℝ hxderiv
      have hx'' : x ∈ toSp2.symm.toHomeomorph ⁻¹' tsupport (w j) := by
        rw [← hcomp]
        exact hx'
      exact hx''
    have hxU : x ∈ U (idx j) := by
      have h := hts j hxw
      simpa using h
    exact hmove (idx j) x (subset_closure hx) hxU t ht0 ht1
  have hconv := tendsto_eLpNorm_finite_bounded_operator_translation_sub
    hp hpTop hΩ.measurableSet u.memLp J.attach T (fun j hj => hTcont j)
    C (fun j hj => hCpos j) (fun j hj x => hTbound j x)
    (fun j => d (idx j)) hsupport
  apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hconv
  filter_upwards [] with t
  apply eLpNorm_congr_ae
  filter_upwards [] with x
  apply Finset.sum_congr rfl
  intro j hj
  rfl

/-- The preceding correction estimate applies directly to the finite smooth
partition supplied by the segment property; the required global derivative
bounds follow from compact support of its weights. -/
theorem tendsto_eLpNorm_segment_partition_derivative_correction_of_data
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) (u : W1p 2 3 p Ω)
    {U : {x // x ∈ closure Ω} → Set (Sp 2)}
    {d : {x // x ∈ closure Ω} → Sp 2}
    {J : Finset (toSp2.symm '' closure Ω)}
    (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
    (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ)
    (hmove : ∀ i, ∀ z ∈ closure Ω, z ∈ U i → ∀ t : ℝ,
      0 < t → t < 1 → z + t • d i ∈ Ω)
    (hpw : ∀ j, HasCompactSupport (w j) ∧ ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
      tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j)) :
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => ∑ j ∈ J.attach,
          (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
            (u.toFun (x + t • d (idx j)) - u.toFun x)) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let B : {x : toSp2.symm '' closure Ω // x ∈ J} → ℝ := fun j =>
    Classical.choose (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.1.comp toSp2.symm.contDiff)
      ((hpw j).1.comp_homeomorph toSp2.symm.toHomeomorph))
  have hB : ∀ j x, ‖fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x‖ ≤ B j := by
    intro j x
    exact (Classical.choose_spec (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.1.comp toSp2.symm.contDiff)
      ((hpw j).1.comp_homeomorph toSp2.symm.toHomeomorph))).2 x
  have hcorr := tendsto_eLpNorm_segment_partition_derivative_correction
    hΩ hp hpTop u idx w hmove (fun j => (hpw j).2.1)
    (fun j => (hpw j).2.2) B hB
  exact hcorr

/-- A finite partition sum of inward translations converges strongly in `Lᵖ`
to the original field. The support condition ensures each translated value is
still evaluated inside the domain wherever its weight is nonzero. -/
theorem tendsto_eLpNorm_finite_weighted_inward_translation_sub
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {Ω : Set (Sp 2)}
    (hΩ : MeasurableSet Ω) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Sp 2 → F} (hg : MemLp g p (volume.restrict Ω))
    {ι : Type*} (s : Finset ι) (w : ι → Sp 2 → ℝ) (d : ι → Sp 2)
    (hw : ∀ i ∈ s, ∀ x, |w i x| ≤ 1)
    (hwc : ∀ i ∈ s, Continuous (w i))
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ i ∈ s,
      w i x ≠ 0 → x + t • d i ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => ∑ i ∈ s, w i x • (g (x + t • d i) - g x)) p
      (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let G : Sp 2 → F := Ω.indicator g
  have hG : MemLp G p volume := (MeasureTheory.memLp_indicator_iff_restrict hΩ).2 hg
  have hsumErr : Tendsto
      (fun t : ℝ => ∑ i ∈ s,
        eLpNorm (fun x => w i x • (G (x + t • d i) - G x)) p volume)
      (𝓝 0) (𝓝 0) := by
    have hterms : ∀ i ∈ s, Tendsto
        (fun t : ℝ => eLpNorm
          (fun x => w i x • (G (x + t • d i) - G x)) p volume)
        (𝓝 0) (𝓝 0) := by
      intro i hi
      have hmap : Continuous (fun t : ℝ => t • d i) := continuous_id.smul continuous_const
      have hmap0 : Tendsto (fun t : ℝ => t • d i) (𝓝 0) (𝓝 0) := by
        simpa using hmap.tendsto 0
      exact (tendsto_eLpNorm_cutoff_translate_sub hp hpTop hG (w i)
        (hw i hi)).comp hmap0
    have hsum := tendsto_finset_sum s hterms
    simpa using hsum
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hsumSmall := (ENNReal.tendsto_nhds_zero.mp hsumErr) ε hε
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hsumSmall,
    hsupport] with t ht hst
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hmeas : ∀ i ∈ s, AEStronglyMeasurable
      (fun x => w i x • (G (x + t • d i) - G x)) volume := by
    intro i hi
    have hshift : AEStronglyMeasurable (fun x => G (x + t • d i)) volume := by
      have hpres : MeasureTheory.Measure.QuasiMeasurePreserving
          (fun x : Sp 2 => x + t • d i) volume volume :=
        (MeasureTheory.measurePreserving_add_right volume (t • d i)).quasiMeasurePreserving
      exact hG.1.comp_quasiMeasurePreserving hpres
    exact (hwc i hi).aestronglyMeasurable.smul (hshift.sub hG.1)
  have heq : (fun x => ∑ i ∈ s, w i x • (g (x + t • d i) - g x)) =ᵐ[
      volume.restrict Ω] (fun x => ∑ i ∈ s,
        w i x • (G (x + t • d i) - G x)) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
    change (∑ i ∈ s, w i x • (g (x + t • d i) - g x)) =
      ∑ i ∈ s, w i x • (G (x + t • d i) - G x)
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hwi : w i x = 0
    · simp [hwi]
    · have hxi : x + t • d i ∈ Ω := hst x hx i hi hwi
      simp [G, hx, hxi]
  calc
    eLpNorm (fun x => ∑ i ∈ s, w i x • (g (x + t • d i) - g x)) p
        (volume.restrict Ω) = eLpNorm (fun x => ∑ i ∈ s,
          w i x • (G (x + t • d i) - G x)) p (volume.restrict Ω) :=
      eLpNorm_congr_ae heq
    _ ≤ eLpNorm (fun x => ∑ i ∈ s,
          w i x • (G (x + t • d i) - G x)) p volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ∑ i ∈ s, eLpNorm (fun x =>
          w i x • (G (x + t • d i) - G x)) p volume :=
      eLpNorm_finset_weighted_sum_le s w
        (fun i => fun x => G (x + t • d i) - G x) hmeas
    _ ≤ ε := ht

/-- If the weights sum to one on the domain, the preceding translation
estimate is convergence of the localized partition approximation itself to the
original field. -/
theorem tendsto_eLpNorm_inward_partition_approximation_sub
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {Ω : Set (Sp 2)}
    (hΩ : MeasurableSet Ω) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Sp 2 → F} (hg : MemLp g p (volume.restrict Ω))
    {ι : Type*} (s : Finset ι) (w : ι → Sp 2 → ℝ) (d : ι → Sp 2)
    (hw : ∀ i ∈ s, ∀ x, |w i x| ≤ 1)
    (hwc : ∀ i ∈ s, Continuous (w i))
    (hsum : ∀ x ∈ Ω, ∑ i ∈ s, w i x = 1)
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ i ∈ s,
      w i x ≠ 0 → x + t • d i ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => (∑ i ∈ s, w i x • g (x + t • d i)) - g x) p
      (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hdiff := tendsto_eLpNorm_finite_weighted_inward_translation_sub
    hp hpTop hΩ hg s w d hw hwc hsupport
  have heq (t : ℝ) : (fun x => (∑ i ∈ s, w i x • g (x + t • d i)) - g x) =ᵐ[
      volume.restrict Ω] (fun x => ∑ i ∈ s,
        w i x • (g (x + t • d i) - g x)) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
    calc
      (∑ i ∈ s, w i x • g (x + t • d i)) - g x =
          (∑ i ∈ s, w i x • g (x + t • d i)) -
            (∑ i ∈ s, w i x) • g x := by rw [hsum x hx]; simp
      _ = ∑ i ∈ s, (w i x • g (x + t • d i) - w i x • g x) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ i ∈ s, w i x • (g (x + t • d i) - g x) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (smul_sub (w i x) (g (x + t • d i)) (g x)).symm
  apply Filter.Tendsto.congr' (l₂ := 𝓝 0)
    (Filter.Eventually.of_forall fun t => (eLpNorm_congr_ae (heq t)).symm)
  exact hdiff

/-- A domain with the standard subgraph charts of `HasLipschitzBoundary` has
the segment property. The inward translation decreases the chart's vertical
coordinate while preserving its horizontal coordinate. -/
theorem lipschitzDomain_segmentProperty {Ω : Set (Sp 2)}
    (hLip : IsLipschitzDomain Ω) : SegmentProperty Ω := by
  intro x hx
  obtain ⟨T, g, K, U, hUnhds, hKg, hgInvariant, hchart⟩ := hLip x hx
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hUnhds
  let chart : Sp 2 → Sp 2 := fun z => T (z - x)
  let H : Sp 2 → ℝ := fun z => chart z 0 - g (chart z)
  let V : Set (Sp 2) := Metric.ball x (r / 2)
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hVx : x ∈ V := by simp [V, hr]
  have hVU : V ⊆ U := by
    intro z hz
    have hz' : dist z x < r / 2 := by simpa [V, Metric.mem_ball] using hz
    apply hrU
    rw [Metric.mem_ball]
    linarith
  have hHcont : Continuous H := by
    dsimp [H, chart]
    exact ((continuous_apply 0 : Continuous (fun z : Sp 2 => z 0)).comp
      (T.continuous.comp (continuous_id.sub continuous_const))).sub
        (hKg.continuous.comp (T.continuous.comp (continuous_id.sub continuous_const)))
  have hHclosed : IsClosed {z | H z ≤ 0} := isClosed_Iic.preimage hHcont
  have hsub : Ω ∩ V ⊆ {z | H z ≤ 0} := by
    intro z hz
    have hmem := (hchart z (hVU hz.2)).1 hz.1
    change H z ≤ 0
    exact le_of_lt (by simpa [H, chart] using hmem)
  have hyClosed : ∀ z ∈ closure Ω ∩ V, H z ≤ 0 := by
    intro z hz
    have hzcl : z ∈ closure (Ω ∩ V) := hVopen.closure_inter ⟨hz.1, hz.2⟩
    exact closure_minimal hsub hHclosed hzcl
  let e : Sp 2 := Pi.single 0 (1 : ℝ)
  let v : Sp 2 := T.symm e
  have hvne : v ≠ 0 := by
    intro hv
    have : e = 0 := by
      have heq := congrArg T hv
      simpa [v] using heq
    have h0 := congrFun this 0
    norm_num [e, Pi.single_apply] at h0
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  let c : ℝ := r / (4 * ‖v‖)
  have hc : 0 < c := div_pos hr (by positivity)
  let d : Sp 2 := -c • v
  have hd : ‖d‖ = r / 4 := by
    calc
      ‖d‖ = ‖-c • v‖ := rfl
      _ = |c| * ‖v‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ = r / 4 := by rw [abs_of_pos hc]; dsimp [c]; field_simp
  refine ⟨V, hVopen.mem_nhds hVx, d, ?_⟩
  intro z hz t ht0 ht1
  have hzH : H z ≤ 0 := hyClosed z hz
  have hshift : chart (z + t • d) = chart z + t • (-c • e) := by
    dsimp [chart, d, v]
    rw [show z + t • (-c • T.symm e) - x = (z - x) + t • (-c • T.symm e) by abel]
    simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hcoord0 : chart (z + t • d) 0 = chart z 0 - t * c := by
    rw [hshift]
    simp [e, smul_eq_mul, sub_eq_add_neg, mul_comm]
  have hcoord1 : chart (z + t • d) 1 = chart z 1 := by
    rw [hshift]
    simp [e]
  have hdist : dist (z + t • d) x < r := by
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htd : ‖t • d‖ ≤ ‖d‖ := by
      rw [norm_smul]
      calc |t| * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right htabs (norm_nonneg _)
        _ = ‖d‖ := one_mul _
    have hdz : dist (z + t • d) z = ‖t • d‖ := by
      rw [dist_eq_norm]
      congr 1
      module
    calc
      dist (z + t • d) x ≤ dist (z + t • d) z + dist z x := dist_triangle _ _ _
      _ = ‖t • d‖ + dist z x := by rw [hdz]
      _ ≤ ‖d‖ + dist z x := by gcongr
      _ < r := by
        have hzsmall : dist z x < r / 2 := by
          simpa [V, Metric.mem_ball] using hz.2
        rw [hd]
        linarith
  have hnewU : z + t • d ∈ U := hrU (Metric.mem_ball.mpr hdist)
  have hstrict : H (z + t • d) < 0 := by
    dsimp [H]
    rw [hcoord0]
    have hupdate : Function.update (chart (z + t • d)) 0 0 =
        Function.update (chart z) 0 0 := by
      funext i
      fin_cases i <;> simp [hcoord0, hcoord1]
    have hgval : g (chart (z + t • d)) = g (chart z) := by
      calc
        g (chart (z + t • d)) = g (Function.update (chart (z + t • d)) 0 0) :=
          hgInvariant _
        _ = g (Function.update (chart z) 0 0) := by rw [hupdate]
        _ = g (chart z) := (hgInvariant _).symm
    rw [hgval]
    dsimp [H] at hzH
    nlinarith [mul_pos ht0 hc]
  exact (hchart (z + t • d) hnewU).mpr (by
    simpa [H, chart, ContinuousLinearEquiv.map_sub, map_add, map_smul] using hstrict)

/-- Compactness turns the local directions in the segment property into a
finite family of open patches covering the closure. Interior points use the
zero direction; boundary points retain their inward translation direction. -/
theorem exists_finite_segment_cover {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp 2))
      (d : {x // x ∈ closure Ω} → Sp 2),
      (∀ i, IsOpen (U i)) ∧
      closure Ω ⊆ ⋃ i ∈ I, U i ∧
      ∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 → z + t • d i ∈ Ω := by
  classical
  let K := {x // x ∈ closure Ω}
  have hdata : ∀ x : K, ∃ V : Set (Sp 2), IsOpen V ∧ (x : Sp 2) ∈ V ∧
      ∃ v : Sp 2, ∀ z, z ∈ closure Ω → z ∈ V → ∀ t : ℝ, 0 < t → t < 1 → z + t • v ∈ Ω := by
    intro x
    by_cases hxΩ : (x : Sp 2) ∈ Ω
    · refine ⟨Ω, hΩ, hxΩ, 0, ?_⟩
      intro z hz hV t ht0 ht1
      simpa using hV
    · have hxfront : (x : Sp 2) ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨x.2, hxΩ⟩
      obtain ⟨W, hW, v, hmove⟩ := hseg x hxfront
      refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW, v, ?_⟩
      intro z hz hV t ht0 ht1
      exact hmove z ⟨hz, interior_subset hV⟩ t ht0 ht1
  choose U hUopen hUself d hmove using hdata
  have hcover : closure Ω ⊆ ⋃ x : K, U x := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hUself ⟨z, hz⟩⟩
  have hcompact : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover U hUopen hcover
  exact ⟨I, U, d, hUopen, hI, hmove⟩

/-- A finite open cover of a compact set admits a finite smooth bump cover
subordinate to it. The bumps are compactly supported in their assigned open
patches and equal one at their centers. This is the cutoff family needed to
localize the translated Sobolev pieces. -/
theorem exists_finite_smooth_subordinate_bump_cover {K : Set E2}
    (hK : IsCompact K) {ι : Type*} (I : Finset ι) (U : ι → Set E2)
    (hUopen : ∀ i ∈ I, IsOpen (U i)) (hcover : K ⊆ ⋃ i ∈ I, U i) :
    ∃ (J : Finset K) (b : K → E2 → ℝ) (idx : K → ι),
      K ⊆ ⋃ x ∈ J, Function.support (b x) ∧
      ∀ x, idx x ∈ I ∧ (x : E2) ∈ U (idx x) ∧
        tsupport (b x) ⊆ U (idx x) ∧ HasCompactSupport (b x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (b x) ∧ b x x = 1 := by
  classical
  have hpick : ∀ x : K, ∃ i, i ∈ I ∧ (x : E2) ∈ U i := by
    intro x
    have hx := hcover x.2
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hix⟩
    exact ⟨i, hi, hix⟩
  choose idx hidx hxU using hpick
  have hbump : ∀ x : K, ∃ f : E2 → ℝ,
      tsupport f ⊆ U (idx x) ∧ HasCompactSupport f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ Set.range f ⊆ Set.Icc 0 1 ∧ f x = 1 := by
    intro x
    exact exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (IsOpen.mem_nhds (hUopen (idx x) (hidx x)) (hxU x))
  choose b hbts hbcs hbcd hbr hbval using hbump
  have hcover' : K ⊆ ⋃ x : K, Function.support (b x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Function.mem_support.mpr (by rw [hbval]; norm_num)⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun x : K => Function.support (b x))
    (fun x => (hbcd x).continuous.isOpen_support) hcover'
  exact ⟨J, b, idx, hJ, fun x => ⟨hidx x, hxU x, hbts x, hbcs x, hbcd x, hbval x⟩⟩

/-- A compact set inside an open set has a finite smooth bump cover whose bumps
are identically one on a neighborhood of their selected centers. The inner
balls are the neighborhoods on which the finite telescoping partition can be
made exactly equal to one. -/
theorem exists_finite_smooth_bump_neighborhood_cover {K U : Set E2}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (J : Finset K) (b : K → E2 → ℝ) (r : K → ℝ),
      K ⊆ ⋃ x ∈ J, Euclidean.ball (x : E2) (r x) ∧
      (∀ x, 0 < r x ∧ tsupport (b x) ⊆ U ∧ HasCompactSupport (b x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (b x) ∧ Set.range (b x) ⊆ Set.Icc 0 1 ∧
        ∀ y ∈ Euclidean.closedBall (x : E2) (r x), b x y = 1) := by
  classical
  have hdata : ∀ x : K, ∃ d : ℝ, 0 < d ∧ ∃ f : E2 → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ Set.range f ⊆ Set.Icc 0 1 ∧
      ∀ y ∈ Euclidean.closedBall (x : E2) (d / 2), f y = 1 := by
    intro x
    obtain ⟨d, hd, hball⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp
      (hU.mem_nhds (hKU x.2))
    let c : ContDiffBump (toEuclidean (x : E2)) :=
      { rIn := d / 2
        rOut := d
        rIn_pos := half_pos hd
        rIn_lt_rOut := half_lt_self hd }
    let f : E2 → ℝ := c ∘ toEuclidean
    have hsupp : Function.support f ⊆ Euclidean.ball (x : E2) d := by
      intro y hy
      have hy' : toEuclidean y ∈ Function.support c := by
        simpa only [f, Function.mem_support, Function.comp_apply, Ne] using hy
      rwa [c.support_eq] at hy'
    have hts : tsupport f ⊆ Euclidean.closedBall (x : E2) d := by
      rw [tsupport, ← Euclidean.closure_ball _ hd.ne']
      exact closure_mono hsupp
    refine ⟨d, hd, f, hts.trans hball, ?_, ?_, ?_, ?_⟩
    · refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
      have hbdd : Bornology.IsBounded (Euclidean.closedBall (x : E2) d) :=
        Euclidean.isCompact_closedBall.isBounded
      refine hbdd.subset (Euclidean.isClosed_closedBall.closure_subset_iff.mpr ?_)
      exact hsupp.trans Euclidean.ball_subset_closedBall
    · exact c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
    · rintro t ⟨y, rfl⟩
      exact ⟨c.nonneg, c.le_one⟩
    · intro y hy
      apply c.one_of_mem_closedBall
      change Euclidean.dist y (x : E2) ≤ d / 2 at hy
      simpa [Euclidean.dist, c] using hy
  choose d hd f hts hcs hcd hrange hone using hdata
  let r : K → ℝ := fun x => d x / 2
  have hcover : K ⊆ ⋃ x : K, Euclidean.ball (x : E2) (r x) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change Euclidean.dist (y : E2) (y : E2) < r ⟨y, hy⟩
    rw [Euclidean.dist, dist_self]
    exact half_pos (hd ⟨y, hy⟩)
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun x : K => Euclidean.ball (x : E2) (r x))
    (fun x => Euclidean.isOpen_ball) hcover
  exact ⟨J, f, r, hJ, fun x => ⟨half_pos (hd x), hts x, hcs x, hcd x,
    hrange x, fun y hy => hone x y (by simpa [r] using hy)⟩⟩

/-- The finite telescoping formula turns a finite bump cover into weights whose
sum is exactly one wherever one of the bumps is one. -/
def finiteBumpWeight {ι : Type*} [LinearOrder ι] (I : Finset ι)
    (b : ι → E2 → ℝ) (i : ι) (x : E2) : ℝ :=
  b i x * ∏ j ∈ I with j < i, (1 - b j x)

private theorem contDiff_finset_prod_apply {ι : Type*} (I : Finset ι)
    (f : ι → E2 → ℝ) (hf : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E2 => (1 : ℝ)))
  | @insert i I hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self ..)).mul
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem contDiff_finset_sum_apply {ι : Type*} (I : Finset ι)
    (f : ι → E2 → ℝ) (hf : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E2 => (0 : ℝ)))
  | @insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self ..)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem contDiff_finiteBumpWeight {ι : Type*} [LinearOrder ι]
    (I : Finset ι) (b : ι → E2 → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (i : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (finiteBumpWeight I b i) := by
  classical
  have hprod : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E2 => ∏ j ∈ I with j < i, (1 - b j x)) := by
    apply contDiff_finset_prod_apply
    intro j hj
    exact contDiff_const.sub (hb j)
  exact (hb i).mul hprod

theorem sum_finiteBumpWeight_eq_one {ι : Type*} [LinearOrder ι]
    (I : Finset ι) (b : ι → E2 → ℝ) (x : E2)
    (hcover : ∃ i ∈ I, b i x = 1) :
    ∑ i ∈ I, finiteBumpWeight I b i x = 1 := by
  obtain ⟨i, hi, hbi⟩ := hcover
  have hprod : ∏ i ∈ I, (1 - b i x) = 0 := by
    apply Finset.prod_eq_zero hi
    simp [hbi]
  have hformula := Finset.prod_one_sub_ordered I (fun i => b i x)
  rw [hprod] at hformula
  have hsum : 1 = ∑ i ∈ I,
      b i x * ∏ j ∈ I with j < i, (1 - b j x) := by linarith
  simpa [finiteBumpWeight] using hsum.symm

/-- The telescoping weights of bumps taking values in `[0,1]` also take values
in `[0,1]`. -/
theorem finiteBumpWeight_mem_Icc {ι : Type*} [LinearOrder ι]
    (I : Finset ι) (b : ι → E2 → ℝ) (i : ι) (x : E2)
    (hb : ∀ j, b j x ∈ Set.Icc (0 : ℝ) 1) :
    finiteBumpWeight I b i x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let S := I.filter fun j => j < i
  have hfactor0 : ∀ j ∈ S, 0 ≤ 1 - b j x := by
    intro j hj
    exact sub_nonneg.mpr (hb j).2
  have hfactor1 : ∀ j ∈ S, 1 - b j x ≤ 1 := by
    intro j hj
    linarith [(hb j).1]
  have hprod0 : 0 ≤ ∏ j ∈ S, (1 - b j x) := Finset.prod_nonneg hfactor0
  have hprod1 : ∏ j ∈ S, (1 - b j x) ≤ 1 := Finset.prod_le_one hfactor0 hfactor1
  have hprod : (∏ j ∈ I with j < i, (1 - b j x)) =
      ∏ j ∈ S, (1 - b j x) := rfl
  rw [finiteBumpWeight, hprod]
  exact ⟨mul_nonneg (hb i).1 hprod0,
    mul_le_one₀ (hb i).2 hprod0 hprod1⟩

/-- A compact subset of an open set admits a finite smooth partition equal to
one on the compact and with each weight supported in the given open set. The
weights are formed by the finite telescoping formula from a subordinate bump
cover. -/
theorem exists_finite_smooth_partition_on_compact {K U : Set E2}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (J : Finset K) (w : {x : K // x ∈ J} → E2 → ℝ),
      (∀ i, HasCompactSupport (w i) ∧ ContDiff ℝ (⊤ : ℕ∞) (w i)) ∧
      (∀ i, tsupport (w i) ⊆ U) ∧
      (∀ x ∈ K, ∑ i ∈ J.attach, w i x = 1) := by
  classical
  obtain ⟨J, b, r, hcover, hb⟩ :=
    exists_finite_smooth_bump_neighborhood_cover hK hU hKU
  let ι := {x : K // x ∈ J}
  letI : Fintype ι := Fintype.ofFinite ι
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let b' : ι → E2 → ℝ := fun i => b i.1
  let w' : ι → E2 → ℝ := fun i => finiteBumpWeight Finset.univ b' i
  refine ⟨J, w', ?_, ?_, ?_⟩
  · intro i
    have hsupp : Function.support (w' i) ⊆ Function.support (b' i) := by
      intro x hx
      change w' i x ≠ 0 at hx
      apply Function.mem_support.mpr
      intro hz
      exact hx (by simp [w', finiteBumpWeight, b', hz])
    exact ⟨HasCompactSupport.of_support_subset_isCompact (hb i.1).2.2.1
        (hsupp.trans (subset_tsupport _)),
      contDiff_finiteBumpWeight Finset.univ b' (fun j => (hb j.1).2.2.2.1) i⟩
  · intro i
    have hsupp : Function.support (w' i) ⊆ Function.support (b' i) := by
      intro x hx
      change w' i x ≠ 0 at hx
      apply Function.mem_support.mpr
      intro hz
      exact hx (by simp [w', finiteBumpWeight, b', hz])
    calc
      tsupport (w' i) ⊆ tsupport (b' i) := by
        change closure (Function.support (w' i)) ⊆ closure (Function.support (b' i))
        exact closure_mono hsupp
      _ ⊆ U := (hb i.1).2.1
  · intro x hx
    have hsome : ∃ i : ι, b' i x = 1 := by
      rcases Set.mem_iUnion₂.mp (hcover hx) with ⟨y, hyJ, hxy⟩
      refine ⟨⟨y, hyJ⟩, ?_⟩
      exact (hb y).2.2.2.2.2 x (Euclidean.ball_subset_closedBall hxy)
    obtain ⟨i, hi⟩ := hsome
    have hsum := sum_finiteBumpWeight_eq_one Finset.univ b' x ⟨i, Finset.mem_univ i, hi⟩
    have hI : (Finset.univ : Finset ι) = J.attach := by
      ext j
      simp [ι]
    simpa [w', hI] using hsum

/-- Finite smooth partition subordinate to a prescribed finite open cover.
This is the form needed for the finitely many inward translation directions in
the segment-property proof. -/
theorem exists_finite_smooth_partition_subordinate {K : Set E2}
    (hK : IsCompact K) {ι : Type*} (I : Finset ι) (U : ι → Set E2)
    (hUopen : ∀ i ∈ I, IsOpen (U i)) (hcover : K ⊆ ⋃ i ∈ I, U i) :
    ∃ (J : Finset K) (idx : {x : K // x ∈ J} → ι)
      (w : {x : K // x ∈ J} → E2 → ℝ),
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧ ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, ∑ j ∈ J.attach, w j x = 1) := by
  classical
  let K' := {x // x ∈ K}
  have hpick : ∀ x : K', ∃ i, i ∈ I ∧ (x : E2) ∈ U i := by
    intro x
    rcases Set.mem_iUnion₂.mp (hcover x.2) with ⟨i, hi, hix⟩
    exact ⟨i, hi, hix⟩
  choose idx hidx hxU using hpick
  have hdata : ∀ x : K', ∃ d : ℝ, 0 < d ∧ ∃ f : E2 → ℝ,
      tsupport f ⊆ U (idx x) ∧ HasCompactSupport f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ Set.range f ⊆ Set.Icc 0 1 ∧
      ∀ y ∈ Euclidean.closedBall (x : E2) (d / 2), f y = 1 := by
    intro x
    obtain ⟨d, hd, hball⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp
      ((hUopen (idx x) (hidx x)).mem_nhds (hxU x))
    let c : ContDiffBump (toEuclidean (x : E2)) :=
      { rIn := d / 2
        rOut := d
        rIn_pos := half_pos hd
        rIn_lt_rOut := half_lt_self hd }
    let f : E2 → ℝ := c ∘ toEuclidean
    have hsupp : Function.support f ⊆ Euclidean.ball (x : E2) d := by
      intro y hy
      have hy' : toEuclidean y ∈ Function.support c := by
        simpa only [f, Function.mem_support, Function.comp_apply, Ne] using hy
      rwa [c.support_eq] at hy'
    have hts : tsupport f ⊆ Euclidean.closedBall (x : E2) d := by
      rw [tsupport, ← Euclidean.closure_ball _ hd.ne']
      exact closure_mono hsupp
    refine ⟨d, hd, f, hts.trans hball, ?_, ?_, ?_, ?_⟩
    · refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
      have hbdd : Bornology.IsBounded (Euclidean.closedBall (x : E2) d) :=
        Euclidean.isCompact_closedBall.isBounded
      refine hbdd.subset (Euclidean.isClosed_closedBall.closure_subset_iff.mpr ?_)
      exact hsupp.trans Euclidean.ball_subset_closedBall
    · exact c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
    · rintro t ⟨y, rfl⟩
      exact ⟨c.nonneg, c.le_one⟩
    · intro y hy
      apply c.one_of_mem_closedBall
      change Euclidean.dist y (x : E2) ≤ d / 2 at hy
      simpa [Euclidean.dist, c] using hy
  choose d hd b hbts hbcs hbcd hbrange hone using hdata
  let r : K' → ℝ := fun x => d x / 2
  have hballs : K ⊆ ⋃ x : K', Euclidean.ball (x : E2) (r x) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change Euclidean.dist (y : E2) (y : E2) < r ⟨y, hy⟩
    rw [Euclidean.dist, dist_self]
    exact half_pos (hd ⟨y, hy⟩)
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun x : K' => Euclidean.ball (x : E2) (r x))
    (fun x => Euclidean.isOpen_ball) hballs
  let ι' := {x : K' // x ∈ J}
  letI : Fintype ι' := Fintype.ofFinite ι'
  letI : LinearOrder ι' := linearOrderOfSTO WellOrderingRel
  let idx' : ι' → ι := fun j => idx j.1
  let b' : ι' → E2 → ℝ := fun j => b j.1
  let w' : ι' → E2 → ℝ := fun j => finiteBumpWeight Finset.univ b' j
  refine ⟨J, idx', w', ?_, ?_⟩
  · intro j
    have hsupp : Function.support (w' j) ⊆ Function.support (b' j) := by
      intro x hx
      change w' j x ≠ 0 at hx
      apply Function.mem_support.mpr
      intro hz
      exact hx (by simp [w', finiteBumpWeight, b', hz])
    refine ⟨hidx j.1, HasCompactSupport.of_support_subset_isCompact (hbcs j.1)
        (hsupp.trans (subset_tsupport _)),
      contDiff_finiteBumpWeight Finset.univ b' (fun z => hbcd z.1) j, ?_, ?_⟩
    · calc
        tsupport (w' j) ⊆ tsupport (b' j) := by
          change closure (Function.support (w' j)) ⊆ closure (Function.support (b' j))
          exact closure_mono hsupp
        _ ⊆ U (idx' j) := hbts j.1
    · intro x
      apply finiteBumpWeight_mem_Icc Finset.univ b' j x
      intro z
      exact hbrange z.1 ⟨x, rfl⟩
  · intro x hx
    have hsome : ∃ j : ι', b' j x = 1 := by
      rcases Set.mem_iUnion₂.mp (hJ hx) with ⟨y, hyJ, hxy⟩
      refine ⟨⟨y, hyJ⟩, ?_⟩
      exact hone y x (Euclidean.ball_subset_closedBall hxy)
    obtain ⟨j, hj⟩ := hsome
    have hsum := sum_finiteBumpWeight_eq_one Finset.univ b' x
      ⟨j, Finset.mem_univ j, hj⟩
    have hI : (Finset.univ : Finset ι') = J.attach := by
      ext z
      simp [ι']
    simpa [w', hI] using hsum

/-- Shrinking each patch by the translated-domain condition preserves a finite
cover of a compact set.  A subordinate smooth partition then has closed
supports inside the domain where the corresponding translated Sobolev fields
are defined. -/
theorem exists_finite_translated_smooth_partition {K Ω : Set E2}
    (hK : IsCompact K) {ι : Type*} (I : Finset ι)
    (U : ι → Set E2) (a : ι → E2)
    (hUopen : ∀ i ∈ I, IsOpen (U i))
    (hcover : K ⊆ ⋃ i ∈ I, U i)
    (htranslate : ∀ i ∈ I, ∀ x ∈ K, x ∈ U i → x + a i ∈ Ω)
    (hΩ : IsOpen Ω) :
    ∃ (J : Finset K) (idx : {x : K // x ∈ J} → ι)
      (w : {x : K // x ∈ J} → E2 → ℝ),
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ U (idx j) ∩ {x | x + a (idx j) ∈ Ω} ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, ∑ j ∈ J.attach, w j x = 1) := by
  let V : ι → Set E2 := fun i => U i ∩ (fun x => x + a i) ⁻¹' Ω
  have hVopen : ∀ i ∈ I, IsOpen (V i) := by
    intro i hi
    exact (hUopen i hi).inter (hΩ.preimage (continuous_id.add continuous_const))
  have hVcover : K ⊆ ⋃ i ∈ I, V i := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hcover hx) with ⟨i, hi, hxi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨hxi, htranslate i hi x hx hxi⟩⟩
  obtain ⟨J, idx, w, hp, hsum⟩ :=
    exists_finite_smooth_partition_subordinate hK I V hVopen hVcover
  refine ⟨J, idx, w, ?_, hsum⟩
  intro j
  obtain ⟨hidx, hcs, hcd, hts, hbound⟩ := hp j
  exact ⟨hidx, hcs, hcd, hts, hbound⟩

/-- The segment property yields a finite `C∞` partition on the Euclidean image
of the closure, with every weight supported in a patch carrying one fixed
inward direction. This is the geometric localization datum for the density
proof. -/
theorem exists_segment_smooth_partition {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hseg : SegmentProperty Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp 2))
      (d : {x // x ∈ closure Ω} → Sp 2)
      (J : Finset (toSp2.symm '' closure Ω))
      (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ),
      (∀ i, IsOpen (U i)) ∧
      closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧ ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j (toSp2.symm x) = 1) := by
  classical
  obtain ⟨I, U, d, hUopen, hUcover, hmove⟩ :=
    exists_finite_segment_cover hΩ hbounded hseg
  let K : Set E2 := toSp2.symm '' closure Ω
  have hK : IsCompact K := by
    dsimp [K]
    exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure).image
      toSp2.symm.continuous
  let V : {x // x ∈ closure Ω} → Set E2 := fun i => toSp2 ⁻¹' U i
  have hVopen : ∀ i ∈ I, IsOpen (V i) := by
    intro i hi
    exact (hUopen i).preimage toSp2.continuous
  have hVcover : K ⊆ ⋃ i ∈ I, V i := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp (hUcover hx) with ⟨i, hi, hix⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hix⟩
  obtain ⟨J, idx, w, hpieces, hsum⟩ :=
    exists_finite_smooth_partition_subordinate hK I V hVopen hVcover
  refine ⟨I, U, d, J, idx, w, hUopen, hUcover, hmove, hpieces, ?_⟩
  intro x hx
  exact hsum (toSp2.symm x) ⟨x, hx, rfl⟩

/-- The segment-property partition itself has a vanishing differentiated
correction in `Lᵖ`; no separate partition data or derivative bounds are needed. -/
theorem exists_segment_partition_derivative_correction
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hseg : SegmentProperty Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) (u : W1p 2 3 p Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp 2))
      (d : {x // x ∈ closure Ω} → Sp 2)
      (J : Finset (toSp2.symm '' closure Ω))
      (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ,
        0 < t → t < 1 → z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j (toSp2.symm x) = 1) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => ∑ j ∈ J.attach,
          (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
            (u.toFun (x + t • d (idx j)) - u.toFun x)) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨I, U, d, J, idx, w, hUopen, hcover, hmove, hpw, hsum⟩ :=
    exists_segment_smooth_partition hΩ hbounded hseg
  have hpw' : ∀ j, HasCompactSupport (w j) ∧ ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
      tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j) := by
    intro j
    exact ⟨(hpw j).2.1, (hpw j).2.2.1, (hpw j).2.2.2.1⟩
  have hcorr := tendsto_eLpNorm_segment_partition_derivative_correction_of_data
    hΩ hp hpTop u idx w hmove hpw'
  exact ⟨I, U, d, J, idx, w, hUopen, hcover, hmove, hpw, hsum, hcorr⟩

/-- The derivative of the sum of the segment-partition weights vanishes at
every point of the domain. This is the cancellation identity for the
partition-derivative term in the localized gradient. -/
theorem sum_fderiv_segment_partition_eq_zero {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) {J : Finset (toSp2.symm '' closure Ω)}
    (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ)
    (hw : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (w j))
    (hsum : ∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j (toSp2.symm x) = 1) :
    ∀ x ∈ Ω, ∑ j ∈ J.attach, fderiv ℝ (w j) (toSp2.symm x) = 0 := by
  intro x hx
  let y : E2 := toSp2.symm x
  have hy : y ∈ toSp2 ⁻¹' Ω := by
    simpa [y] using hx
  have hloc : (fun z : E2 => ∑ j ∈ J.attach, w j z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hΩ.preimage toSp2.continuous |>.mem_nhds hy] with z hz
    have hzΩ : toSp2 z ∈ Ω := hz
    have hzclose : toSp2 z ∈ closure Ω := subset_closure hzΩ
    simpa using hsum (toSp2 z) hzclose
  have hderiv : fderiv ℝ (fun z : E2 => ∑ j ∈ J.attach, w j z) y =
      fderiv ℝ (fun _ : E2 => (1 : ℝ)) y := hloc.fderiv_eq
  have hdiff : ∀ j ∈ J.attach, DifferentiableAt ℝ (w j) y := by
    intro j hj
    exact ((hw j).differentiable (by norm_num)).differentiableAt
  rw [fderiv_fun_sum hdiff] at hderiv
  simpa [y] using hderiv

/-- Cancellation of the derivatives of a segment partition after transporting
its weights from `E2` to the Sobolev model `Sp 2`. -/
theorem sum_fderiv_transformed_segment_partition_eq_zero {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) {J : Finset (toSp2.symm '' closure Ω)}
    (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ)
    (hw : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (w j))
    (hsum : ∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j (toSp2.symm x) = 1) :
    ∀ x ∈ Ω, ∑ j ∈ J.attach,
      fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x = 0 := by
  intro x hx
  have hloc : (fun y : Sp 2 => ∑ j ∈ J.attach, w j (toSp2.symm y)) =ᶠ[𝓝 x]
      fun _ => (1 : ℝ) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hsum y (subset_closure hy)
  have hderiv : fderiv ℝ (fun y : Sp 2 =>
      ∑ j ∈ J.attach, w j (toSp2.symm y)) x =
      fderiv ℝ (fun _ : Sp 2 => (1 : ℝ)) x := hloc.fderiv_eq
  have hdiff : ∀ j ∈ J.attach,
      DifferentiableAt ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x := by
    intro j hj
    exact (((hw j).comp toSp2.symm.contDiff).differentiable
      (by simp)).differentiableAt
  rw [fderiv_fun_sum hdiff] at hderiv
  simpa using hderiv

/-- A fixed small inward step refines the segment-property partition so that
each weight is supported where the translated point remains in `Ω`. This is
the exact support assertion needed to apply `translated_cutoff_mem_W1p0` to
every localized summand. -/
theorem exists_segment_translated_smooth_partition {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hseg : SegmentProperty Ω) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (d : {x // x ∈ closure Ω} → Sp 2)
      (J : Finset (toSp2.symm '' closure Ω))
      (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ),
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆
          {x | toSp2 (x + toSp2.symm (t • d (idx j))) ∈ Ω} ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j (toSp2.symm x) = 1) := by
  obtain ⟨I, U, d, hUopen, hUcover, hmove⟩ :=
    exists_finite_segment_cover hΩ hbounded hseg
  let K : Set E2 := toSp2.symm '' closure Ω
  have hK : IsCompact K := by
    dsimp [K]
    exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure).image
      toSp2.symm.continuous
  let Ue : {x // x ∈ closure Ω} → Set E2 := fun i => toSp2 ⁻¹' U i
  let ae : {x // x ∈ closure Ω} → E2 := fun i => toSp2.symm (t • d i)
  have hUeopen : ∀ i ∈ I, IsOpen (Ue i) := fun i hi =>
    (hUopen i).preimage toSp2.continuous
  have hUecover : K ⊆ ⋃ i ∈ I, Ue i := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    rcases Set.mem_iUnion₂.mp (hUcover hz) with ⟨i, hi, hzi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hzi⟩
  have htranslate : ∀ i ∈ I, ∀ x ∈ K, x ∈ Ue i →
      x + ae i ∈ toSp2 ⁻¹' Ω := by
    intro i hi x hxK hxUi
    rcases hxK with ⟨z, hz, rfl⟩
    have hzU : z ∈ U i := hxUi
    have hm := hmove i z hz hzU t ht ht1
    change toSp2 (toSp2.symm z + toSp2.symm (t • d i)) ∈ Ω
    simpa using hm
  obtain ⟨J, idx, w, hp, hsum⟩ := exists_finite_translated_smooth_partition
    hK I Ue ae hUeopen hUecover htranslate (hΩ.preimage toSp2.continuous)
  refine ⟨I, d, J, idx, w, ?_, ?_⟩
  · intro j
    obtain ⟨hidx, hcs, hcd, hts, hbound⟩ := hp j
    refine ⟨hidx, hcs, hcd, ?_, hbound⟩
    intro x hx
    exact (hts hx).2
  · intro x hx
    exact hsum (toSp2.symm x) ⟨x, hx, rfl⟩

/-- On a bounded open domain with the segment property, the finite smooth
partition supplied by `exists_segment_smooth_partition` gives an actual
inward-translation approximation of any `Lᵖ` field. This is the value-field
part of the segment-property density argument. -/
theorem exists_segment_partition_lp_approximation
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hseg : SegmentProperty Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Sp 2 → F} (hg : MemLp g p (volume.restrict Ω)) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp 2))
      (d : {x // x ∈ closure Ω} → Sp 2)
      (J : Finset (toSp2.symm '' closure Ω))
      (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j (toSp2.symm x) = 1) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => (∑ j ∈ J.attach,
          w j (toSp2.symm x) • g (x + t • d (idx j))) - g x) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨I, U, d, J, idx, w, hUopen, hcover, hmove, hpw, hsum⟩ :=
    exists_segment_smooth_partition hΩ hbounded hseg
  have hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ j ∈ J.attach,
      w j (toSp2.symm x) ≠ 0 → x + t • d (idx j) ∈ Ω := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with t ht1 ht0 x hx j hj hne
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hts := (hpw j).2.2.2.1
    have hzsupport : toSp2.symm x ∈ tsupport (w j) :=
      subset_closure (Function.mem_support.mpr hne)
    have hzU : x ∈ U (idx j) := by simpa using hts hzsupport
    exact hmove (idx j) x hxcl hzU t ht0 ht1
  let w' : {x : toSp2.symm '' closure Ω // x ∈ J} → Sp 2 → ℝ :=
    fun j x => w j (toSp2.symm x)
  let d' : {x : toSp2.symm '' closure Ω // x ∈ J} → Sp 2 := fun j => d (idx j)
  have hbound : ∀ j ∈ J.attach, ∀ x, |w' j x| ≤ 1 := by
    intro j hj x
    have h := (hpw j).2.2.2.2 (toSp2.symm x)
    have hval : 0 ≤ w' j x ∧ w' j x ≤ 1 := by simpa [w'] using h
    rw [abs_le]
    exact ⟨by linarith [hval.1], by linarith [hval.2]⟩
  have hwcont : ∀ j ∈ J.attach, Continuous (w' j) := by
    intro j hj
    exact ((hpw j).2.2.1).continuous.comp toSp2.symm.continuous
  have hsum' : ∀ x ∈ Ω, ∑ j ∈ J.attach, w' j x = 1 := by
    intro x hx
    exact hsum x (subset_closure hx)
  have hconv := tendsto_eLpNorm_inward_partition_approximation_sub hp hpTop
    (hΩ.measurableSet) hg J.attach w' d' hbound hwcont hsum' hsupport
  refine ⟨I, U, d, J, idx, w, hUopen, hcover, hmove, hpw, hsum, ?_⟩
  simpa [w', d'] using hconv

/-- The same inward partition approximates both fields of a `W1p` map:
the function and its weak gradient. This is the translation part of the coupled
`W^{1,p}` approximation; the derivative of the partition weights is handled
separately when constructing the localized Sobolev pieces. -/
theorem exists_segment_partition_w1p_fields_approximation
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hseg : SegmentProperty Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    (u : W1p 2 3 p Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp 2))
      (d : {x // x ∈ closure Ω} → Sp 2)
      (J : Finset (toSp2.symm '' closure Ω))
      (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j (toSp2.symm x) = 1) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => (∑ j ∈ J.attach,
          w j (toSp2.symm x) • u.toFun (x + t • d (idx j))) - u.toFun x) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => (∑ j ∈ J.attach,
          w j (toSp2.symm x) • u.grad (x + t • d (idx j))) - u.grad x) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => ∑ j ∈ J.attach,
          (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
            (u.toFun (x + t • d (idx j)) - u.toFun x)) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨I, U, d, J, idx, w, hUopen, hcover, hmove, hpw, hsum, hfun⟩ :=
    exists_segment_partition_lp_approximation hΩ hbounded hseg hp hpTop u.memLp
  let w' : {x : toSp2.symm '' closure Ω // x ∈ J} → Sp 2 → ℝ :=
    fun j x => w j (toSp2.symm x)
  let d' : {x : toSp2.symm '' closure Ω // x ∈ J} → Sp 2 := fun j => d (idx j)
  have hbound : ∀ j ∈ J.attach, ∀ x, |w' j x| ≤ 1 := by
    intro j hj x
    have h := (hpw j).2.2.2.2 (toSp2.symm x)
    have hval : 0 ≤ w' j x ∧ w' j x ≤ 1 := by simpa [w'] using h
    rw [abs_le]
    exact ⟨by linarith [hval.1], by linarith [hval.2]⟩
  have hwcont : ∀ j ∈ J.attach, Continuous (w' j) := by
    intro j hj
    exact ((hpw j).2.2.1).continuous.comp toSp2.symm.continuous
  have hsum' : ∀ x ∈ Ω, ∑ j ∈ J.attach, w' j x = 1 := by
    intro x hx
    exact hsum x (subset_closure hx)
  have hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω,
      ∀ j ∈ J.attach, w' j x ≠ 0 → x + t • d' j ∈ Ω := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with t ht1 ht0 x hx j hj hne
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hzsupport : toSp2.symm x ∈ tsupport (w j) :=
      subset_closure (Function.mem_support.mpr (by simpa [w'] using hne))
    have hzU : x ∈ U (idx j) := by simpa using (hpw j).2.2.2.1 hzsupport
    exact hmove (idx j) x hxcl hzU t ht0 ht1
  have hgrad := tendsto_eLpNorm_inward_partition_approximation_sub hp hpTop
    hΩ.measurableSet u.memLp_grad J.attach w' d' hbound hwcont hsum' hsupport
  have hpw' : ∀ j, HasCompactSupport (w j) ∧ ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
      tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j) := by
    intro j
    exact ⟨(hpw j).2.1, (hpw j).2.2.1, (hpw j).2.2.2.1⟩
  have hcorr := tendsto_eLpNorm_segment_partition_derivative_correction_of_data
    hΩ hp hpTop u idx w hmove hpw'
  refine ⟨I, U, d, J, idx, w, hUopen, hcover, hmove, hpw, hsum, ?_, ?_, hcorr⟩
  · simpa [w', d'] using hfun
  · simpa [w', d'] using hgrad

/-- Local measurability input for assembling the two errors in the gradient
approximation. -/
theorem eventually_partition_gradient_errors_aestronglyMeasurable
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    (u : W1p 2 3 p Ω)
    {U : {x // x ∈ closure Ω} → Set (Sp 2)}
    {d : {x // x ∈ closure Ω} → Sp 2}
    {J : Finset (toSp2.symm '' closure Ω)}
    (idx : {x : toSp2.symm '' closure Ω // x ∈ J} → {x // x ∈ closure Ω})
    (w : {x : toSp2.symm '' closure Ω // x ∈ J} → E2 → ℝ)
    (hmove : ∀ i, ∀ z ∈ closure Ω, z ∈ U i → ∀ t : ℝ,
      0 < t → t < 1 → z + t • d i ∈ Ω)
    (hpw : ∀ j, HasCompactSupport (w j) ∧ ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
      tsupport (w j) ⊆ toSp2 ⁻¹' U (idx j)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => (∑ j ∈ J.attach,
        w j (toSp2.symm x) • u.grad (x + t • d (idx j))) - u.grad x)
          (volume.restrict Ω) ∧
      AEStronglyMeasurable (fun x => ∑ j ∈ J.attach,
        (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
          (u.toFun (x + t • d (idx j)) - u.toFun x))
          (volume.restrict Ω) := by
  classical
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
    with t ht1 ht0
  have hbaseTerm : ∀ j ∈ J.attach, AEStronglyMeasurable
      (fun x => w j (toSp2.symm x) • u.grad (x + t • d (idx j)))
      (volume.restrict Ω) := by
    intro j hj
    let V : Set (Sp 2) := (fun x => x + t • d (idx j)) ⁻¹' Ω
    have hV : MeasurableSet V := hΩ.measurableSet.preimage
      ((continuous_id.add (continuous_const : Continuous (fun _ : Sp 2 => t • d (idx j)))).measurable)
    have htrans : MemLp (fun x => u.grad (x + t • d (idx j))) p
        (volume.restrict V) := by
      exact memLp_translate_restrict_preimage hΩ.measurableSet u.memLp_grad
        (t • d (idx j))
    have hw : AEStronglyMeasurable (fun x : Sp 2 => w j (toSp2.symm x)) volume :=
      ((hpw j).2.1.comp toSp2.symm.contDiff).continuous.aestronglyMeasurable
    apply aestronglyMeasurable_smul_of_memLp_restrict hΩ.measurableSet hV
      htrans hw
    intro x hx hne
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hzsupport : toSp2.symm x ∈ tsupport (w j) :=
      subset_closure (Function.mem_support.mpr hne)
    have hxU : x ∈ U (idx j) := by
      have h := (hpw j).2.2 hzsupport
      simpa using h
    exact hmove (idx j) x hxcl hxU t ht0 ht1
  have hbaseSum' : AEStronglyMeasurable
      (∑ j ∈ J.attach, fun x =>
        w j (toSp2.symm x) • u.grad (x + t • d (idx j)))
      (volume.restrict Ω) :=
    Finset.aestronglyMeasurable_sum J.attach (fun j hj => hbaseTerm j hj)
  have hbaseSum : AEStronglyMeasurable
      (fun x => ∑ j ∈ J.attach,
        w j (toSp2.symm x) • u.grad (x + t • d (idx j)))
      (volume.restrict Ω) := by
    have heq : (∑ j ∈ J.attach, fun x =>
        w j (toSp2.symm x) • u.grad (x + t • d (idx j))) =
        (fun x => ∑ j ∈ J.attach,
          w j (toSp2.symm x) • u.grad (x + t • d (idx j))) := by
      funext x
      exact Finset.sum_apply x J.attach _
    rw [← heq]
    exact hbaseSum'
  have hbase : AEStronglyMeasurable (fun x =>
      (∑ j ∈ J.attach,
        w j (toSp2.symm x) • u.grad (x + t • d (idx j))) - u.grad x)
      (volume.restrict Ω) := hbaseSum.sub u.memLp_grad.1
  have hcorrTerm : ∀ j ∈ J.attach, AEStronglyMeasurable
      (fun x => (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x))
      (volume.restrict Ω) := by
    intro j hj
    let V : Set (Sp 2) := (fun x => x + t • d (idx j)) ⁻¹' Ω
    let D : Sp 2 → Sp 2 →L[ℝ] ℝ :=
      fun x => fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x
    have hV : MeasurableSet V := hΩ.measurableSet.preimage
      ((continuous_id.add (continuous_const : Continuous (fun _ : Sp 2 => t • d (idx j)))).measurable)
    have htrans : MemLp (fun x => u.toFun (x + t • d (idx j))) p
        (volume.restrict V) := by
      exact memLp_translate_restrict_preimage hΩ.measurableSet u.memLp
        (t • d (idx j))
    have hDcont : Continuous D := by
      change Continuous (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)))
      exact (((hpw j).2.1.comp toSp2.symm.contDiff).continuous_fderiv
        (by norm_num : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
    have hD : AEStronglyMeasurable D volume := hDcont.aestronglyMeasurable
    have htransProd := aestronglyMeasurable_smulRight_of_memLp_restrict
      hΩ.measurableSet hV htrans hD
    have hDzero : ∀ x ∈ Ω, x ∉ V → D x = 0 := by
      intro x hx hxV
      by_contra hne
      have hxder : x ∈ Function.support
          (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y))) := by
        exact Function.mem_support.mpr (by simpa [D] using hne)
      have hxts : x ∈ tsupport (fun y : Sp 2 => w j (toSp2.symm y)) :=
        support_fderiv_subset ℝ hxder
      have hxw : toSp2.symm x ∈ tsupport (w j) := by
        have hcomp := tsupport_comp_eq_preimage (w j) toSp2.symm.toHomeomorph
        have hx' : x ∈ toSp2.symm.toHomeomorph ⁻¹' tsupport (w j) := by
          rw [← hcomp]
          exact hxts
        exact hx'
      have hxU : x ∈ U (idx j) := by
        have h := (hpw j).2.2 hxw
        simpa using h
      have hxshift := hmove (idx j) x (subset_closure hx) hxU t ht0 ht1
      exact hxV hxshift
    have htrans' : AEStronglyMeasurable
        (fun x => (D x).smulRight (u.toFun (x + t • d (idx j))))
        (volume.restrict Ω) := htransProd hDzero
    have hDΩ : AEStronglyMeasurable D (volume.restrict Ω) := hD.restrict
    have huΩ : AEStronglyMeasurable u.toFun (volume.restrict Ω) := u.memLp.1
    have hself : AEStronglyMeasurable (fun x => (D x).smulRight (u.toFun x))
        (volume.restrict Ω) := by
      exact (ContinuousLinearMap.smulRightL ℝ (Sp 2) (Tgt 3)).continuous₂
        |>.comp_aestronglyMeasurable₂ hDΩ huΩ
    have hsub := htrans'.sub hself
    have heq : (fun x =>
        (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
          (u.toFun (x + t • d (idx j)) - u.toFun x)) =
        (fun x => (D x).smulRight (u.toFun (x + t • d (idx j))) -
          (D x).smulRight (u.toFun x)) := by
      funext x
      ext z i
      simp only [ContinuousLinearMap.smulRight_apply]
      exact mul_sub ((fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x) z)
        (u.toFun (x + t • d (idx j)) i) (u.toFun x i)
    rw [heq]
    exact hsub
  have hcorr' : AEStronglyMeasurable (∑ j ∈ J.attach, fun x =>
      (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x))
      (volume.restrict Ω) :=
    Finset.aestronglyMeasurable_sum J.attach (fun j hj => hcorrTerm j hj)
  have hcorr : AEStronglyMeasurable (fun x => ∑ j ∈ J.attach,
      (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x))
      (volume.restrict Ω) := by
    have heq : (∑ j ∈ J.attach, fun x =>
        (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
          (u.toFun (x + t • d (idx j)) - u.toFun x)) =
        (fun x => ∑ j ∈ J.attach,
          (fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x).smulRight
            (u.toFun (x + t • d (idx j)) - u.toFun x)) := by
      funext x
      exact Finset.sum_apply x J.attach _
    rw [← heq]
    exact hcorr'
  exact ⟨hbase, hcorr⟩

/-- Smooth compactly supported cutoff equal to one on a compact set and zero
outside its prescribed open neighborhood. -/
theorem exists_smooth_compact_cutoff {K U : Set E2}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x ∉ U, χ x = 0) ∧ (∀ x ∈ K, χ x = 1) := by
  classical
  obtain ⟨J, w, hwcd, hwsupp, hsum⟩ :=
    exists_finite_smooth_partition_on_compact hK hU hKU
  let χ : E2 → ℝ := fun x => ∑ i ∈ J.attach, w i x
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · exact contDiff_finset_sum_apply J.attach (fun i x => w i x)
      (fun i hi => (hwcd i).2)
  · have hcs : HasCompactSupport (∑ i ∈ J.attach, w i) :=
      HasCompactSupport.finset_sum (s := J.attach) (f := w) (fun i hi => (hwcd i).1)
    have heq : χ = ∑ i ∈ J.attach, w i := by
      funext x
      simp [χ]
    rw [heq]
    exact hcs
  · intro x hx
    dsimp [χ]
    apply Finset.sum_eq_zero
    intro i hi
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hx (hwsupp i hmem))
  · intro x hx
    exact hsum x hx

/-- Smooth compactly supported cutoff with values in `[0,1]`, equal to one on
the compact set.  The bounded range is useful when multiplying localized
Sobolev data, where the `W1p0` cutoff lemma requires a unit bound. -/
theorem exists_smooth_compact_cutoff_unit {K U : Set E2}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x ∉ U, χ x = 0) ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, χ x = 1) := by
  classical
  obtain ⟨J, b, r, hcover, hb⟩ :=
    exists_finite_smooth_bump_neighborhood_cover hK hU hKU
  let ι := {x : K // x ∈ J}
  letI : Fintype ι := Fintype.ofFinite ι
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let b' : ι → E2 → ℝ := fun i => b i.1
  let w : ι → E2 → ℝ := fun i => finiteBumpWeight Finset.univ b' i
  let χ : E2 → ℝ := fun x => ∑ i ∈ (Finset.univ : Finset ι), w i x
  have hwcd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (w i) := by
    intro i
    exact contDiff_finiteBumpWeight Finset.univ b'
      (fun j => (hb j.1).2.2.2.1) i
  have hwsupp : ∀ i, tsupport (w i) ⊆ U := by
    intro i
    have hsupp : Function.support (w i) ⊆ Function.support (b' i) := by
      intro x hx
      change w i x ≠ 0 at hx
      apply Function.mem_support.mpr
      intro hz
      exact hx (by simp [w, finiteBumpWeight, b', hz])
    calc
      tsupport (w i) ⊆ tsupport (b' i) := by
        change closure (Function.support (w i)) ⊆ closure (Function.support (b' i))
        exact closure_mono hsupp
      _ ⊆ U := (hb i.1).2.1
  have hwcs : ∀ i, HasCompactSupport (w i) := by
    intro i
    have hsupp : Function.support (w i) ⊆ Function.support (b' i) := by
      intro x hx
      change w i x ≠ 0 at hx
      apply Function.mem_support.mpr
      intro hz
      exact hx (by simp [w, finiteBumpWeight, b', hz])
    exact HasCompactSupport.of_support_subset_isCompact (hb i.1).2.2.1
      (hsupp.trans (subset_tsupport _))
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_finset_sum_apply Finset.univ (fun i x => w i x)
      (fun i hi => hwcd i)
  · have hcs : HasCompactSupport (∑ i ∈ (Finset.univ : Finset ι), w i) := by
      apply HasCompactSupport.finset_sum
      intro i hi
      exact hwcs i
    have heq : χ = ∑ i ∈ (Finset.univ : Finset ι), w i := by
      funext x
      simp [χ]
    rw [heq]
    exact hcs
  · let S : Finset ι := Finset.univ
    have hclosed : IsClosed (⋃ i ∈ S, tsupport (w i)) :=
      (S.isCompact_biUnion (fun i hi => (hwcs i).isCompact)).isClosed
    have hsupport : Function.support χ ⊆ ⋃ i ∈ S, tsupport (w i) := by
      intro x hx
      by_contra hnot
      have hz : ∀ i, w i x = 0 := by
        intro i
        have hxi : x ∉ tsupport (w i) := by
          intro hxi
          exact hnot (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hxi⟩)
        by_contra hne
        exact hxi (subset_tsupport (w i)
          (Function.mem_support.mpr (show w i x ≠ 0 by exact hne)))
      exact hx (by simp [χ, S, hz])
    have hts : tsupport χ ⊆ ⋃ i ∈ S, tsupport (w i) := by
      change closure (Function.support χ) ⊆ _
      exact closure_minimal hsupport hclosed
    intro x hx
    rcases Set.mem_iUnion₂.mp (hts hx) with ⟨i, hi, hxi⟩
    exact hwsupp i hxi
  · intro x hx
    dsimp [χ]
    apply Finset.sum_eq_zero
    intro i hi
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hx (hwsupp i hmem))
  · intro x
    have hbRange : ∀ i, b' i x ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      exact (hb i.1).2.2.2.2.1 ⟨x, rfl⟩
    have hwRange : ∀ i, w i x ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      exact finiteBumpWeight_mem_Icc Finset.univ b' i x hbRange
    have hprod0 : 0 ≤ ∏ i ∈ (Finset.univ : Finset ι), (1 - b' i x) := by
      apply Finset.prod_nonneg
      intro i hi
      exact sub_nonneg.mpr (hbRange i).2
    have hprod1 : ∏ i ∈ (Finset.univ : Finset ι), (1 - b' i x) ≤ 1 := by
      apply Finset.prod_le_one
      · intro i hi
        exact sub_nonneg.mpr (hbRange i).2
      · intro i hi
        linarith [(hbRange i).1]
    have hformula := Finset.prod_one_sub_ordered (Finset.univ : Finset ι)
      (fun i => b' i x)
    have hsum : χ x = 1 - ∏ i ∈ (Finset.univ : Finset ι), (1 - b' i x) := by
      dsimp [χ, w, finiteBumpWeight]
      linarith
    rw [hsum]
    exact ⟨by linarith [hprod1], by linarith [hprod0]⟩
  · intro x hx
    have hsome : ∃ i : ι, b' i x = 1 := by
      rcases Set.mem_iUnion₂.mp (hcover hx) with ⟨y, hyJ, hxy⟩
      refine ⟨⟨y, hyJ⟩, ?_⟩
      exact (hb y).2.2.2.2.2 x (Euclidean.ball_subset_closedBall hxy)
    obtain ⟨i, hi⟩ := hsome
    have hsum := sum_finiteBumpWeight_eq_one Finset.univ b' x
      ⟨i, Finset.mem_univ i, hi⟩
    simpa [χ, w] using hsum

/-- Differentiable maps which agree on an open neighborhood have the same
Fréchet derivative there. This lets the localized cutoff products retain the
fixed partition derivatives on the original domain. -/
theorem fderiv_eq_of_eq_on_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f g : E → F}
    {x : E} (hx : x ∈ U) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (heq : ∀ y ∈ U, f y = g y) :
    fderiv ℝ f x = fderiv ℝ g x := by
  have hUevent : ∀ᶠ y : E in 𝓝 x, y ∈ U := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hy
  have hEq : g =ᶠ[𝓝 x] f := hUevent.mono fun y hy => (heq y hy).symm
  have hfg : HasFDerivAt g (fderiv ℝ f x) x :=
    hf.hasFDerivAt.congr_of_eventuallyEq hEq
  exact hfg.unique hg.hasFDerivAt

/-- Multiplying a smooth partition weight by a cutoff that is one on its
closed support over an open domain preserves both the weight and its
derivative throughout that domain. -/
theorem fderiv_eq_mul_cutoff_on_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {w χ : E → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχone : ∀ x ∈ U, x ∈ tsupport w → χ x = 1) :
    ∀ x ∈ U, fderiv ℝ (fun y => χ y * w y) x = fderiv ℝ w x := by
  intro x hx
  have heq : ∀ y ∈ U, χ y * w y = w y := by
    intro y hy
    by_cases hts : y ∈ tsupport w
    · rw [hχone y hy hts, one_mul]
    · have hzero : w y = 0 := by
        by_contra hne
        exact hts (subset_tsupport w (Function.mem_support.mpr hne))
      simp [hzero]
  apply fderiv_eq_of_eq_on_open hU hx
    ((hχ.mul hw).differentiable
      (by norm_num : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
    (hw.differentiable
      (by norm_num : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
  intro y hy
  exact heq y hy

/-- Localize one fixed partition weight by a cutoff supported in the domain of
the inward translate. On the original open domain both the value and the
derivative remain exactly those of the fixed weight. -/
theorem exists_translated_localized_weight {Ω : Set E2}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {a : E2}
    {w : E2 → ℝ} (hwcs : HasCompactSupport w)
    (hwcd : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwbound : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hmove : closure Ω ∩ tsupport w ⊆ (fun x : E2 => x + a) ⁻¹' Ω) :
    ∃ φ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (fun x : E2 => x + a) ⁻¹' Ω ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ω, φ x = w x) ∧
      (∀ x ∈ Ω, fderiv ℝ φ x = fderiv ℝ w x) := by
  let V : Set E2 := (fun x : E2 => x + a) ⁻¹' Ω
  let K : Set E2 := closure Ω ∩ tsupport w
  have hVopen : IsOpen V := hΩ.preimage (continuous_id.add continuous_const)
  have hKcompact : IsCompact K := by
    exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).inter
      hwcs.isCompact
  obtain ⟨χ, hχcd, hχcs, hχts, hχout, hχrange, hχone⟩ :=
    exists_smooth_compact_cutoff_unit hKcompact hVopen hmove
  let φ : E2 → ℝ := fun x => χ x * w x
  have hφcd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    exact hχcd.mul hwcd
  have hφcs : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact hχcs.isCompact
    intro x hx
    rw [Function.support_mul] at hx
    exact subset_tsupport χ hx.1
  have hφts : tsupport φ ⊆ V := by
    exact (tsupport_mul_subset_left).trans hχts
  have heq : ∀ x ∈ Ω, φ x = w x := by
    intro x hx
    by_cases hts : x ∈ tsupport w
    · have hxK : x ∈ K := ⟨subset_closure hx, hts⟩
      simp [φ, hχone x hxK]
    · have hzero : w x = 0 := by
        by_contra hne
        exact hts (subset_tsupport w (Function.mem_support.mpr hne))
      simp [φ, hzero]
  have hderiv := fderiv_eq_mul_cutoff_on_open hΩ hwcd hχcd
    (fun x hx hts => hχone x ⟨subset_closure hx, hts⟩)
  refine ⟨φ, hφcd, hφcs, ?_, ?_, ?_, ?_⟩
  · simpa [V] using hφts
  · intro x
    have hc := hχrange x
    have hw := hwbound x
    constructor
    · exact mul_nonneg hc.1 hw.1
    · exact mul_le_one₀ hc.2 hw.1 hw.2
  · exact heq
  · intro x hx
    simpa [φ] using hderiv x hx

/-- The localized cutoff construction transported from Euclidean coordinates to
the `Sp 2` model used by the Sobolev library. -/
theorem exists_translated_localized_weight_model {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {a : Sp 2}
    {w : E2 → ℝ} (hwcs : HasCompactSupport w)
    (hwcd : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwbound : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hmove : toSp2.symm '' closure Ω ∩ tsupport w ⊆
      (fun y : E2 => y + toSp2.symm a) ⁻¹' (toSp2 ⁻¹' Ω)) :
    ∃ φ : Sp 2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (fun x : Sp 2 => x + a) ⁻¹' Ω ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ω, φ x = w (toSp2.symm x)) ∧
      (∀ x ∈ Ω, fderiv ℝ φ x =
        fderiv ℝ (fun y : Sp 2 => w (toSp2.symm y)) x) := by
  let Ωe : Set E2 := toSp2 ⁻¹' Ω
  have hΩeopen : IsOpen Ωe := hΩ.preimage toSp2.continuous
  have hΩe_eq : Ωe = toSp2.symm '' Ω := by
    ext y
    constructor
    · intro hy
      exact ⟨toSp2 y, hy, toSp2.symm_apply_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have hΩeb : Bornology.IsBounded Ωe := by
    rw [hΩe_eq]
    exact Bornology.IsBounded.image (toSp2.symm : Sp 2 →L[ℝ] E2) hΩb
  have hclosureE : closure Ωe = toSp2.symm '' closure Ω := by
    calc
      closure Ωe = (toSp2.toHomeomorph) ⁻¹' closure Ω := by
        rw [Homeomorph.preimage_closure]
        rfl
      _ = toSp2.symm '' closure Ω := by
        ext y
        constructor
        · intro hy
          exact ⟨toSp2 y, hy, toSp2.symm_apply_apply y⟩
        · rintro ⟨x, hx, rfl⟩
          exact hx
  have hmoveE : closure Ωe ∩ tsupport w ⊆
      (fun y : E2 => y + toSp2.symm a) ⁻¹' Ωe := by
    rw [hclosureE]
    intro y hy
    rcases hy.1 with ⟨x, hx, rfl⟩
    have hmem : toSp2.symm x ∈ toSp2.symm '' closure Ω := ⟨x, hx, rfl⟩
    have h := hmove ⟨hmem, hy.2⟩
    simpa [Ωe] using h
  obtain ⟨φe, hφecd, hφecs, hφets, hφebound, hφeeq, hφeder⟩ :=
    exists_translated_localized_weight hΩeopen hΩeb hwcs hwcd hwbound hmoveE
  let φ : Sp 2 → ℝ := fun x => φe (toSp2.symm x)
  have hφcd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    hφecd.comp toSp2.symm.contDiff
  have hφcs : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hφecs.isCompact.image toSp2.continuous)
    intro x hx
    have hx' : toSp2.symm x ∈ Function.support φe := by
      change φe (toSp2.symm x) ≠ 0 at hx
      exact Function.mem_support.mpr hx
    exact ⟨toSp2.symm x, subset_tsupport φe hx', toSp2.apply_symm_apply x⟩
  have hφts : tsupport φ ⊆ (fun x : Sp 2 => x + a) ⁻¹' Ω := by
    intro x hx
    have hx' : toSp2.symm x ∈ tsupport φe := by
      have hclosed : IsClosed (toSp2 '' tsupport φe) :=
        (hφecs.isCompact.image toSp2.continuous).isClosed
      have hsupport : Function.support φ ⊆ toSp2 '' tsupport φe := by
        intro y hy
        change φe (toSp2.symm y) ≠ 0 at hy
        exact ⟨toSp2.symm y, subset_tsupport φe (Function.mem_support.mpr hy),
          toSp2.apply_symm_apply y⟩
      have hsub : tsupport φ ⊆ toSp2 '' tsupport φe := by
        change closure (Function.support φ) ⊆ _
        exact closure_minimal hsupport hclosed
      rcases hsub hx with ⟨y, hy, hxy⟩
      have hys : y = toSp2.symm x := by
        calc
          y = toSp2.symm (toSp2 y) := (toSp2.symm_apply_apply y).symm
          _ = toSp2.symm x := congrArg toSp2.symm hxy
      simpa [hys] using hy
    have hy := hφets hx'
    change toSp2.symm x + toSp2.symm a ∈ Ωe at hy
    simpa [Ωe, toSp2.map_add] using hy
  have heq : ∀ x ∈ Ω, φ x = w (toSp2.symm x) := by
    intro x hx
    have hxE : toSp2.symm x ∈ Ωe := hx
    exact hφeeq _ hxE
  refine ⟨φ, hφcd, hφcs, hφts, ?_, heq, ?_⟩
  · intro x
    simpa [φ] using hφebound (toSp2.symm x)
  · intro x hx
    exact fderiv_eq_of_eq_on_open hΩ hx
      ((hφcd.differentiable
        (by norm_num : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)) x)
      (((hwcd.comp toSp2.symm.contDiff).differentiable
        (by norm_num : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)) x) heq

/-- Every compact subset of the Sobolev model plane is contained in a cube
centered at the origin. -/
theorem exists_cube_contains_compact {K : Set (Sp 2)} (hK : IsCompact K) :
    ∃ ρ : ℝ, 0 < ρ ∧ K ⊆ cube ρ 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Sp 2)
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R < r := by dsimp [r]; linarith [le_max_left R 0]
  refine ⟨2 * r, by positivity, ?_⟩
  intro x hx
  rw [← Homogenization.ball_eq_cube hr]
  exact Metric.closedBall_subset_ball hRr (hR hx)

/-- The closed support of a scalar field transported through the coordinate
equivalence is exactly the image of its original closed support. -/
theorem tsupport_comp_toSp2_symm {F : Type*} [Zero F] (f : E2 → F) :
    tsupport (fun x : Sp 2 => f (toSp2.symm x)) =
      (toSp2.toHomeomorph) '' tsupport f := by
  have hsupp : Function.support (fun x : Sp 2 => f (toSp2.symm x)) =
      (toSp2.toHomeomorph) '' Function.support f := by
    ext x
    constructor
    · intro hx
      refine ⟨toSp2.symm x, ?_, toSp2.apply_symm_apply x⟩
      exact Function.mem_support.mpr (by
        change f (toSp2.symm x) ≠ 0 at hx
        exact hx)
    · rintro ⟨y, hy, hxy⟩
      apply Function.mem_support.mpr
      have hys : toSp2.symm x = y := by
        have h' := congrArg toSp2.symm hxy
        simpa using h'.symm
      simpa [hys] using (Function.mem_support.mp hy)
  change closure (Function.support (fun x : Sp 2 => f (toSp2.symm x))) = _
  rw [hsupp, ← (toSp2.toHomeomorph).image_closure]
  rfl

/-- A finite sum of localized `W1p0` pairs is again a `W1p0` pair on a
common ambient open set. This is the Sobolev gluing operation needed after
approximating the finitely many translated partition pieces separately. -/
theorem finite_sum_mem_W1p0 {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set (Sp 2)} (s : Finset ι)
    (v : ι → (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2))
    (hv : ∀ i ∈ s, v i ∈ W1p0 p U) :
    (∑ i ∈ s, v i) ∈ W1p0 p U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change ((0 : Sp 2 → Tgt 3), (0 : Sp 2 → Mat 3 2)) ∈ W1p0 p U
      exact Homogenization.zero_mem_W1p0 p U
  | @insert i s hi ih =>
      have hi' : v i ∈ W1p0 p U := hv i (Finset.mem_insert_self i s)
      have hs' : (∑ j ∈ s, v j) ∈ W1p0 p U := by
        apply ih
        intro j hj
        exact hv j (Finset.mem_insert_of_mem hj)
      have hadd := Homogenization.W1p0.add
        (A := U) (B := U) (C := U) subset_rfl subset_rfl hi' hs'
      rw [Finset.sum_insert hi]
      exact hadd


/-- A translated Sobolev piece, multiplied by a smooth cutoff supported in the
translated domain, is a global zero-boundary Sobolev pair. This is the weak
gradient step needed to turn the local inward translations into data to which
`exists_smooth_compact_approx_W1p0` applies. -/
theorem translated_cutoff_mem_W1p0 {Ω U : Set (Sp 2)} {p : ℝ} (hp : 1 ≤ p)
    {u : Sp 2 → Tgt 3} {g : Sp 2 → Mat 3 2}
    (hΩ : IsOpen Ω) (a : Sp 2)
    (hVb : Bornology.IsBounded ((fun x : Sp 2 => x + a) ⁻¹' Ω))
    (hw : MemLp (fun x => u (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp 2 => x + a) ⁻¹' Ω)))
    (hg : MemLp (fun x => g (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp 2 => x + a) ⁻¹' Ω)))
    (hweak : HasWeakGrad Ω u g)
    {φ : Sp 2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφV : tsupport φ ⊆ (fun x : Sp 2 => x + a) ⁻¹' Ω)
    (hφU : ∀ x ∉ U, φ x = 0)
    (hφ1 : ∀ x, |φ x| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hdC : ∀ x, ‖fderiv ℝ φ x‖ ≤ C) :
    ((fun x => φ x • u (x + a)),
      (fun x => φ x • g (x + a) + (fderiv ℝ φ x).smulRight (u (x + a)))) ∈
      W1p0 (ENNReal.ofReal p) U := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hVo : IsOpen ((fun x : Sp 2 => x + a) ⁻¹' Ω) :=
    hΩ.preimage (continuous_id.add continuous_const)
  exact Homogenization.cutoff_mem_W1p0 hVo hVb hw hg (hweak.comp_add_set a)
    hφ hφV hφU hφ1 hC hdC

/-- One inward-translated partition piece is a global `W1p0` pair after
cutting it off inside the translated domain. -/
theorem exists_translated_W1p0_piece {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {a : Sp 2}
    {w : E2 → ℝ} (hwcs : HasCompactSupport w)
    (hwcd : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwbound : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hmove : toSp2.symm '' closure Ω ∩ tsupport w ⊆
      (fun y : E2 => y + toSp2.symm a) ⁻¹' (toSp2 ⁻¹' Ω))
    {p : ℝ} (hp : 1 ≤ p) (u : W1p 2 3 (ENNReal.ofReal p) Ω) :
    ∃ (ρ : ℝ) (φ : Sp 2 → ℝ), 0 < ρ ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (fun x : Sp 2 => x + a) ⁻¹' Ω ∧
      (∀ x ∈ Ω, φ x = w (toSp2.symm x)) ∧
      (∀ x ∈ Ω, fderiv ℝ φ x =
        fderiv ℝ (fun y : Sp 2 => w (toSp2.symm y)) x) ∧
      ((fun x => φ x • u.toFun (x + a),
        fun x => φ x • u.grad (x + a) +
          (fderiv ℝ φ x).smulRight (u.toFun (x + a))) ∈
        W1p0 (ENNReal.ofReal p) (cube ρ 0)) := by
  obtain ⟨φ, hφcd, hφcs, hφV, hφbound, hφeq, hφder⟩ :=
    exists_translated_localized_weight_model hΩ hΩb hwcs hwcd hwbound hmove
  obtain ⟨R, hR⟩ := hφcs.isCompact.isBounded.subset_closedBall (0 : Sp 2)
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R < r := by dsimp [r]; linarith [le_max_left R 0]
  let ρ : ℝ := 2 * r
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hcube : tsupport φ ⊆ cube ρ 0 := by
    intro x hx
    rw [← Homogenization.ball_eq_cube hr]
    exact Metric.closedBall_subset_ball hRr (hR hx)
  have hφU : ∀ x ∉ cube ρ 0, φ x = 0 := by
    intro x hx
    have hts : x ∉ tsupport φ := fun h => hx (hcube h)
    by_contra hne
    exact hts (subset_tsupport φ (Function.mem_support.mpr hne))
  have hφ1 : ∀ x, |φ x| ≤ 1 := by
    intro x
    rw [abs_le]
    exact ⟨by linarith [(hφbound x).1], (hφbound x).2⟩
  obtain ⟨C, hC, hderC⟩ := exists_uniform_fderiv_bound_of_smooth_compact_support
    hφcd hφcs
  have hVb : Bornology.IsBounded ((fun x : Sp 2 => x + a) ⁻¹' Ω) := by
    exact ((IsometryEquiv.addRight a).isometry).antilipschitz.isBounded_preimage hΩb
  have hmem : MemLp (fun x => u.toFun (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp 2 => x + a) ⁻¹' Ω)) :=
    memLp_translate_restrict_preimage hΩ.measurableSet u.memLp a
  have hgrad : MemLp (fun x => u.grad (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp 2 => x + a) ⁻¹' Ω)) :=
    memLp_translate_restrict_preimage hΩ.measurableSet u.memLp_grad a
  have hpair := translated_cutoff_mem_W1p0 hp hΩ a hVb hmem hgrad u.weak
    hφcd hφV hφU hφ1 hC hderC
  exact ⟨ρ, φ, hρ, hφcd, hφcs, hφV, hφeq, hφder, hpair⟩

/-- Assemble finitely many inward-translated pieces into one `W1p0` pair on a
common cube. On Ω, its two components are exactly the partitioned translated
function and the corresponding product-rule gradient. -/
theorem exists_finite_translated_W1p0_sum {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ι : Type*} (s : Finset ι) (a : ι → Sp 2) (w : ι → E2 → ℝ)
    (hwcs : ∀ i ∈ s, HasCompactSupport (w i))
    (hwcd : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (w i))
    (hwbound : ∀ i ∈ s, ∀ x, w i x ∈ Set.Icc (0 : ℝ) 1)
    (hmove : ∀ i ∈ s, toSp2.symm '' closure Ω ∩ tsupport (w i) ⊆
      (fun y : E2 => y + toSp2.symm (a i)) ⁻¹' (toSp2 ⁻¹' Ω))
    {p : ℝ} (hp : 1 ≤ p) (u : W1p 2 3 (ENNReal.ofReal p) Ω) :
    ∃ (ρ : ℝ) (V : (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2)), 0 < ρ ∧
      V ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0) ∧
      (∀ x ∈ Ω, V.1 x = ∑ i ∈ s.attach,
        w i.1 (toSp2.symm x) • u.toFun (x + a i.1)) ∧
      (∀ x ∈ Ω, V.2 x = ∑ i ∈ s.attach,
        (w i.1 (toSp2.symm x) • u.grad (x + a i.1) +
          (fderiv ℝ (fun y : Sp 2 => w i.1 (toSp2.symm y)) x).smulRight
            (u.toFun (x + a i.1)))) := by
  classical
  let ι' := {i // i ∈ s}
  letI : Fintype ι' := Fintype.ofFinite ι'
  let q : ∀ i : ι', ∃ (ρ : ℝ) (φ : Sp 2 → ℝ), 0 < ρ ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (fun x : Sp 2 => x + a i.1) ⁻¹' Ω ∧
      (∀ x ∈ Ω, φ x = w i.1 (toSp2.symm x)) ∧
      (∀ x ∈ Ω, fderiv ℝ φ x =
        fderiv ℝ (fun y : Sp 2 => w i.1 (toSp2.symm y)) x) ∧
      ((fun x => φ x • u.toFun (x + a i.1),
        fun x => φ x • u.grad (x + a i.1) +
          (fderiv ℝ φ x).smulRight (u.toFun (x + a i.1))) ∈
        W1p0 (ENNReal.ofReal p) (cube ρ 0)) := fun i =>
    exists_translated_W1p0_piece hΩ hΩb (a := a i.1) (w := w i.1) (hwcs i.1 i.2)
      (hwcd i.1 i.2) (hwbound i.1 i.2) (hmove i.1 i.2) hp u
  let ρi : ι' → ℝ := fun i => Classical.choose (q i)
  let ψ : ι' → Sp 2 → ℝ := fun i =>
    Classical.choose (Classical.choose_spec (q i))
  have hdata : ∀ i : ι', 0 < ρi i ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ (fun x : Sp 2 => x + a i.1) ⁻¹' Ω ∧
      (∀ x ∈ Ω, ψ i x = w i.1 (toSp2.symm x)) ∧
      (∀ x ∈ Ω, fderiv ℝ (ψ i) x =
        fderiv ℝ (fun y : Sp 2 => w i.1 (toSp2.symm y)) x) ∧
      ((fun x => ψ i x • u.toFun (x + a i.1),
        fun x => ψ i x • u.grad (x + a i.1) +
          (fderiv ℝ (ψ i) x).smulRight (u.toFun (x + a i.1))) ∈
        W1p0 (ENNReal.ofReal p) (cube (ρi i) 0)) := by
    intro i
    dsimp [ψ, ρi]
    exact Classical.choose_spec (Classical.choose_spec (q i))
  let K : Set (Sp 2) := ⋃ i ∈ (Finset.univ : Finset ι'), tsupport (ψ i)
  have hK : IsCompact K := by
    dsimp [K]
    exact Finset.univ.isCompact_biUnion (fun i hi => (hdata i).2.2.1.isCompact)
  obtain ⟨ρ, hρ, hKcube⟩ := exists_cube_contains_compact hK
  let v : ι' → (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2) := fun i =>
    (fun x => ψ i x • u.toFun (x + a i.1),
      fun x => ψ i x • u.grad (x + a i.1) +
        (fderiv ℝ (ψ i) x).smulRight (u.toFun (x + a i.1)))
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hv : ∀ i : ι', v i ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0) := by
    intro i
    obtain ⟨_, _, _, _, _, _, hpair⟩ := hdata i
    change (∀ x ∉ cube (ρi i) 0, _) ∧ _ ∧ _ ∧ _ at hpair
    rcases hpair with ⟨_, hfun, hgrad, hweak⟩
    have hzero : ∀ x ∉ cube ρ 0, (v i).1 x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport (ψ i) := by
        intro hts
        exact hx (hKcube (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hts⟩))
      have hz : ψ i x = 0 := by
        by_contra hne
        exact hnot (subset_tsupport (ψ i) (Function.mem_support.mpr hne))
      simp [v, hz]
    exact ⟨hzero, hfun, hgrad, hweak⟩
  let V : (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2) := ∑ i : ι', v i
  have hVmem : V ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0) := by
    exact finite_sum_mem_W1p0 Finset.univ v (by simpa using hv)
  have hI : (Finset.univ : Finset ι') = s.attach := by
    ext i
    simp [ι']
  refine ⟨ρ, V, hρ, hVmem, ?_, ?_⟩
  · intro x hx
    rw [← hI]
    simp only [V, Finset.sum_apply, Prod.fst_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [v, (hdata i).2.2.2.2.1 x hx]
  · intro x hx
    rw [← hI]
    simp only [V, Finset.sum_apply, Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [v, (hdata i).2.2.2.2.1 x hx,
      (hdata i).2.2.2.2.2.1 x hx]

/-- The function and weak-gradient fields of a `W1p` map admit independent
compactly supported `C∞` approximations in `Lᵖ`.  This is the ambient `Lᵖ`
ingredient for the segment-property argument; it does not identify the second
approximant with the derivative of the first. -/
theorem exists_independent_smooth_lp_approximants
    {Ω : Set (Sp 2)} {p : ℝ≥0∞} (u : W1p 2 3 p Ω)
    (hp : 1 ≤ p) (hpTop : p < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Sp 2 → Tgt 3, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (u.toFun - φ) p (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
    ∃ G : Sp 2 → Mat 3 2, HasCompactSupport G ∧ ContDiff ℝ (⊤ : ℕ∞) G ∧
      eLpNorm (u.grad - G) p (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  have hpne : p ≠ ⊤ := ne_of_lt hpTop
  obtain ⟨φ, hφc, hφs, hφ⟩ :=
    u.memLp.exist_eLpNorm_sub_le hpne hp hε
  obtain ⟨G, hGc, hGs, hG⟩ :=
    u.memLp_grad.exist_eLpNorm_sub_le hpne hp hε
  refine ⟨φ, hφc, hφs, ?_, G, hGc, hGs, ?_⟩
  · simpa [eLpNorm_neg] using hφ
  · simpa [eLpNorm_neg] using hG

/-- The required function-gradient linkage is available for `W1p0` data: direct
convolution gives compactly supported smooth maps, and the derivative is the
convolution of the weak gradient. The two global `Lᵖ` errors can therefore be
made small simultaneously. This is the interior/local model used after
localizing a Sobolev map on a segment-property domain. -/
theorem exists_smooth_compact_approx_W1p0 {p ρ : ℝ} (hp : 1 ≤ p)
    {u : (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2)}
    (hu : u ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Sp 2 → Tgt 3, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.1) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - u.2) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε := by
  let η : ℕ → ContDiffBump (0 : Sp 2) := fun n =>
    Homogenization.halfBump (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 1))
  have hr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    simpa [η, Homogenization.halfBump] using hr
  have hu_mem := hu
  rcases hu with ⟨hzero, huLp, hgLp, hweak⟩
  have hpENN : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hfun := Homogenization.tendsto_eLpNorm_bump_convolution_sub hp huLp hη
  have hgrad := Homogenization.tendsto_eLpNorm_bump_convolution_sub hp hgLp hη
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hfunEv : ∀ᶠ n in atTop,
      eLpNorm ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.1 - u.1)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε :=
    (ENNReal.tendsto_nhds_zero.1 hfun) _ hεpos
  have hgradEv : ∀ᶠ n in atTop,
      eLpNorm ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.2 - u.2)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε :=
    (ENNReal.tendsto_nhds_zero.1 hgrad) _ hεpos
  obtain ⟨n, hnfun, hngrad⟩ := (hfunEv.and hgradEv).exists
  let φ : Sp 2 → Tgt 3 :=
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.1
  have huLoc : LocallyIntegrable u.1 volume := huLp.locallyIntegrable hpENN
  have hφsmooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    exact (η n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (η n).contDiff_normed huLoc
  have hφderiv : fderiv ℝ φ =
      (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.2 := by
    funext x
    exact (Homogenization.W1p0.fderiv_convolution_eq_convolution_grad hp hu_mem (η n) x)
  have hsupp := Homogenization.W1p0.convolution_support_subset_enlarged_cube hzero (η n)
  have hφcs : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isBounded_cube (ρ + 2 * (η n).rOut) (0 : Sp 2)).isCompact_closure
    intro x hx
    by_contra hne
    exact hx (subset_closure (hsupp hne))
  refine ⟨φ, hφcs, hφsmooth, ?_, ?_⟩
  · exact hnfun
  · rw [hφderiv]
    exact hngrad

set_option maxHeartbeats 6000000

/-- If a finite sum of `W1p0` corrections already approximates a Sobolev map
and its weak gradient on the domain, convolution turns that finite sum into a
single compactly supported `C∞` approximant with linked derivatives. This is
the analytic last step after the segment-property localization. -/
theorem exists_smooth_approx_of_finite_W1p0_localization
    {Ω : Set (Sp 2)} {p ρ ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (u : W1p 2 3 (ENNReal.ofReal p) Ω) {n : ℕ}
    (v : Fin n → (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2))
    (hv : ∀ i, v i ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0))
    (hfun : eLpNorm ((∑ i, v i).1 - u.toFun) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2))
    (hgrad : eLpNorm ((∑ i, v i).2 - u.grad) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2)) :
    ∃ φ : Sp 2 → Tgt 3, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - u.grad) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal ε := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal hp⟩
  let V : (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2) := ∑ i, v i
  have hVmem : V ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0) := by
    apply finite_sum_mem_W1p0 Finset.univ v
    intro i hi
    exact hv i
  have hVfun : MemLp V.1 (ENNReal.ofReal p) volume := hVmem.2.1
  have hVgrad : MemLp V.2 (ENNReal.ofReal p) volume := hVmem.2.2.1
  obtain ⟨φ, hφcs, hφcd, hφerr, hφderr⟩ :=
    exists_smooth_compact_approx_W1p0 hp hVmem (half_pos hε)
  have hfun' : eLpNorm (φ - V.1) (ENNReal.ofReal p) (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ eLpNorm (φ - V.1) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (ε / 2) := hφerr
  have hgrad' : eLpNorm (fderiv ℝ φ - V.2) (ENNReal.ofReal p) (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ eLpNorm (fderiv ℝ φ - V.2) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (ε / 2) := hφderr
  have hsplitFun : (fun x => φ x - u.toFun x) =
      (φ - V.1) + (V.1 - u.toFun) := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel_nf
  have hsplitGrad : (fun x => fderiv ℝ φ x - u.grad x) =
      (fderiv ℝ φ - V.2) + (V.2 - u.grad) := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel_nf
  have hpENN : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hφmeas : AEStronglyMeasurable φ (volume.restrict Ω) :=
    hφcd.continuous.aestronglyMeasurable.restrict
  have hVfunMeas : AEStronglyMeasurable V.1 (volume.restrict Ω) := hVfun.1.restrict
  have hVgradMeas : AEStronglyMeasurable V.2 (volume.restrict Ω) := hVgrad.1.restrict
  have huFunMeas : AEStronglyMeasurable u.toFun (volume.restrict Ω) := u.memLp.1
  have huGradMeas : AEStronglyMeasurable u.grad (volume.restrict Ω) := u.memLp_grad.1
  have hφderivCont : Continuous (fderiv ℝ φ) :=
    hφcd.continuous_fderiv
      (by norm_num : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hφderivMeas : AEStronglyMeasurable (fderiv ℝ φ) (volume.restrict Ω) :=
    hφderivCont.aestronglyMeasurable.restrict
  have hgradFirstMeas : AEStronglyMeasurable
      (fun x => fderiv ℝ φ x - V.2 x) (volume.restrict Ω) :=
    hφderivMeas.sub hVgradMeas
  have hgradSecondMeas : AEStronglyMeasurable
      (fun x => V.2 x - u.grad x) (volume.restrict Ω) :=
    hVgradMeas.sub huGradMeas
  have hfunBound : eLpNorm ((φ - V.1) + (V.1 - u.toFun))
      (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ eLpNorm (φ - V.1) (ENNReal.ofReal p) (volume.restrict Ω) +
          eLpNorm (V.1 - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) :=
        MeasureTheory.eLpNorm_add_le
          (f := fun x => φ x - V.1 x) (g := fun x => V.1 x - u.toFun x)
          (hφmeas.sub hVfunMeas) (hVfunMeas.sub huFunMeas) hpENN
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hfun' hfun
      _ = ENNReal.ofReal ε := by
        have hhalf : 0 ≤ ε / 2 := div_nonneg hε.le (by norm_num)
        rw [← ENNReal.ofReal_add hhalf hhalf]
        rw [show ε / 2 + ε / 2 = ε by ring]
  have hgradBound : eLpNorm ((fderiv ℝ φ - V.2) + (V.2 - u.grad))
      (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ eLpNorm (fderiv ℝ φ - V.2) (ENNReal.ofReal p) (volume.restrict Ω) +
          eLpNorm (V.2 - u.grad) (ENNReal.ofReal p) (volume.restrict Ω) :=
        MeasureTheory.eLpNorm_add_le
          (f := fun x => fderiv ℝ φ x - V.2 x) (g := fun x => V.2 x - u.grad x)
          hgradFirstMeas hgradSecondMeas hpENN
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hgrad' hgrad
      _ = ENNReal.ofReal ε := by
        have hhalf : 0 ≤ ε / 2 := div_nonneg hε.le (by norm_num)
        rw [← ENNReal.ofReal_add hhalf hhalf]
        rw [show ε / 2 + ε / 2 = ε by ring]
  refine ⟨φ, hφcs, hφcd, ?_, ?_⟩
  · change eLpNorm (fun x => φ x - u.toFun x)
      (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε
    rw [hsplitFun]
    exact hfunBound
  · change eLpNorm (fun x => fderiv ℝ φ x - u.grad x)
      (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε
    rw [hsplitGrad]
    exact hgradBound

/-- Linked smooth compactly supported approximation on a bounded open domain
with the segment property. The values, weak gradients, and differentiated
partition weights are first localized by inward translations; the resulting
finite `W1p0` sum is then mollified. -/
theorem exists_smooth_compact_approx_w1p_segment
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hseg : SegmentProperty Ω) {p : ℝ} (hp : 1 ≤ p)
    (u : W1p 2 3 (ENNReal.ofReal p) Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Sp 2 → Tgt 3, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - u.grad) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal ε := by
  classical
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp' : 1 ≤ p' := by
    dsimp [p']
    simpa using ENNReal.ofReal_le_ofReal hp
  have hpTop' : p' ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨I, U, d, J, idx, w, hUopen, hcover, hmove, hpw, hsum,
      hfun, hgrad, hcorr⟩ :=
    exists_segment_partition_w1p_fields_approximation hΩ hbounded hseg
      hp' hpTop' u
  let A := {x : toSp2.symm '' closure Ω // x ∈ J}
  let w0 : A → Sp 2 → ℝ := fun j x => w j (toSp2.symm x)
  let D0 : A → Sp 2 → Sp 2 →L[ℝ] ℝ := fun j x =>
    fderiv ℝ (fun y : Sp 2 => w j (toSp2.symm y)) x
  let f0 : A → ℝ → Sp 2 → Tgt 3 := fun j t x =>
    u.toFun (x + t • d (idx j))
  let g0 : A → ℝ → Sp 2 → Sp 2 →L[ℝ] Tgt 3 := fun j t x =>
    u.grad (x + t • d (idx j))
  have hD0 : ∀ᵐ x ∂volume.restrict Ω, ∑ j ∈ J.attach, D0 j x = 0 := by
    apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
    filter_upwards [] with x hx
    exact sum_fderiv_transformed_segment_partition_eq_zero hΩ w
      (fun j => (hpw j).2.2.1) hsum x hx
  have hbase : Tendsto (fun t : ℝ => eLpNorm
      (fun x => (∑ j ∈ J.attach, w0 j x • g0 j t x) - u.grad x)
      p' (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0) := by
    simpa [w0, g0, p'] using hgrad
  have hcorr' : Tendsto (fun t : ℝ => eLpNorm
      (fun x => ∑ j ∈ J.attach,
        (D0 j x).smulRight (f0 j t x - u.toFun x)) p'
      (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0) := by
    simpa [D0, f0, p'] using hcorr
  have hmeas := eventually_partition_gradient_errors_aestronglyMeasurable
    hΩ u idx w hmove (fun j => ⟨(hpw j).2.1, (hpw j).2.2.1, (hpw j).2.2.2.1⟩)
  have hbaseMeas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x => (∑ j ∈ J.attach, w0 j x • g0 j t x) - u.grad x)
      (volume.restrict Ω) := by
    filter_upwards [hmeas] with t ht
    simpa [w0, g0] using ht.1
  have hcorrMeas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x => ∑ j ∈ J.attach,
        (D0 j x).smulRight (f0 j t x - u.toFun x))
      (volume.restrict Ω) := by
    filter_upwards [hmeas] with t ht
    simpa [D0, f0] using ht.2
  have hgradTotal := tendsto_eLpNorm_partition_gradient_error_eventually_meas
    (volume.restrict Ω) hp' J.attach w0 D0 (𝓝[>] (0 : ℝ)) f0 g0
    u.toFun u.grad hD0 hbase hcorr' hbaseMeas hcorrMeas
  have hfunSmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => (∑ j ∈ J.attach,
        w j (toSp2.symm x) • u.toFun (x + t • d (idx j))) - u.toFun x)
        p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) := by
    have hpos : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    exact (ENNReal.tendsto_nhds_zero.mp (by simpa [p'] using hfun))
      _ hpos
  have hgradSmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => (∑ j ∈ J.attach,
        w0 j x • g0 j t x) +
          (∑ j ∈ J.attach, (D0 j x).smulRight (f0 j t x)) - u.grad x)
        p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) := by
    have hpos : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    exact (ENNReal.tendsto_nhds_zero.mp hgradTotal) _ hpos
  have hsmallStep : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => (∑ j ∈ J.attach,
        w j (toSp2.symm x) • u.toFun (x + t • d (idx j))) - u.toFun x)
        p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) ∧
      eLpNorm (fun x => (∑ j ∈ J.attach,
        w0 j x • g0 j t x) +
          (∑ j ∈ J.attach, (D0 j x).smulRight (f0 j t x)) - u.grad x)
        p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) ∧ 0 < t ∧ t < 1 := by
    have htlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hfunSmall, hgradSmall, self_mem_nhdsWithin, htlt]
      with t hf hg ht0 ht1
    exact ⟨hf, hg, ht0, ht1⟩
  obtain ⟨t, htfun, htgrad, ht0, ht1⟩ := hsmallStep.exists
  let a : toSp2.symm '' closure Ω → Sp 2 := fun j =>
    if hj : j ∈ J then t • d (idx ⟨j, hj⟩) else 0
  let wTotal : (toSp2.symm '' closure Ω) → E2 → ℝ := fun j =>
    if hj : j ∈ J then w ⟨j, hj⟩ else 0
  have hwcs : ∀ j ∈ J, HasCompactSupport (wTotal j) := by
    intro j hj
    simpa [wTotal, hj] using (hpw ⟨j, hj⟩).2.1
  have hwcd : ∀ j ∈ J, ContDiff ℝ (⊤ : ℕ∞) (wTotal j) := by
    intro j hj
    simpa [wTotal, hj] using (hpw ⟨j, hj⟩).2.2.1
  have hwbound : ∀ j ∈ J, ∀ x, wTotal j x ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj x
    simpa [wTotal, hj] using (hpw ⟨j, hj⟩).2.2.2.2 x
  have hmove' : ∀ j ∈ J,
      toSp2.symm '' closure Ω ∩ tsupport (wTotal j) ⊆
        (fun y : E2 => y + toSp2.symm (a j)) ⁻¹' (toSp2 ⁻¹' Ω) := by
    intro j hj z hz
    rcases hz with ⟨⟨x, hx, rfl⟩, hzts⟩
    have hxU : x ∈ U (idx ⟨j, hj⟩) := by
      have h := (hpw ⟨j, hj⟩).2.2.2.1 (by simpa [wTotal, hj] using hzts)
      simpa using h
    have hpush := hmove (idx ⟨j, hj⟩) x hx hxU t ht0 ht1
    change toSp2 (toSp2.symm x + toSp2.symm (a j)) ∈ Ω
    simpa [a, hj, map_add] using hpush
  obtain ⟨ρ, V, hρ, hVmem, hVfun, hVgrad⟩ :=
    exists_finite_translated_W1p0_sum hΩ hbounded J a wTotal hwcs hwcd hwbound
      hmove' hp u
  let v : Fin 1 → (Sp 2 → Tgt 3) × (Sp 2 → Mat 3 2) := fun _ => V
  have hv : ∀ i, v i ∈ W1p0 p' (cube ρ 0) := by
    intro i
    exact hVmem
  have hsumv : (∑ i : Fin 1, v i) = V := by
    simp [v]
  have hVfunErr : eLpNorm (V.1 - u.toFun) p' (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 2) := by
    have heq : (fun x => V.1 x - u.toFun x) =ᵐ[volume.restrict Ω]
        (fun x => (∑ j ∈ J.attach,
          w j (toSp2.symm x) • u.toFun (x + t • d (idx j))) - u.toFun x) := by
      apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
      filter_upwards [] with x hx
      have hval := hVfun x hx
      convert congrArg (fun z : Tgt 3 => z - u.toFun x) hval using 1 <;>
        simp [a, wTotal]
    change eLpNorm (fun x => V.1 x - u.toFun x) p' (volume.restrict Ω) ≤ _
    rw [eLpNorm_congr_ae heq]
    exact htfun
  have hVgradErr : eLpNorm (V.2 - u.grad) p' (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 2) := by
    have heq : (fun x => V.2 x - u.grad x) =ᵐ[volume.restrict Ω]
        (fun x => (∑ j ∈ J.attach,
          w0 j x • g0 j t x) +
          (∑ j ∈ J.attach, (D0 j x).smulRight (f0 j t x)) -
          u.grad x) := by
      apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
      filter_upwards [] with x hx
      have hxΩ : x ∈ Ω := hx
      have hVgrad' : V.2 x =
          (∑ j ∈ J.attach, w0 j x • g0 j t x) +
            ∑ j ∈ J.attach, (D0 j x).smulRight (f0 j t x) := by
        simpa [w0, g0, D0, f0, a, wTotal, Finset.sum_add_distrib] using
          hVgrad x hxΩ
      rw [hVgrad']
    change eLpNorm (fun x => V.2 x - u.grad x) p' (volume.restrict Ω) ≤ _
    rw [eLpNorm_congr_ae heq]
    exact htgrad
  have hfunSum : eLpNorm ((∑ i : Fin 1, v i).1 - u.toFun) p'
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) := by
    simpa [hsumv] using hVfunErr
  have hgradSum : eLpNorm ((∑ i : Fin 1, v i).2 - u.grad) p'
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) := by
    simpa [hsumv] using hVgradErr
  exact exists_smooth_approx_of_finite_W1p0_localization hp hε u v hv hfunSum hgradSum

/-- Adams' smooth density conclusion for bounded Lipschitz plane domains,
with the derivatives of the approximants linked to their values. -/
theorem exists_smooth_compact_sequence_w1p_lipschitz
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hLip : IsLipschitzDomain Ω) {p : ℝ} (hp : 1 ≤ p)
    (u : W1p 2 3 (ENNReal.ofReal p) Ω) :
    ∃ φ : ℕ → Sp 2 → Tgt 3,
      (∀ n, HasCompactSupport (φ n) ∧ ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u.toFun) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - u.grad) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have happrox : ∀ n, ∃ φ : Sp 2 → Tgt 3,
      HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (ε n) ∧
      eLpNorm (fderiv ℝ φ - u.grad) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (ε n) := by
    intro n
    exact exists_smooth_compact_approx_w1p_segment hΩ hbounded
      (lipschitzDomain_segmentProperty hLip) hp u (hεpos n)
  choose φ hφ using happrox
  have hεtendsto : Tendsto ε atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [ε, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hENN : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hεtendsto
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hφ n).1, (hφ n).2.1⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp hENN) δ hδ] with n hn
    exact (hφ n).2.2.1.trans hn
  · rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp hENN) δ hδ] with n hn
    exact (hφ n).2.2.2.trans hn




set_option maxHeartbeats 200000

end

end BenBelgacemBennequin
