import BenBelgacemBennequin.IntroPWAAssembly
import Homogenization.PwAffineInterp
import BenBelgacemBennequin.GESmoothDensity

/-! Weak recovery for piecewise-affine targets. This is the diagonal stage after finite patch
gluing: the small uniform amplitude makes the function component weakly null, while
integration by parts plus coercivity handles the gradients. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Convolution
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- Translation is strongly continuous in `Lᵖ` on every finite-dimensional
Euclidean space `Sp N`; this is the analytic input for the inward partition
approximation in arbitrary dimension. -/
theorem tendsto_eLpNorm_translate_sub_generic {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {F : Type*}
    [NormedAddCommGroup F] {g : Sp N → F}
    (hg : MemLp g p volume) :
    Tendsto (fun a : Sp N => eLpNorm (fun x => g (x + a) - g x) p volume)
      (𝓝 0) (𝓝 0) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  letI : Fact (p ≠ ⊤) := ⟨hpTop⟩
  let f : Lp F p volume := hg.toLp g
  have hact : Continuous (fun a : Sp N => DomAddAct.mk a +ᵥ f) := by
    exact continuous_vadd.comp (DomAddAct.continuous_mk.prodMk continuous_const)
  have hpair : Continuous (fun a : Sp N => (DomAddAct.mk a +ᵥ f, f)) :=
    hact.prodMk (continuous_const : Continuous (fun _ : Sp N => f))
  have hdist : Tendsto (fun a : Sp N => edist (DomAddAct.mk a +ᵥ f) f)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : Sp N => edist (DomAddAct.mk a +ᵥ f) f) :=
      continuous_edist.comp hpair
    simpa using hc.tendsto (0 : Sp N)
  have heq (a : Sp N) :
      eLpNorm (fun x => g (x + a) - g x) p volume =
        edist (DomAddAct.mk a +ᵥ f) f := by
    rw [show (fun x => g (x + a) - g x) = (fun x => g (a + x) - g x) by
      funext x
      rw [add_comm x a]]
    rw [DomAddAct.mk_vadd_toLp a hg, Lp.edist_toLp_toLp]
    rfl
  simpa [heq] using hdist

/-- A bounded scalar weight preserves strong continuity of translations in
`Lᵖ`, in any finite Euclidean dimension. -/
theorem tendsto_eLpNorm_cutoff_translate_sub_generic {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Sp N → F}
    (hg : MemLp g p volume) (w : Sp N → ℝ)
    (hw : ∀ x, |w x| ≤ 1) :
    Tendsto (fun a : Sp N =>
      eLpNorm (fun x => w x • (g (x + a) - g x)) p volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hbase := (ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_translate_sub_generic hp hpTop hg)) ε hε
  filter_upwards [hbase] with a ha
  exact (eLpNorm_mono fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw x)).trans ha

/-- `Lᵖ` estimate for a finite sum of weighted fields, independent of the
dimension of the domain. -/
theorem eLpNorm_finset_weighted_sum_le_generic {N : ℕ} {ι : Type*}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (w : ι → Sp N → ℝ) (g : ι → Sp N → F)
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

/-- A finite weighted sum of inward translations converges strongly in `Lᵖ`
on an arbitrary measurable domain. -/
theorem tendsto_eLpNorm_finite_weighted_inward_translation_sub_generic
    {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Sp N → F} (hg : MemLp g p (volume.restrict Ω))
    {ι : Type*} (s : Finset ι) (w : ι → Sp N → ℝ) (d : ι → Sp N)
    (hw : ∀ i ∈ s, ∀ x, |w i x| ≤ 1)
    (hwc : ∀ i ∈ s, Continuous (w i))
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ i ∈ s,
      w i x ≠ 0 → x + t • d i ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => ∑ i ∈ s, w i x • (g (x + t • d i) - g x)) p
      (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let G : Sp N → F := Ω.indicator g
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
      exact (tendsto_eLpNorm_cutoff_translate_sub_generic hp hpTop hG
        (w i) (hw i hi)).comp hmap0
    simpa using tendsto_finset_sum s hterms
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
          (fun x : Sp N => x + t • d i) volume volume :=
        (MeasureTheory.measurePreserving_add_right volume (t • d i)).quasiMeasurePreserving
      exact hG.1.comp_quasiMeasurePreserving hpres
    exact (hwc i hi).aestronglyMeasurable.smul (hshift.sub hG.1)
  have heq : (fun x => ∑ i ∈ s, w i x • (g (x + t • d i) - g x)) =ᵐ[
      volume.restrict Ω] (fun x => ∑ i ∈ s,
        w i x • (G (x + t • d i) - G x)) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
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
      eLpNorm_finset_weighted_sum_le_generic s w _ hmeas
    _ ≤ ε := ht

/-- If the finite weights sum to one on the domain, the weighted inward
translations themselves converge to the original field in `Lᵖ`. -/
theorem tendsto_eLpNorm_inward_partition_approximation_sub_generic
    {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Sp N → F} (hg : MemLp g p (volume.restrict Ω))
    {ι : Type*} (s : Finset ι) (w : ι → Sp N → ℝ) (d : ι → Sp N)
    (hw : ∀ i ∈ s, ∀ x, |w i x| ≤ 1)
    (hwc : ∀ i ∈ s, Continuous (w i))
    (hsum : ∀ x ∈ Ω, ∑ i ∈ s, w i x = 1)
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ i ∈ s,
      w i x ≠ 0 → x + t • d i ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => (∑ i ∈ s, w i x • g (x + t • d i)) - g x) p
      (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hdiff := tendsto_eLpNorm_finite_weighted_inward_translation_sub_generic
    hp hpTop hΩ hg s w d hw hwc hsupport
  have heq (t : ℝ) :
      (fun x => (∑ i ∈ s, w i x • g (x + t • d i)) - g x) =ᵐ[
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

/-- A continuous, uniformly bounded family of linear maps preserves inward
translation convergence in `Lᵖ`, in arbitrary finite dimension. -/
theorem tendsto_eLpNorm_bounded_operator_translate_sub_generic
    {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Sp N → F} (hg : MemLp g p (volume.restrict Ω))
    (T : Sp N → F →L[ℝ] G) (hT : Continuous T) {C : ℝ} (hC : 0 < C)
    (hTbound : ∀ x, ‖T x‖ ≤ C) {d : Sp N}
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Ω, T x ≠ 0 → x + t • d ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => T x (g (x + t • d) - g x)) p (volume.restrict Ω))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let G₀ : Sp N → F := Ω.indicator g
  have hG₀ : MemLp G₀ p volume :=
    (MeasureTheory.memLp_indicator_iff_restrict hΩ).2 hg
  let χ : Sp N → ℝ := fun x => ‖T x‖ / C
  have hχcont : Continuous χ := (continuous_norm.comp hT).div_const C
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
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbase := (tendsto_eLpNorm_cutoff_translate_sub_generic hp hpTop hG₀
    χ hχbound).comp hmap
  have hmul : Tendsto (fun t : ℝ => ‖C‖ₑ * eLpNorm
      (fun x => χ x • (G₀ (x + t • d) - G₀ x)) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hfinite : ‖C‖ₑ ≠ ∞ := by simp
    simpa using (ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hbase (Or.inr hfinite))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hev := (ENNReal.tendsto_nhds_zero.mp hmul) ε hε
  filter_upwards [hev, hχsupport, hsupport] with t hsmall hχs hTs
  have heq : (fun x => T x (g (x + t • d) - g x)) =ᵐ[
      volume.restrict Ω] (fun x => T x (G₀ (x + t • d) - G₀ x)) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ).2
    filter_upwards [] with x hx
    by_cases hTx : T x = 0
    · simp [hTx]
    · have hxin : x + t • d ∈ Ω := hTs x hx hTx
      simp [G₀, hx, hxin]
  have hle : eLpNorm (fun x => T x (G₀ (x + t • d) - G₀ x)) p
      (volume.restrict Ω) ≤ ‖C‖ₑ * eLpNorm
        (fun x => χ x • (G₀ (x + t • d) - G₀ x)) p volume := by
    rw [← eLpNorm_norm]
    calc
      eLpNorm (fun x => ‖T x (G₀ (x + t • d) - G₀ x)‖) p
          (volume.restrict Ω) ≤
        eLpNorm (fun x => C * ‖χ x • (G₀ (x + t • d) - G₀ x)‖) p
          (volume.restrict Ω) := by
            apply eLpNorm_mono
            intro x
            have hnonneg₁ : 0 ≤ ‖T x (G₀ (x + t • d) - G₀ x)‖ := norm_nonneg _
            have hnonneg₂ : 0 ≤ C * ‖χ x • (G₀ (x + t • d) - G₀ x)‖ :=
              mul_nonneg hC.le (norm_nonneg _)
            rw [Real.norm_eq_abs, abs_of_nonneg hnonneg₁,
              Real.norm_eq_abs, abs_of_nonneg hnonneg₂]
            calc
              ‖T x (G₀ (x + t • d) - G₀ x)‖ ≤
                  ‖T x‖ * ‖G₀ (x + t • d) - G₀ x‖ := (T x).le_opNorm _
              _ = C * ‖χ x • (G₀ (x + t • d) - G₀ x)‖ := by
                rw [norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (div_nonneg (norm_nonneg _) hC.le)]
                field_simp [χ]
      _ = ‖C‖ₑ * eLpNorm
          (fun x => χ x • (G₀ (x + t • d) - G₀ x)) p (volume.restrict Ω) := by
            rw [show (fun x => C * ‖χ x • (G₀ (x + t • d) - G₀ x)‖) =
                C • (fun x => ‖χ x • (G₀ (x + t • d) - G₀ x)‖) by
                  funext x
                  simp]
            rw [eLpNorm_const_smul, eLpNorm_norm]
      _ ≤ ‖C‖ₑ * eLpNorm
          (fun x => χ x • (G₀ (x + t • d) - G₀ x)) p volume := by
            exact mul_le_mul_of_nonneg_left
              (eLpNorm_mono_measure _ Measure.restrict_le_self) (by simp)
  have htarget : eLpNorm (fun x => T x (g (x + t • d) - g x)) p
      (volume.restrict Ω) ≤ ‖C‖ₑ * eLpNorm
        (fun x => χ x • (G₀ (x + t • d) - G₀ x)) p volume := by
    rw [eLpNorm_congr_ae heq]
    exact hle
  exact htarget.trans hsmall

/-- A finite sum of bounded operator corrections converges to zero in `Lᵖ`;
each term may have its own inward direction. -/
theorem tendsto_eLpNorm_finite_bounded_operator_translation_sub_generic
    {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Sp N → F} (hg : MemLp g p (volume.restrict Ω))
    {ι : Type*} (s : Finset ι) (T : ι → Sp N → F →L[ℝ] G)
    (hT : ∀ i ∈ s, Continuous (T i)) (C : ι → ℝ)
    (hC : ∀ i ∈ s, 0 < C i)
    (hTbound : ∀ i ∈ s, ∀ x, ‖T i x‖ ≤ C i)
    (d : ι → Sp N)
    (hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ i ∈ s,
      T i x ≠ 0 → x + t • d i ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm
      (fun x => ∑ i ∈ s, T i x (g (x + t • d i) - g x)) p
      (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let G₀ : Sp N → F := Ω.indicator g
  have hG₀ : MemLp G₀ p volume :=
    (MeasureTheory.memLp_indicator_iff_restrict hΩ).2 hg
  have hG₀univ : MemLp G₀ p (volume.restrict Set.univ) := by simpa using hG₀
  have hterms : ∀ i ∈ s, Tendsto
      (fun t : ℝ => eLpNorm
        (fun x => T i x (G₀ (x + t • d i) - G₀ x)) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro i hi
    have hsup : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∀ x ∈ Set.univ, T i x ≠ 0 → x + t • d i ∈ Set.univ :=
      Filter.Eventually.of_forall fun _ _ _ _ => Set.mem_univ _
    have h := tendsto_eLpNorm_bounded_operator_translate_sub_generic hp hpTop
      MeasurableSet.univ hG₀univ (T i) (hT i hi) (hC i hi) (hTbound i hi)
      (d := d i) hsup
    simpa using h
  have hsumNorm : Tendsto
      (fun t : ℝ => ∑ i ∈ s, eLpNorm
        (fun x => T i x (G₀ (x + t • d i) - G₀ x)) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_finset_sum s hterms
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hsmall := (ENNReal.tendsto_nhds_zero.mp hsumNorm) ε hε
  filter_upwards [hsmall, hsupport] with t ht hst
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hshift : ∀ i ∈ s, AEStronglyMeasurable
      (fun x => G₀ (x + t • d i) - G₀ x) volume := by
    intro i hi
    have hpres : MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : Sp N => x + t • d i) volume volume :=
      (MeasureTheory.measurePreserving_add_right volume (t • d i)).quasiMeasurePreserving
    exact hG₀.1.comp_quasiMeasurePreserving hpres |>.sub hG₀.1
  let eval : (F →L[ℝ] G) →L[ℝ] F →L[ℝ] G :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ G)
  have hmeas : ∀ i ∈ s, AEStronglyMeasurable
      (fun x => T i x (G₀ (x + t • d i) - G₀ x)) volume := by
    intro i hi
    exact eval.aestronglyMeasurable_comp₂ (hT i hi).aestronglyMeasurable
      (hshift i hi)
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
        eLpNorm (fun x => ∑ i ∈ s, T i x (G₀ (x + t • d i) - G₀ x)) p volume =
            eLpNorm (∑ i ∈ s, fun x => T i x (G₀ (x + t • d i) - G₀ x)) p volume := by
          congr 1
          funext x
          simp
        _ ≤ ∑ i ∈ s, eLpNorm
            (fun x => T i x (G₀ (x + t • d i) - G₀ x)) p volume :=
          eLpNorm_sum_le hmeas Fact.out
    _ ≤ ε := ht

/-- Restricting a translated `Lᵖ` field to the preimage of its measurable
domain preserves `MemLp`, in every finite dimension. -/
theorem memLp_translate_restrict_preimage_generic {N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {F : Type*}
    [NormedAddCommGroup F] {g : Sp N → F}
    (hg : MemLp g p (volume.restrict Ω)) (a : Sp N) :
    MemLp (fun x => g (x + a)) p
      (volume.restrict ((fun x : Sp N => x + a) ⁻¹' Ω)) := by
  let G : Sp N → F := Ω.indicator g
  have hG : MemLp G p volume := (MeasureTheory.memLp_indicator_iff_restrict hΩ).2 hg
  have hshift : MemLp (fun x => G (x + a)) p volume :=
    hG.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume a)
  let V : Set (Sp N) := (fun x : Sp N => x + a) ⁻¹' Ω
  have hV : MeasurableSet V :=
    hΩ.preimage (continuous_id.add continuous_const).measurable
  have heq : (fun x => G (x + a)) =ᵐ[volume.restrict V]
      (fun x => g (x + a)) := by
    apply (MeasureTheory.ae_restrict_iff' hV).2
    filter_upwards [] with x hx
    change x + a ∈ Ω at hx
    simp [G, hx]
  exact (MeasureTheory.memLp_congr_ae heq).mp (hshift.restrict V)

/-- A measurable scalar weight supported where a translated point lies in `V`
turns a merely `Lᵖ` field on `V` into an a.e.-strongly measurable product on `Ω`. -/
theorem aestronglyMeasurable_smul_of_memLp_restrict_generic
    {N : ℕ} {p : ℝ≥0∞} {Ω V : Set (Sp N)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΩ : MeasurableSet Ω) (hV : MeasurableSet V) {g : Sp N → F}
    (hg : MemLp g p (volume.restrict V)) {w : Sp N → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hsupp : ∀ x ∈ Ω, w x ≠ 0 → x ∈ V) :
    AEStronglyMeasurable (fun x => w x • g x) (volume.restrict Ω) := by
  let G : Sp N → F := V.indicator g
  have hG : MemLp G p volume := (MeasureTheory.memLp_indicator_iff_restrict hV).2 hg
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

/-- A measurable covector field supported where a translated value is defined acts on that
value to give an a.e.-strongly measurable `smulRight` field in arbitrary finite dimension. -/
theorem aestronglyMeasurable_smulRight_of_memLp_restrict_generic
    {N m : ℕ} {p : ℝ≥0∞} {Ω V : Set (Sp N)}
    (hΩ : MeasurableSet Ω) (hV : MeasurableSet V) {g : Sp N → Tgt m}
    (hg : MemLp g p (volume.restrict V))
    {D : Sp N → Sp N →L[ℝ] ℝ}
    (hD : AEStronglyMeasurable D volume)
    (hsupp : ∀ x ∈ Ω, x ∉ V → D x = 0) :
    AEStronglyMeasurable (fun x => (D x).smulRight (g x))
      (volume.restrict Ω) := by
  let G : Sp N → Tgt m := V.indicator g
  have hG : MemLp G p volume :=
    (MeasureTheory.memLp_indicator_iff_restrict hV).2 hg
  have hprod : AEStronglyMeasurable
      (fun x => (D x).smulRight (G x)) volume := by
    exact (ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).continuous₂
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

/-- For a finite smooth partition with inward translations, both the translated-gradient error
and its differentiated-weight correction are measurable for all sufficiently small positive
translation parameters, in arbitrary finite dimension. -/
theorem eventually_partition_gradient_errors_aestronglyMeasurable_generic
    {N m : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    (u : W1p N m p Ω)
    {U : {x // x ∈ closure Ω} → Set (Sp N)}
    {d : {x // x ∈ closure Ω} → Sp N}
    {J : Finset {x // x ∈ closure Ω}}
    (idx : {x : {x // x ∈ closure Ω} // x ∈ J} → {x // x ∈ closure Ω})
    (w : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → ℝ)
    (hmove : ∀ i, ∀ z ∈ closure Ω, z ∈ U i → ∀ t : ℝ,
      0 < t → t < 1 → z + t • d i ∈ Ω)
    (hpw : ∀ j, HasCompactSupport (w j) ∧ ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
      tsupport (w j) ⊆ U (idx j)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => (∑ j ∈ J.attach,
        w j x • u.grad (x + t • d (idx j))) - u.grad x)
          (volume.restrict Ω) ∧
      AEStronglyMeasurable (fun x => ∑ j ∈ J.attach,
        (fderiv ℝ (w j) x).smulRight
          (u.toFun (x + t • d (idx j)) - u.toFun x))
          (volume.restrict Ω) := by
  classical
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
    with t ht1 ht0
  have hbaseTerm : ∀ j ∈ J.attach, AEStronglyMeasurable
      (fun x => w j x • u.grad (x + t • d (idx j)))
      (volume.restrict Ω) := by
    intro j hj
    let V : Set (Sp N) := (fun x => x + t • d (idx j)) ⁻¹' Ω
    have hV : MeasurableSet V := hΩ.measurableSet.preimage
      ((continuous_id.add (continuous_const : Continuous (fun _ : Sp N => t • d (idx j)))).measurable)
    have htrans : MemLp (fun x => u.grad (x + t • d (idx j))) p
        (volume.restrict V) :=
      memLp_translate_restrict_preimage_generic hΩ.measurableSet u.memLp_grad
        (t • d (idx j))
    have hw : AEStronglyMeasurable (w j) volume :=
      (hpw j).2.1.continuous.aestronglyMeasurable
    apply aestronglyMeasurable_smul_of_memLp_restrict_generic
      hΩ.measurableSet hV htrans hw
    intro x hx hne
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hxSupport : x ∈ tsupport (w j) :=
      subset_closure (Function.mem_support.mpr hne)
    have hxU : x ∈ U (idx j) := (hpw j).2.2 hxSupport
    exact hmove (idx j) x hxcl hxU t ht0 ht1
  have hbaseSum' : AEStronglyMeasurable
      (∑ j ∈ J.attach, fun x => w j x • u.grad (x + t • d (idx j)))
      (volume.restrict Ω) :=
    Finset.aestronglyMeasurable_sum J.attach hbaseTerm
  have hbaseSum : AEStronglyMeasurable
      (fun x => ∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j)))
      (volume.restrict Ω) := by
    have heq : (∑ j ∈ J.attach, fun x => w j x • u.grad (x + t • d (idx j))) =
        (fun x => ∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) := by
      funext x
      exact Finset.sum_apply x J.attach _
    rw [← heq]
    exact hbaseSum'
  have hbase : AEStronglyMeasurable (fun x =>
      (∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) - u.grad x)
      (volume.restrict Ω) := hbaseSum.sub u.memLp_grad.1
  have hcorrTerm : ∀ j ∈ J.attach, AEStronglyMeasurable
      (fun x => (fderiv ℝ (w j) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x))
      (volume.restrict Ω) := by
    intro j hj
    let V : Set (Sp N) := (fun x => x + t • d (idx j)) ⁻¹' Ω
    let D : Sp N → Sp N →L[ℝ] ℝ := fun x => fderiv ℝ (w j) x
    have hV : MeasurableSet V := hΩ.measurableSet.preimage
      ((continuous_id.add (continuous_const : Continuous (fun _ : Sp N => t • d (idx j)))).measurable)
    have htrans : MemLp (fun x => u.toFun (x + t • d (idx j))) p
        (volume.restrict V) :=
      memLp_translate_restrict_preimage_generic hΩ.measurableSet u.memLp
        (t • d (idx j))
    have hDcont : Continuous D := by
      change Continuous (fderiv ℝ (w j))
      exact ((hpw j).2.1.continuous_fderiv
        (by norm_num : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
    have hD : AEStronglyMeasurable D volume := hDcont.aestronglyMeasurable
    have htransProd := aestronglyMeasurable_smulRight_of_memLp_restrict_generic
      hΩ.measurableSet hV htrans hD
    have hDzero : ∀ x ∈ Ω, x ∉ V → D x = 0 := by
      intro x hx hxV
      by_contra hne
      have hxder : x ∈ Function.support (fderiv ℝ (w j)) :=
        Function.mem_support.mpr (by simpa [D] using hne)
      have hxts : x ∈ tsupport (w j) := support_fderiv_subset ℝ hxder
      have hxU : x ∈ U (idx j) := (hpw j).2.2 hxts
      have hxshift := hmove (idx j) x (subset_closure hx) hxU t ht0 ht1
      exact hxV hxshift
    have hshift : AEStronglyMeasurable
        (fun x => (D x).smulRight (u.toFun (x + t • d (idx j))))
        (volume.restrict Ω) := htransProd hDzero
    have hDΩ : AEStronglyMeasurable D (volume.restrict Ω) := hD.restrict
    have huΩ : AEStronglyMeasurable u.toFun (volume.restrict Ω) := u.memLp.1
    have hself : AEStronglyMeasurable (fun x => (D x).smulRight (u.toFun x))
        (volume.restrict Ω) :=
      (ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).continuous₂
        |>.comp_aestronglyMeasurable₂ hDΩ huΩ
    have hsub := hshift.sub hself
    have heq : (fun x => (fderiv ℝ (w j) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x)) =
        (fun x => (D x).smulRight (u.toFun (x + t • d (idx j))) -
          (D x).smulRight (u.toFun x)) := by
      funext x
      ext z i
      simp only [ContinuousLinearMap.smulRight_apply]
      exact mul_sub ((fderiv ℝ (w j) x) z)
        (u.toFun (x + t • d (idx j)) i) (u.toFun x i)
    rw [heq]
    exact hsub
  have hcorrSum' : AEStronglyMeasurable
      (∑ j ∈ J.attach, fun x => (fderiv ℝ (w j) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x))
      (volume.restrict Ω) :=
    Finset.aestronglyMeasurable_sum J.attach hcorrTerm
  have hcorr : AEStronglyMeasurable (fun x => ∑ j ∈ J.attach,
      (fderiv ℝ (w j) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x))
      (volume.restrict Ω) := by
    have heq : (∑ j ∈ J.attach, fun x => (fderiv ℝ (w j) x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x)) =
        (fun x => ∑ j ∈ J.attach, (fderiv ℝ (w j) x).smulRight
          (u.toFun (x + t • d (idx j)) - u.toFun x)) := by
      funext x
      exact Finset.sum_apply x J.attach _
    rw [← heq]
    exact hcorrSum'
  exact ⟨hbase, hcorr⟩

/-- The cutoff product rule for a Sobolev field translated into an open set,
stated in arbitrary dimension. -/
theorem translated_cutoff_mem_W1p0_generic
    {N m : ℕ} {Ω U : Set (Sp N)} {p : ℝ} (hp : 1 ≤ p)
    {u : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hΩ : IsOpen Ω) (a : Sp N)
    (hVb : Bornology.IsBounded ((fun x : Sp N => x + a) ⁻¹' Ω))
    (hw : MemLp (fun x => u (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp N => x + a) ⁻¹' Ω)))
    (hg : MemLp (fun x => g (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp N => x + a) ⁻¹' Ω)))
    (hweak : HasWeakGrad Ω u g)
    {φ : Sp N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφV : tsupport φ ⊆ (fun x : Sp N => x + a) ⁻¹' Ω)
    (hφU : ∀ x ∉ U, φ x = 0) (hφ1 : ∀ x, |φ x| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hdC : ∀ x, ‖fderiv ℝ φ x‖ ≤ C) :
    ((fun x => φ x • u (x + a)),
      (fun x => φ x • g (x + a) + (fderiv ℝ φ x).smulRight (u (x + a)))) ∈
      W1p0 (ENNReal.ofReal p) U := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hVopen : IsOpen ((fun x : Sp N => x + a) ⁻¹' Ω) :=
    hΩ.preimage (continuous_id.add continuous_const)
  exact Homogenization.cutoff_mem_W1p0 hVopen hVb hw hg
    (hweak.comp_add_set a) hφ hφV hφU hφ1 hC hdC

/-- The coordinate-graph definition used by `GoodDomain` supplies the segment
property in dimension two.  We translate a small fixed amount in the positive
graph-normal direction. -/
theorem segmentProperty_of_lipschitzDomainN {N : ℕ} {Ω : Set (Sp N)}
    (hLip : IsLipschitzDomainN Ω) : SegmentProperty Ω := by
  intro x hx
  obtain ⟨A, i, g, K, r, h, hr, hh, hK, hInvariant, hg0, hsmall, hchart⟩ := hLip x hx
  let chart : Sp N → Sp N := fun z => A (z - x)
  let tangent : Sp N → Sp N := fun z => Function.update (chart z) i 0
  let normal : Sp N → ℝ := fun z => chart z i
  let U : Set (Sp N) := tangent ⁻¹' Metric.ball 0 (r / 2) ∩
    normal ⁻¹' Set.Ioo (-(h / 4)) (h / 4)
  have hchartCont : Continuous chart := by
    exact A.continuous.comp (continuous_id.sub continuous_const)
  have htangentCont : Continuous tangent := by fun_prop
  have hnormalCont : Continuous normal := by
    fun_prop
  have hUopen : IsOpen U := by
    dsimp [U]
    exact (Metric.isOpen_ball.preimage htangentCont).inter
      (isOpen_Ioo.preimage hnormalCont)
  have hxU : x ∈ U := by
    simp [U, tangent, normal, chart, hr, hh]
  have hUmem : U ∈ 𝓝 x := hUopen.mem_nhds hxU
  let d : Sp N := A.symm (Function.update (0 : Sp N) i (h / 4))
  have hgraph_le : ∀ z ∈ closure Ω, z ∈ U → g (chart z) ≤ chart z i := by
    intro z hz hzU
    by_contra hnot
    have hgt : chart z i < g (chart z) := lt_of_not_ge hnot
    let V : Set (Sp N) := U ∩ {w | chart w i < g (chart w)}
    have hVopen : IsOpen V := by
      apply hUopen.inter
      exact isOpen_lt hnormalCont (hK.continuous.comp hchartCont)
    have hzV : z ∈ V := ⟨hzU, hgt⟩
    obtain ⟨w, hwV, hwΩ⟩ := (mem_closure_iff.mp hz) V hVopen hzV
    have hwU : w ∈ U := hwV.1
    have hwTan : ‖Function.update (chart w) i 0‖ < r := by
      have hw : ‖Function.update (chart w) i 0‖ < r / 2 := by
        simpa [tangent] using hwU.1
      exact lt_trans hw (by linarith)
    have hwNor : |chart w i| < h := by
      have hw : chart w i ∈ Set.Ioo (-(h / 4)) (h / 4) := by
        simpa [normal] using hwU.2
      rw [abs_lt]
      constructor <;> linarith [hw.1, hw.2]
    have hwchart := hchart w hwTan hwNor
    exact (not_lt_of_ge (le_of_lt hwV.2)) (hwchart.mp hwΩ)
  refine ⟨U, hUmem, d, ?_⟩
  intro z hzU t ht0 ht1
  have hy : chart z = A (z - x) := rfl
  have hcoord : chart (z + t • d) = chart z + t • Function.update (0 : Sp N) i (h / 4) := by
    dsimp [chart, d]
    rw [show z + t • A.symm (Function.update (0 : Sp N) i (h / 4)) - x =
      (z - x) + t • A.symm (Function.update (0 : Sp N) i (h / 4)) by abel]
    simp only [map_add, map_smul, A.apply_symm_apply]
  have htanMove : Function.update (chart (z + t • d)) i 0 =
      Function.update (chart z) i 0 := by
    rw [hcoord]
    ext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Function.update, hji]
  have hnormMove : chart (z + t • d) i = chart z i + t * (h / 4) := by
    rw [hcoord]
    simp [Pi.smul_apply]
  have htanBound : ‖Function.update (chart (z + t • d)) i 0‖ < r := by
    rw [htanMove]
    have hz : ‖Function.update (chart z) i 0‖ < r / 2 := by
      simpa [tangent] using hzU.2.1
    exact lt_trans hz (by linarith)
  have hnormalBound : |chart (z + t • d) i| < h := by
    rw [hnormMove]
    have hz : chart z i ∈ Set.Ioo (-(h / 4)) (h / 4) := by
      simpa [normal] using hzU.2.2
    have hzabs : |chart z i| < h / 4 := by
      rw [abs_lt]
      exact ⟨hz.1, hz.2⟩
    have hshift : |t * (h / 4)| < h / 4 := by
      rw [abs_of_nonneg (mul_nonneg ht0.le (by positivity))]
      nlinarith
    calc
      |chart z i + t * (h / 4)| ≤ |chart z i| + |t * (h / 4)| := abs_add_le _ _
      _ < h / 4 + h / 4 := add_lt_add hzabs hshift
      _ < h := by linarith
  have hInvariantMove : g (chart (z + t • d)) = g (chart z) := by
    calc
      g (chart (z + t • d)) = g (Function.update (chart (z + t • d)) i 0) :=
        hInvariant _
      _ = g (Function.update (chart z) i 0) := congrArg g htanMove
      _ = g (chart z) := (hInvariant _).symm
  have hgraph := hgraph_le z hzU.1 hzU.2
  have hnormalStrict : chart z i < chart (z + t • d) i := by
    rw [hnormMove]
    have : 0 < t * (h / 4) := mul_pos ht0 (by positivity)
    linarith
  have hinside : g (chart (z + t • d)) < chart (z + t • d) i := by
    rw [hInvariantMove]
    exact lt_of_le_of_lt hgraph hnormalStrict
  exact (hchart (z + t • d) htanBound hnormalBound).mpr hinside

theorem segmentProperty_of_lipschitzDomainN_plane {Ω : Set (Sp 2)}
    (hLip : IsLipschitzDomainN Ω) : SegmentProperty Ω :=
  segmentProperty_of_lipschitzDomainN hLip

/-- Dimension-free Kuhn-interpolation diagonal: any strong `W^{1,p}` approximation by smooth
compactly supported maps on a bounded Lipschitz domain yields strong `AffSet` approximation. -/
theorem exists_finite_segment_cover_generic {N : ℕ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp N))
      (d : {x // x ∈ closure Ω} → Sp N),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      ∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω := by
  classical
  let K := {x // x ∈ closure Ω}
  have hdata : ∀ x : K, ∃ V : Set (Sp N), IsOpen V ∧ (x : Sp N) ∈ V ∧
      ∃ v : Sp N, ∀ z, z ∈ closure Ω → z ∈ V → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • v ∈ Ω := by
    intro x
    by_cases hxΩ : (x : Sp N) ∈ Ω
    · refine ⟨Ω, hΩ, hxΩ, 0, ?_⟩
      intro z hz hV t ht0 ht1
      simpa using hV
    · have hxfront : (x : Sp N) ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨x.2, hxΩ⟩
      obtain ⟨V, hV, v, hmove⟩ := hseg x hxfront
      refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV, v, ?_⟩
      intro z hz hV' t ht0 ht1
      exact hmove z ⟨hz, interior_subset hV'⟩ t ht0 ht1
  choose U hUopen hUself d hmove using hdata
  have hcover : closure Ω ⊆ ⋃ x : K, U x := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hUself ⟨z, hz⟩⟩
  have hcompact : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover U hUopen hcover
  exact ⟨I, U, d, hUopen, hI, hmove⟩

theorem exists_affSet_strong_approx_w1p_of_smooth_sequence
    {N m : ℕ} {r : ℝ} {Ω : Set (Sp N)} (hΩ : GoodDomain Ω) (hr : 1 ≤ r)
    {u : W1p N m (ENNReal.ofReal r) Ω}
    (hSmooth : ∃ f : ℕ → Sp N → Tgt m,
      (∀ n, HasCompactSupport (f n) ∧ ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      Tendsto (fun n => eLpNorm (f n - u.toFun) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - u.grad) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ v : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      (∀ n, v n ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      Tendsto (fun n => eLpNorm ((v n).toFun - u.toFun) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((v n).grad - u.grad) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  obtain ⟨f, hf, hfun, hgrad⟩ := hSmooth
  have hstage : ∀ n : ℕ, ∃ a : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      (∀ k, a k ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      (∀ k x, ‖(a k).toFun x - f n x‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∀ k, ∀ᵐ x ∂(volume.restrict Ω),
        ‖(a k).grad x - fderiv ℝ (f n) x‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro n
    have happrox : ∀ k : ℕ, ∃ a : W1p N m (ENNReal.ofReal r) Ω,
        a ∈ AffSet (ENNReal.ofReal r) Ω ∧
        (∀ x, ‖a.toFun x - f n x‖ ≤ 1 / ((k : ℝ) + 1)) ∧
        ∀ᵐ x ∂(volume.restrict Ω),
          ‖a.grad x - fderiv ℝ (f n) x‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨h, hh, hvalue, hgrad⟩ :=
        Homogenization.exists_pwInterp_approx_of_contDiff ((hf n).2.of_le (by exact_mod_cast le_top))
          (hf n).1 hε
      obtain ⟨Kf, hKf⟩ := ((hf n).2.of_le (by exact_mod_cast le_top)).lipschitzWith_of_hasCompactSupport
        (hf n).1 one_ne_zero
      have hLip := Homogenization.lipschitzWith_pwInterp hKf hh
      let g : Sp N → Tgt m := Homogenization.pwInterp h (f n)
      obtain ⟨a, haf, hag⟩ := exists_w1p_of_lipschitz hLip hΩ.2.1
        hΩ.1.measurableSet (ENNReal.ofReal r)
      have hPWA : IsPWAffine Ω a.toFun := by
        rw [haf]
        exact Homogenization.pwInterp_isPWAffine hΩ.1 hΩ.2.1 hKf hh
      have hgradEq : a.grad =ᵐ[volume.restrict Ω] fderiv ℝ a.toFun := by
        filter_upwards [] with x
        rw [hag, haf]
      refine ⟨a, ⟨hPWA, hgradEq⟩, ?_, ?_⟩
      · simpa [g, haf] using hvalue
      · filter_upwards [ae_restrict_of_ae hgrad] with x hx
        rw [hag]
        exact hx
    choose a ha hval hder using happrox
    exact ⟨a, ha, hval, hder⟩
  choose a ha hval hder using hstage
  let v : ℕ → W1p N m (ENNReal.ofReal r) Ω := fun n => a n n
  have hsmall : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  let μ : Measure (Sp N) := volume.restrict Ω
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.2.1.measure_lt_top.ne
  have hif : Tendsto (fun n => eLpNorm
      (fun x => (v n).toFun x - f n x) (ENNReal.ofReal r) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound _ _ (fun n => 1 / ((n : ℝ) + 1)) hsmall
      (fun n => Filter.Eventually.of_forall (hval n n))
  have hig : Tendsto (fun n => eLpNorm
      (fun x => (v n).grad x - fderiv ℝ (f n) x) (ENNReal.ofReal r) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound _ _ (fun n => 1 / ((n : ℝ) + 1)) hsmall
      (fun n => hder n n)
  have hmif (n : ℕ) : AEStronglyMeasurable
      (fun x => (v n).toFun x - f n x) μ :=
    (v n).memLp.1.sub (hf n).2.continuous.aestronglyMeasurable
  have hmif' (n : ℕ) : AEStronglyMeasurable (fun x => f n x - u.toFun x) μ :=
    (hf n).2.continuous.aestronglyMeasurable.sub u.memLp.1
  have hmig (n : ℕ) : AEStronglyMeasurable
      (fun x => (v n).grad x - fderiv ℝ (f n) x) μ :=
    (v n).memLp_grad.1.sub (measurable_fderiv ℝ (f n)).aestronglyMeasurable
  have hmig' (n : ℕ) : AEStronglyMeasurable
      (fun x => fderiv ℝ (f n) x - u.grad x) μ :=
    (measurable_fderiv ℝ (f n)).aestronglyMeasurable.sub u.memLp_grad.1
  have hft : Tendsto (fun n => eLpNorm (fun x =>
      ((v n).toFun x - f n x) + (f n x - u.toFun x)) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_add_of_tendsto_zero (by simpa using ENNReal.ofReal_le_ofReal hr)
      hmif hmif' hif hfun
  have hgt : Tendsto (fun n => eLpNorm (fun x =>
      ((v n).grad x - fderiv ℝ (f n) x) + (fderiv ℝ (f n) x - u.grad x))
      (ENNReal.ofReal r) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_add_of_tendsto_zero (by simpa using ENNReal.ofReal_le_ofReal hr)
      hmig hmig' hig hgrad
  refine ⟨v, fun n => ha n n, ?_, ?_⟩
  · have heq : (fun n x => (v n).toFun x - u.toFun x) = (fun n x =>
        ((v n).toFun x - f n x) + (f n x - u.toFun x)) := by
      funext n x
      abel
    rw [show (fun n => eLpNorm ((v n).toFun - u.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) = fun n => eLpNorm
      (fun x => ((v n).toFun x - f n x) + (f n x - u.toFun x))
      (ENNReal.ofReal r) (volume.restrict Ω) by
        funext n
        exact congrArg (fun z => eLpNorm z (ENNReal.ofReal r) (volume.restrict Ω))
          (congrFun heq n)]
    simpa [μ] using hft
  · have heq : (fun n x => (v n).grad x - u.grad x) = (fun n x =>
        ((v n).grad x - fderiv ℝ (f n) x) +
          (fderiv ℝ (f n) x - u.grad x)) := by
      funext n x
      abel
    rw [show (fun n => eLpNorm ((v n).grad - u.grad)
      (ENNReal.ofReal r) (volume.restrict Ω)) = fun n => eLpNorm
      (fun x => ((v n).grad x - fderiv ℝ (f n) x) +
        (fderiv ℝ (f n) x - u.grad x))
      (ENNReal.ofReal r) (volume.restrict Ω) by
        funext n
        exact congrArg (fun z => eLpNorm z (ENNReal.ofReal r) (volume.restrict Ω))
          (congrFun heq n)]
    simpa [μ] using hgt

/-- In any finite-dimensional real normed space, a compact set contained in an open set admits a
smooth compactly supported cutoff equal to one on that compact set. This is the dimension-free
localization input for Sobolev approximation on arbitrary open domains. -/
theorem exists_smooth_cutoff_eq_one_on_compact_subset_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ K, χ x = 1 := by
  classical
  have hdata : ∀ x : K, ∃ d : ℝ, 0 < d ∧ ∃ f : E → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      Set.range f ⊆ Set.Icc (0 : ℝ) 1 ∧
      ∀ y ∈ Euclidean.closedBall (x : E) (d / 2), f y = 1 := by
    intro x
    obtain ⟨d, hd, hball⟩ :=
      Euclidean.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hKU x.2))
    let c : ContDiffBump (toEuclidean (x : E)) :=
      { rIn := d / 2, rOut := d, rIn_pos := half_pos hd,
        rIn_lt_rOut := half_lt_self hd }
    let f : E → ℝ := c ∘ toEuclidean
    have hsupp : Function.support f ⊆ Euclidean.ball (x : E) d := by
      intro y hy
      have hy' : toEuclidean y ∈ Function.support c := by
        simpa only [f, Function.mem_support, Function.comp_apply, Ne] using hy
      rw [c.support_eq] at hy'
      change y ∈ Euclidean.ball (x : E) d
      exact hy'
    have hts : tsupport f ⊆ Euclidean.closedBall (x : E) d := by
      rw [tsupport, ← Euclidean.closure_ball _ hd.ne']
      exact closure_mono hsupp
    refine ⟨d, hd, f, hts.trans hball, ?_, ?_, ?_, ?_⟩
    · refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
      have hbdd : Bornology.IsBounded (Euclidean.closedBall (x : E) d) :=
        Euclidean.isCompact_closedBall.isBounded
      refine hbdd.subset (Euclidean.isClosed_closedBall.closure_subset_iff.mpr ?_)
      exact hsupp.trans Euclidean.ball_subset_closedBall
    · exact c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
    · rintro t ⟨y, rfl⟩
      exact ⟨c.nonneg, c.le_one⟩
    · intro y hy
      apply c.one_of_mem_closedBall
      change toEuclidean y ∈ Metric.closedBall (toEuclidean (x : E)) (d / 2)
      exact hy
  choose d hd f hts hcs hcd hrange hone using hdata
  let r : K → ℝ := fun x => d x / 2
  have hcover : K ⊆ ⋃ x : K, Euclidean.ball (x : E) (r x) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change Euclidean.dist (y : E) (y : E) < r ⟨y, hy⟩
    rw [Euclidean.dist, dist_self]
    exact half_pos (hd ⟨y, hy⟩)
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun x : K => Euclidean.ball (x : E) (r x))
    (fun x => Euclidean.isOpen_ball) hcover
  let ι := {x : K // x ∈ J}
  letI : Fintype ι := Fintype.ofFinite ι
  let b : ι → E → ℝ := fun i => f i.1
  let χ : E → ℝ := fun y => 1 - ∏ i : ι, (1 - b i y)
  have hbcd : ∀ i : ι, ContDiff ℝ (⊤ : ℕ∞) (b i) := fun i => hcd i.1
  have hbts : ∀ i : ι, tsupport (b i) ⊆ U := fun i => hts i.1
  have hbcs : ∀ i : ι, HasCompactSupport (b i) := fun i => hcs i.1
  have hprodcd : ∀ s : Finset ι,
      ContDiff ℝ (⊤ : ℕ∞) (fun y : E => ∏ i ∈ s, (1 - b i y)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℝ)))
    | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (contDiff_const.sub (hbcd i)).mul ih
  have hprodcd' : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : E => ∏ i ∈ (Finset.univ : Finset ι), (1 - b i y)) :=
    hprodcd Finset.univ
  have hprodcd'' : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => ∏ i : ι, (1 - b i y)) := by
    simpa using hprodcd'
  have hχcd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub hprodcd''
  have hsupport : Function.support χ ⊆ ⋃ i : ι, tsupport (b i) := by
    intro y hy
    by_contra hnot
    have hz : ∀ i : ι, b i y = 0 := by
      intro i
      have hiy : y ∉ tsupport (b i) := by
        intro hiy
        exact hnot (Set.mem_iUnion.mpr ⟨i, hiy⟩)
      by_contra hne
      exact hiy (subset_tsupport (b i) (Function.mem_support.mpr hne))
    have hzero : χ y = 0 := by simp [χ, hz]
    exact hy (by simp [Function.mem_support, hzero])
  have hunionCompact : IsCompact (⋃ i : ι, tsupport (b i)) := by
    have hfinite : IsCompact (⋃ i ∈ (Finset.univ : Finset ι), tsupport (b i)) :=
      (Finset.univ : Finset ι).isCompact_biUnion (fun i hi => (hbcs i).isCompact)
    simpa using hfinite
  have hχts : tsupport χ ⊆ ⋃ i : ι, tsupport (b i) := by
    change closure (Function.support χ) ⊆ _
    exact closure_minimal hsupport hunionCompact.isClosed
  have hχcs : HasCompactSupport χ := by
    exact HasCompactSupport.of_support_subset_isCompact hunionCompact hsupport
  have hχrange : ∀ y, χ y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y
    have hbRange : ∀ i : ι, b i y ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      exact (hrange i.1) ⟨y, rfl⟩
    have hprod0 : 0 ≤ ∏ i : ι, (1 - b i y) := by
      apply Finset.prod_nonneg
      intro i hi
      exact sub_nonneg.mpr (hbRange i).2
    have hprod1 : ∏ i : ι, (1 - b i y) ≤ 1 := by
      apply Finset.prod_le_one
      · intro i hi
        exact sub_nonneg.mpr (hbRange i).2
      · intro i hi
        linarith [(hbRange i).1]
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  refine ⟨χ, hχcd, hχcs, ?_, hχrange, ?_⟩
  · exact hχts.trans (iUnion_subset fun i => hbts i)
  · intro y hy
    have hsome : ∃ i : ι, b i y = 1 := by
      have hyJ : y ∈ ⋃ x ∈ J, Euclidean.ball (x : E) (r x) := hJ hy
      rcases Set.mem_iUnion₂.mp hyJ with ⟨x, hxJ, hxy⟩
      refine ⟨⟨x, hxJ⟩, ?_⟩
      exact hone x y (Euclidean.ball_subset_closedBall hxy)
    obtain ⟨i, hi⟩ := hsome
    have hzero : ∏ i : ι, (1 - b i y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [χ, hzero]

/-- A compact subset of an open set has a finite smooth bump cover, with each bump equal to one
on a neighborhood of its chosen center. The construction is dimension-independent. -/
theorem exists_finite_smooth_bump_neighborhood_cover_generic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (J : Finset K) (b : K → E → ℝ) (r : K → ℝ),
      K ⊆ ⋃ x ∈ J, Metric.ball (x : E) (r x) ∧
      (∀ x, 0 < r x ∧ tsupport (b x) ⊆ U ∧ HasCompactSupport (b x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (b x) ∧ (∀ y, b x y ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ y ∈ Metric.closedBall (x : E) (r x), b x y = 1) := by
  classical
  have hdata : ∀ x : K, ∃ d : ℝ, 0 < d ∧ ∃ f : E → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ y ∈ Metric.closedBall (x : E) (d / 2), f y = 1 := by
    intro x
    obtain ⟨d, hd, hball⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hKU x.2))
    have hclosed : IsCompact (Metric.closedBall (x : E) (d / 2)) :=
      isCompact_closedBall (x : E) (d / 2)
    have hsub : Metric.closedBall (x : E) (d / 2) ⊆ U := by
      intro y hy
      apply hball
      have hy' : dist y (x : E) ≤ d / 2 := by simpa [Metric.mem_closedBall] using hy
      simpa [Metric.mem_closedBall] using le_trans hy' (by linarith)
    obtain ⟨f, hf, hcs, hts, hrange, hone⟩ :=
      exists_smooth_cutoff_eq_one_on_compact_subset_open hclosed hU hsub
    exact ⟨d, hd, f, hts, hcs, hf, hrange, hone⟩
  choose d hd b hbts hbcs hbcd hbr hbval using hdata
  have hcover : K ⊆ ⋃ x : K, Metric.ball (x : E) (d x / 2) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    simp [Metric.mem_ball, dist_self, half_pos (hd ⟨y, hy⟩)]
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball (x : E) (d x / 2))
    (fun x => Metric.isOpen_ball) hcover
  refine ⟨J, b, (fun x => d x / 2), hJ, ?_⟩
  intro x
  refine ⟨half_pos (hd x), hbts x, hbcs x, hbcd x, hbr x, ?_⟩
  intro y hy
  exact hbval x y (by simpa using hy)

/-- A finite open cover of a compact set admits a finite subordinate bump cover
whose bumps are one on neighborhoods of their centers. -/
theorem exists_finite_smooth_subordinate_neighborhood_bumps_generic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {ι : Type*} (I : Finset ι) (U : ι → Set E)
    (hUopen : ∀ i ∈ I, IsOpen (U i)) (hcover : K ⊆ ⋃ i ∈ I, U i) :
    ∃ (J : Finset K) (idx : K → ι) (b : K → E → ℝ) (r : K → ℝ),
      K ⊆ ⋃ x ∈ J, Metric.ball (x : E) (r x) ∧
      (∀ x, idx x ∈ I ∧ (x : E) ∈ U (idx x) ∧ 0 < r x ∧
        tsupport (b x) ⊆ U (idx x) ∧ HasCompactSupport (b x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (b x) ∧ (∀ y, b x y ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ y ∈ Metric.closedBall (x : E) (r x), b x y = 1) := by
  classical
  have hpick : ∀ x : K, ∃ i, i ∈ I ∧ (x : E) ∈ U i := by
    intro x
    rcases Set.mem_iUnion₂.mp (hcover x.2) with ⟨i, hi, hx⟩
    exact ⟨i, hi, hx⟩
  choose idx hidx hxU using hpick
  have hdata : ∀ x : K, ∃ d : ℝ, 0 < d ∧ ∃ f : E → ℝ,
      tsupport f ⊆ U (idx x) ∧ HasCompactSupport f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ y ∈ Metric.closedBall (x : E) (d / 2), f y = 1 := by
    intro x
    obtain ⟨d, hd, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((hUopen (idx x) (hidx x)).mem_nhds (hxU x))
    have hclosed : IsCompact (Metric.closedBall (x : E) (d / 2)) :=
      isCompact_closedBall (x : E) (d / 2)
    have hsub : Metric.closedBall (x : E) (d / 2) ⊆ U (idx x) := by
      intro y hy
      apply hball
      have hy' : dist y (x : E) ≤ d / 2 := by simpa [Metric.mem_closedBall] using hy
      simpa [Metric.mem_closedBall] using le_trans hy' (by linarith)
    obtain ⟨f, hf, hcs, hts, hrange, hone⟩ :=
      exists_smooth_cutoff_eq_one_on_compact_subset_open hclosed
        (hUopen (idx x) (hidx x)) hsub
    exact ⟨d, hd, f, hts, hcs, hf, hrange, hone⟩
  choose d hd b hbts hbcs hbcd hbr hbval using hdata
  have hcover' : K ⊆ ⋃ x : K, Metric.ball (x : E) (d x / 2) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    simp [Metric.mem_ball, dist_self, half_pos (hd ⟨y, hy⟩)]
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball (x : E) (d x / 2))
    (fun x => Metric.isOpen_ball) hcover'
  refine ⟨J, idx, b, (fun x => d x / 2), hJ, ?_⟩
  intro x
  exact ⟨hidx x, hxU x, half_pos (hd x), hbts x, hbcs x, hbcd x, hbr x,
    fun y hy => hbval x y (by simpa using hy)⟩

/-- Dimension-free finite telescoping weights associated to an ordered finite
family of smooth bumps. -/
def finiteBumpWeightGeneric {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} [LinearOrder ι] (I : Finset ι) (b : ι → E → ℝ)
    (i : ι) (x : E) : ℝ := b i x * ∏ j ∈ I with j < i, (1 - b j x)

theorem contDiff_finiteBumpWeightGeneric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [LinearOrder ι] (I : Finset ι) (b : ι → E → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (i : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (finiteBumpWeightGeneric I b i) := by
  classical
  have hprod : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E => ∏ j ∈ I with j < i, (1 - b j x)) := by
    let S := I.filter fun j => j < i
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : E => ∏ j ∈ S, (1 - b j x))
    induction S using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℝ)))
    | @insert j S hj ih =>
        simp only [Finset.prod_insert hj]
        exact (contDiff_const.sub (hb j)).mul ih
  exact (hb i).mul hprod

theorem sum_finiteBumpWeightGeneric_eq_one
    {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} [LinearOrder ι] (I : Finset ι) (b : ι → E → ℝ)
    (x : E) (hcover : ∃ i ∈ I, b i x = 1) :
    ∑ i ∈ I, finiteBumpWeightGeneric I b i x = 1 := by
  obtain ⟨i, hi, hbi⟩ := hcover
  have hprod : ∏ i ∈ I, (1 - b i x) = 0 := by
    apply Finset.prod_eq_zero hi
    simp [hbi]
  have hformula := Finset.prod_one_sub_ordered I (fun i => b i x)
  rw [hprod] at hformula
  have hsum : 1 = ∑ i ∈ I,
      b i x * ∏ j ∈ I with j < i, (1 - b j x) := by linarith
  simpa [finiteBumpWeightGeneric] using hsum.symm

theorem finiteBumpWeightGeneric_mem_Icc
    {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} [LinearOrder ι] (I : Finset ι) (b : ι → E → ℝ)
    (i : ι) (x : E) (hb : ∀ j, b j x ∈ Set.Icc (0 : ℝ) 1) :
    finiteBumpWeightGeneric I b i x ∈ Set.Icc (0 : ℝ) 1 := by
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
  rw [finiteBumpWeightGeneric, hprod]
  exact ⟨mul_nonneg (hb i).1 hprod0,
    mul_le_one₀ (hb i).2 hprod0 hprod1⟩

/-- A dimension-independent smooth partition of unity subordinate to a finite
open cover of a compact set. -/
theorem exists_finite_smooth_partition_subordinate_generic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {ι : Type*} (I : Finset ι) (U : ι → Set E)
    (hUopen : ∀ i ∈ I, IsOpen (U i)) (hcover : K ⊆ ⋃ i ∈ I, U i) :
    ∃ (J : Finset K) (idx : {x : K // x ∈ J} → ι)
      (w : {x : K // x ∈ J} → E → ℝ),
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧ tsupport (w j) ⊆ U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, ∑ j ∈ J.attach, w j x = 1) := by
  classical
  obtain ⟨J, idx, b, r, hballs, hb⟩ :=
    exists_finite_smooth_subordinate_neighborhood_bumps_generic hK I U hUopen hcover
  let ι' := {x : K // x ∈ J}
  letI : Fintype ι' := Fintype.ofFinite ι'
  letI : LinearOrder ι' := linearOrderOfSTO WellOrderingRel
  let idx' : ι' → ι := fun j => idx j.1
  let b' : ι' → E → ℝ := fun j => b j.1
  let w : ι' → E → ℝ := fun j => finiteBumpWeightGeneric Finset.univ b' j
  refine ⟨J, idx', w, ?_, ?_⟩
  · intro j
    obtain ⟨hidx, hxU, hr, hts, hcs, hcd, hrange, hone⟩ := hb j.1
    have hsupp : Function.support (w j) ⊆ Function.support (b' j) := by
      intro x hx
      change w j x ≠ 0 at hx
      apply Function.mem_support.mpr
      intro hz
      exact hx (by simp [w, finiteBumpWeightGeneric, b', hz])
    refine ⟨hidx, HasCompactSupport.of_support_subset_isCompact (hcs.isCompact)
        (hsupp.trans (subset_tsupport (b' j))),
      contDiff_finiteBumpWeightGeneric Finset.univ b' (fun z => by
        obtain ⟨_, _, _, _, _, hcdz, _, _⟩ := hb z.1
        exact hcdz) j,
      ?_, ?_⟩
    · calc
        tsupport (w j) ⊆ tsupport (b' j) := by
          change closure (Function.support (w j)) ⊆ closure (Function.support (b' j))
          exact closure_mono hsupp
        _ ⊆ U (idx' j) := hts
    · intro x
      exact finiteBumpWeightGeneric_mem_Icc Finset.univ b' j x
        (fun z => by
          obtain ⟨_, _, _, _, _, _, hrangez, _⟩ := hb z.1
          exact hrangez x)
  · intro x hx
    have hsome : ∃ j : ι', b' j x = 1 := by
      rcases Set.mem_iUnion₂.mp (hballs hx) with ⟨y, hyJ, hxy⟩
      refine ⟨⟨y, hyJ⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, hone⟩ := hb y
      exact hone x (Metric.ball_subset_closedBall hxy)
    obtain ⟨j, hj⟩ := hsome
    have hsum := sum_finiteBumpWeightGeneric_eq_one Finset.univ b' x
      ⟨j, Finset.mem_univ j, hj⟩
    have hI : (Finset.univ : Finset ι') = J.attach := by
      ext z
      simp [ι']
    simpa [w, hI] using hsum

/-- The segment property on a bounded open set gives a finite smooth partition
on its closure, with every weight assigned to one inward translation direction. -/
theorem exists_segment_smooth_partition_generic {N : ℕ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp N))
      (d : {x // x ∈ closure Ω} → Sp N)
      (J : Finset {x // x ∈ closure Ω})
      (idx : {x : {x // x ∈ closure Ω} // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧ tsupport (w j) ⊆ U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j x = 1) := by
  classical
  obtain ⟨I, U, d, hUopen, hUcover, hmove⟩ :=
    exists_finite_segment_cover_generic hΩ hbounded hseg
  let K : Set (Sp N) := closure Ω
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  obtain ⟨J, idx, w, hpieces, hsum⟩ :=
    exists_finite_smooth_partition_subordinate_generic hK I U
      (fun i hi => hUopen i) hUcover
  exact ⟨I, U, d, J, idx, w, hUopen, hUcover, hmove, hpieces, hsum⟩

/-- The derivative of the sum of a smooth partition subordinate to a segment cover vanishes
inside the open set, in every finite dimension. -/
theorem sum_fderiv_segment_partition_eq_zero_generic {N : ℕ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) {J : Finset {x // x ∈ closure Ω}}
    (w : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → ℝ)
    (hw : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (w j))
    (hsum : ∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j x = 1) :
    ∀ x ∈ Ω, ∑ j ∈ J.attach, fderiv ℝ (w j) x = 0 := by
  intro x hx
  have hloc : (fun y : Sp N => ∑ j ∈ J.attach, w j y) =ᶠ[𝓝 x]
      fun _ => (1 : ℝ) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hsum y (subset_closure hy)
  have hderiv : fderiv ℝ (fun y : Sp N => ∑ j ∈ J.attach, w j y) x =
      fderiv ℝ (fun _ : Sp N => (1 : ℝ)) x := hloc.fderiv_eq
  have hdiff : ∀ j ∈ J.attach, DifferentiableAt ℝ (w j) x := by
    intro j hj
    exact ((hw j).differentiable (by norm_num)).differentiableAt
  rw [fderiv_fun_sum hdiff] at hderiv
  simpa using hderiv

/-- A finite partition can be chosen subordinate to patches on which a prescribed
translation lands inside the open domain. -/
theorem exists_finite_translated_smooth_partition_generic
    {N : ℕ} {K Ω : Set (Sp N)} (hK : IsCompact K) {ι : Type*}
    (I : Finset ι) (U : ι → Set (Sp N)) (a : ι → Sp N)
    (hUopen : ∀ i ∈ I, IsOpen (U i)) (hcover : K ⊆ ⋃ i ∈ I, U i)
    (htranslate : ∀ i ∈ I, ∀ x ∈ K, x ∈ U i → x + a i ∈ Ω)
    (hΩ : IsOpen Ω) :
    ∃ (J : Finset K) (idx : {x : K // x ∈ J} → ι)
      (w : {x : K // x ∈ J} → Sp N → ℝ),
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ U (idx j) ∩ {x | x + a (idx j) ∈ Ω} ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, ∑ j ∈ J.attach, w j x = 1) := by
  let V : ι → Set (Sp N) := fun i => U i ∩ (fun x => x + a i) ⁻¹' Ω
  have hVopen : ∀ i ∈ I, IsOpen (V i) := by
    intro i hi
    exact (hUopen i hi).inter (hΩ.preimage (continuous_id.add continuous_const))
  have hVcover : K ⊆ ⋃ i ∈ I, V i := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hcover hx) with ⟨i, hi, hxi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨hxi, htranslate i hi x hx hxi⟩⟩
  obtain ⟨J, idx, w, hp, hsum⟩ :=
    exists_finite_smooth_partition_subordinate_generic hK I V hVopen hVcover
  refine ⟨J, idx, w, ?_, hsum⟩
  intro j
  obtain ⟨hidx, hcs, hcd, hts, hbound⟩ := hp j
  refine ⟨hidx, hcs, hcd, ?_, hbound⟩
  intro x hx
  have hxV := hts hx
  exact ⟨hxV.1, hxV.2⟩

/-- For any fixed displacement fraction, the segment property supplies a
partition whose translated supports lie inside the domain. -/
theorem exists_segment_translated_smooth_partition_generic
    {N : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp N))
      (d : {x // x ∈ closure Ω} → Sp N)
      (J : Finset {x // x ∈ closure Ω})
      (idx : {x : {x // x ∈ closure Ω} // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧
        tsupport (w j) ⊆ U (idx j) ∩ {x | x + t • d (idx j) ∈ Ω} ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j x = 1) := by
  obtain ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpieces, hsum⟩ :=
    exists_segment_smooth_partition_generic hΩ hbounded hseg
  have htranslate : ∀ i ∈ I, ∀ x ∈ closure Ω, x ∈ U i → x + t • d i ∈ Ω := by
    intro i hi x hx hxU
    exact hmove i x hx hxU t ht ht1
  obtain ⟨J', idx', w', hp, hs⟩ :=
    exists_finite_translated_smooth_partition_generic
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure)
      I U (fun i => t • d i) (fun i hi => hU i) hcover htranslate hΩ
  refine ⟨I, U, d, J', idx', w', hU, hcover, ?_, hp, hs⟩
  intro i x hx hxU
  exact hmove i x hx hxU t ht ht1

/-- On a bounded open set with the segment property, its finite smooth
partition gives a strongly convergent inward-translation approximation of any
`Lᵖ` field, in arbitrary dimension. -/
theorem exists_segment_partition_lp_approximation_generic
    {N : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Sp N → F} (hg : MemLp g p (volume.restrict Ω)) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp N))
      (d : {x // x ∈ closure Ω} → Sp N)
      (J : Finset {x // x ∈ closure Ω})
      (idx : {x : {x // x ∈ closure Ω} // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧ tsupport (w j) ⊆ U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j x = 1) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => (∑ j ∈ J.attach,
          w j x • g (x + t • d (idx j))) - g x) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpw, hsum⟩ :=
    exists_segment_smooth_partition_generic hΩ hbounded hseg
  have hbound : ∀ j ∈ J.attach, ∀ x, |w j x| ≤ 1 := by
    intro j hj x
    have h := (hpw j).2.2.2.2 x
    have hval : 0 ≤ w j x ∧ w j x ≤ 1 := by simpa using h
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hwcont : ∀ j ∈ J.attach, Continuous (w j) := by
    intro j hj
    exact (hpw j).2.2.1.continuous
  have hsum' : ∀ x ∈ Ω, ∑ j ∈ J.attach, w j x = 1 := by
    intro x hx
    exact hsum x (subset_closure hx)
  have hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω,
      ∀ j ∈ J.attach, w j x ≠ 0 → x + t • d (idx j) ∈ Ω := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with t ht1 ht0 x hx j hj hne
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hts := (hpw j).2.2.2.1
    have hxSupport : x ∈ tsupport (w j) :=
      subset_closure (Function.mem_support.mpr hne)
    have hxU : x ∈ U (idx j) := hts hxSupport
    exact hmove (idx j) x hxcl hxU t ht0 ht1
  have happrox := tendsto_eLpNorm_inward_partition_approximation_sub_generic
    hp hpTop hΩ.measurableSet hg J.attach w (fun j => d (idx j))
    hbound hwcont hsum' hsupport
  exact ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpw, hsum, happrox⟩

/-- The cutoff can be chosen with a globally bounded derivative; compact support and smoothness
give a global Lipschitz constant, which in turn bounds its derivative. -/
theorem exists_segment_partition_w1p_fields_approximation_generic
    {N m : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    [Nontrivial (Tgt m)] (u : W1p N m p Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp N))
      (d : {x // x ∈ closure Ω} → Sp N)
      (J : Finset {x // x ∈ closure Ω})
      (idx : {x : {x // x ∈ closure Ω} // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧ tsupport (w j) ⊆ U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j x = 1) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => (∑ j ∈ J.attach,
          w j x • u.toFun (x + t • d (idx j))) - u.toFun x) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => (∑ j ∈ J.attach,
          w j x • u.grad (x + t • d (idx j))) - u.grad x) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => ∑ j ∈ J.attach,
          (fderiv ℝ (w j) x).smulRight
            (u.toFun (x + t • d (idx j)) - u.toFun x)) p
        (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpw, hsum⟩ :=
    exists_segment_smooth_partition_generic hΩ hbounded hseg
  have hbound : ∀ j ∈ J.attach, ∀ x, |w j x| ≤ 1 := by
    intro j hj x
    have h := (hpw j).2.2.2.2 x
    have hval : 0 ≤ w j x ∧ w j x ≤ 1 := by simpa using h
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hwcont : ∀ j ∈ J.attach, Continuous (w j) := by
    intro j hj
    exact (hpw j).2.2.1.continuous
  have hsum' : ∀ x ∈ Ω, ∑ j ∈ J.attach, w j x = 1 := by
    intro x hx
    exact hsum x (subset_closure hx)
  have hsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω,
      ∀ j ∈ J.attach, w j x ≠ 0 → x + t • d (idx j) ∈ Ω := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with t ht1 ht0 x hx j hj hne
    have hxSupport : x ∈ tsupport (w j) :=
      subset_closure (Function.mem_support.mpr hne)
    have hxU : x ∈ U (idx j) := (hpw j).2.2.2.1 hxSupport
    exact hmove (idx j) x (subset_closure hx) hxU t ht0 ht1
  have hfun := tendsto_eLpNorm_inward_partition_approximation_sub_generic
    hp hpTop hΩ.measurableSet u.memLp J.attach w (fun j => d (idx j))
    hbound hwcont hsum' hsupport
  have hgrad := tendsto_eLpNorm_inward_partition_approximation_sub_generic
    hp hpTop hΩ.measurableSet u.memLp_grad J.attach w (fun j => d (idx j))
    hbound hwcont hsum' hsupport
  let T : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N →
      Tgt m →L[ℝ] Mat m N := fun j x =>
        ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m) (fderiv ℝ (w j) x)
  let C : {x : {x // x ∈ closure Ω} // x ∈ J} → ℝ := fun j =>
    Classical.choose (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.2.1) ((hpw j).2.1)) + 1
  have hTcont : ∀ j, Continuous (T j) := by
    intro j
    exact (ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).continuous.comp
      ((hpw j).2.2.1.continuous_fderiv
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
  have hCpos : ∀ j, 0 < C j := by
    intro j
    dsimp [C]
    have := (Classical.choose_spec (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.2.1) ((hpw j).2.1))).1
    linarith
  have hTbound : ∀ j x, ‖T j x‖ ≤ C j := by
    intro j x
    dsimp [T, C]
    rw [ContinuousLinearMap.norm_smulRightL]
    exact (Classical.choose_spec (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.2.1) ((hpw j).2.1))).2 x |>.trans (by linarith)
  have hTsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω,
      ∀ j ∈ J.attach, T j x ≠ 0 → x + t • d (idx j) ∈ Ω := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with t ht1 ht0 x hx j hj hTne
    have hderiv : fderiv ℝ (w j) x ≠ 0 := by
      intro hz
      apply hTne
      simp [T, hz]
    have hxderiv : x ∈ Function.support (fderiv ℝ (w j)) :=
      Function.mem_support.mpr hderiv
    have hxw : x ∈ tsupport (w j) := support_fderiv_subset ℝ hxderiv
    have hxU : x ∈ U (idx j) := (hpw j).2.2.2.1 hxw
    exact hmove (idx j) x (subset_closure hx) hxU t ht0 ht1
  have hcorr := tendsto_eLpNorm_finite_bounded_operator_translation_sub_generic
    hp hpTop hΩ.measurableSet u.memLp J.attach T
    (fun j hj => hTcont j) C (fun j hj => hCpos j)
    (fun j hj x => hTbound j x)
    (fun j => d (idx j)) hTsupport
  refine ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpw, hsum,
    hfun, hgrad, ?_⟩
  simpa [T] using hcorr

/-- The segment partition controls the complete product-rule gradient error strongly in `Lᵖ`.
This combines translation continuity, cancellation of the partition derivatives, and the required
measurability in arbitrary dimension. -/
theorem exists_segment_partition_strong_gradient_approximation_generic
    {N m : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    [Nontrivial (Tgt m)] (u : W1p N m p Ω) :
    ∃ (I : Finset {x // x ∈ closure Ω})
      (U : {x // x ∈ closure Ω} → Set (Sp N))
      (d : {x // x ∈ closure Ω} → Sp N)
      (J : Finset {x // x ∈ closure Ω})
      (idx : {x : {x // x ∈ closure Ω} // x ∈ J} → {x // x ∈ closure Ω})
      (w : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → ℝ),
      (∀ i, IsOpen (U i)) ∧ closure Ω ⊆ ⋃ i ∈ I, U i ∧
      (∀ i z, z ∈ closure Ω → z ∈ U i → ∀ t : ℝ, 0 < t → t < 1 →
        z + t • d i ∈ Ω) ∧
      (∀ j, idx j ∈ I ∧ HasCompactSupport (w j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (w j) ∧ tsupport (w j) ⊆ U (idx j) ∧
        ∀ x, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure Ω, ∑ j ∈ J.attach, w j x = 1) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => (∑ j ∈ J.attach, w j x • u.toFun (x + t • d (idx j))) - u.toFun x)
        p (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x =>
        (∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) +
          (∑ j ∈ J.attach, (fderiv ℝ (w j) x).smulRight
            (u.toFun (x + t • d (idx j)))) - u.grad x)
        p (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpw, hsum,
      hfun, hgrad, hcorr⟩ := exists_segment_partition_w1p_fields_approximation_generic
        hΩ hbounded hseg hp hpTop u
  let D : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N → Sp N →L[ℝ] ℝ :=
    fun j x => fderiv ℝ (w j) x
  let T : {x : {x // x ∈ closure Ω} // x ∈ J} → Sp N →
      Tgt m →L[ℝ] Mat m N := fun j x =>
        ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m) (D j x)
  have hDzero : ∀ᵐ x ∂volume.restrict Ω, ∑ j ∈ J.attach, D j x = 0 := by
    apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
    filter_upwards [] with x hx
    simpa [D] using
      sum_fderiv_segment_partition_eq_zero_generic hΩ w
        (fun j => (hpw j).2.2.1) hsum x hx
  have hTcont : ∀ j, Continuous (T j) := by
    intro j
    exact (ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).continuous.comp
      ((hpw j).2.2.1.continuous_fderiv
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
  let C : {x : {x // x ∈ closure Ω} // x ∈ J} → ℝ := fun j =>
    Classical.choose (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.2.1) ((hpw j).2.1)) + 1
  have hCpos : ∀ j, 0 < C j := by
    intro j
    dsimp [C]
    have := (Classical.choose_spec (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.2.1) ((hpw j).2.1))).1
    linarith
  have hTbound : ∀ j x, ‖T j x‖ ≤ C j := by
    intro j x
    dsimp [T, D, C]
    rw [ContinuousLinearMap.norm_smulRightL]
    exact (Classical.choose_spec (exists_uniform_fderiv_bound_of_smooth_compact_support
      ((hpw j).2.2.1) ((hpw j).2.1))).2 x |>.trans (by linarith)
  have hTsupport : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω,
      ∀ j ∈ J.attach, T j x ≠ 0 → x + t • d (idx j) ∈ Ω := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with t ht1 ht0 x hx j hj hTne
    have hderiv : fderiv ℝ (w j) x ≠ 0 := by
      intro hz
      apply hTne
      simp [T, D, hz]
    have hxderiv : x ∈ Function.support (fderiv ℝ (w j)) :=
      Function.mem_support.mpr hderiv
    have hxw : x ∈ tsupport (w j) := support_fderiv_subset ℝ hxderiv
    have hxU : x ∈ U (idx j) := (hpw j).2.2.2.1 hxw
    exact hmove (idx j) x (subset_closure hx) hxU t ht0 ht1
  have hcorrTotal := tendsto_eLpNorm_finite_bounded_operator_translation_sub_generic
    hp hpTop hΩ.measurableSet u.memLp J.attach T
    (fun j hj => hTcont j) C (fun j hj => hCpos j)
    (fun j hj x => hTbound j x) (fun j => d (idx j)) hTsupport
  have hmeas := eventually_partition_gradient_errors_aestronglyMeasurable_generic
    hΩ u idx w hmove (fun j =>
      ⟨(hpw j).2.1, (hpw j).2.2.1, (hpw j).2.2.2.1⟩)
  have hbaseMeas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x => (∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) - u.grad x)
      (volume.restrict Ω) := by
    filter_upwards [hmeas] with t ht
    exact ht.1
  have hcorrMeas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x => ∑ j ∈ J.attach, (D j x).smulRight
        (u.toFun (x + t • d (idx j)) - u.toFun x)) (volume.restrict Ω) := by
    filter_upwards [hmeas] with t ht
    simpa [D] using ht.2
  have htotal := tendsto_eLpNorm_partition_gradient_error_eventually_meas
    (volume.restrict Ω) hp J.attach w D (𝓝[>] (0 : ℝ))
    (fun j t x => u.toFun (x + t • d (idx j)))
    (fun j t x => u.grad (x + t • d (idx j))) u.toFun u.grad
    hDzero hgrad hcorrTotal hbaseMeas hcorrMeas
  refine ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpw, hsum, hfun, ?_⟩
  simpa [D, T] using htotal

/-- Localize a smooth compactly supported weight to the domain of an inward
translate, without changing its value or derivative on the original open set. -/
theorem exists_translated_localized_weight_generic {N : ℕ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {a : Sp N}
    {w : Sp N → ℝ} (hwcs : HasCompactSupport w)
    (hwcd : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwbound : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hmove : closure Ω ∩ tsupport w ⊆ (fun x : Sp N => x + a) ⁻¹' Ω) :
    ∃ φ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (fun x : Sp N => x + a) ⁻¹' Ω ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ω, φ x = w x) ∧
      (∀ x ∈ Ω, fderiv ℝ φ x = fderiv ℝ w x) := by
  let V : Set (Sp N) := (fun x : Sp N => x + a) ⁻¹' Ω
  let K : Set (Sp N) := closure Ω ∩ tsupport w
  have hVopen : IsOpen V := hΩ.preimage (continuous_id.add continuous_const)
  have hKcompact : IsCompact K := by
    exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).inter
      hwcs.isCompact
  obtain ⟨χ, hχcd, hχcs, hχts, hχrange, hχone⟩ :=
    exists_smooth_cutoff_eq_one_on_compact_subset_open hKcompact hVopen hmove
  let φ : Sp N → ℝ := fun x => χ x * w x
  have hφcd : ContDiff ℝ (⊤ : ℕ∞) φ := hχcd.mul hwcd
  have hφcs : HasCompactSupport φ := hχcs.mul_right
  have hφts : tsupport φ ⊆ V := (tsupport_mul_subset_left).trans hχts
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
  refine ⟨φ, hφcd, hφcs, ?_, ?_, heq, ?_⟩
  · simpa [V] using hφts
  · intro x
    have hc := hχrange x
    have hw := hwbound x
    constructor
    · exact mul_nonneg hc.1 hw.1
    · exact mul_le_one₀ hc.2 hw.1 hw.2
  · intro x hx
    simpa [φ] using hderiv x hx

/-- Every compact subset of `Sp N` lies in a cube centered at the origin. -/
theorem exists_cube_contains_compact_generic {N : ℕ} {K : Set (Sp N)}
    (hK : IsCompact K) : ∃ ρ : ℝ, 0 < ρ ∧ K ⊆ cube ρ 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Sp N)
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R < r := by dsimp [r]; linarith [le_max_left R 0]
  refine ⟨2 * r, by positivity, ?_⟩
  intro x hx
  rw [← Homogenization.ball_eq_cube hr]
  exact Metric.closedBall_subset_ball hRr (hR hx)

/-- One inward-translated Sobolev field, multiplied by a smooth localized
partition weight, gives a `W¹,ᵖ₀` pair in a common cube, in arbitrary dimension. -/
theorem exists_translated_W1p0_piece_generic {N m : ℕ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {a : Sp N}
    {w : Sp N → ℝ} (hwcs : HasCompactSupport w)
    (hwcd : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwbound : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hmove : closure Ω ∩ tsupport w ⊆
      (fun x : Sp N => x + a) ⁻¹' Ω)
    {p : ℝ} (hp : 1 ≤ p) (u : W1p N m (ENNReal.ofReal p) Ω) :
    ∃ (ρ : ℝ) (φ : Sp N → ℝ), 0 < ρ ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (fun x : Sp N => x + a) ⁻¹' Ω ∧
      (∀ x ∈ Ω, φ x = w x) ∧
      (∀ x ∈ Ω, fderiv ℝ φ x = fderiv ℝ w x) ∧
      ((fun x => φ x • u.toFun (x + a),
        fun x => φ x • u.grad (x + a) +
          (fderiv ℝ φ x).smulRight (u.toFun (x + a))) ∈
        W1p0 (ENNReal.ofReal p) (cube ρ 0)) := by
  obtain ⟨φ, hφcd, hφcs, hφV, hφbound, hφeq, hφder⟩ :=
    exists_translated_localized_weight_generic hΩ hΩb hwcs hwcd hwbound hmove
  obtain ⟨ρ, hρ, hcube⟩ := exists_cube_contains_compact_generic hφcs.isCompact
  have hφU : ∀ x ∉ cube ρ 0, φ x = 0 := by
    intro x hx
    have hts : x ∉ tsupport φ := fun h => hx (hcube h)
    by_contra hne
    exact hts (subset_tsupport φ (Function.mem_support.mpr hne))
  have hφ1 : ∀ x, |φ x| ≤ 1 := by
    intro x
    rw [abs_le]
    have hx := hφbound x
    exact ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨C, hC, hderC⟩ :=
    exists_uniform_fderiv_bound_of_smooth_compact_support hφcd hφcs
  have hVb : Bornology.IsBounded ((fun x : Sp N => x + a) ⁻¹' Ω) := by
    exact ((IsometryEquiv.addRight a).isometry).antilipschitz.isBounded_preimage hΩb
  have hmem : MemLp (fun x => u.toFun (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp N => x + a) ⁻¹' Ω)) :=
    memLp_translate_restrict_preimage_generic hΩ.measurableSet u.memLp a
  have hgrad : MemLp (fun x => u.grad (x + a)) (ENNReal.ofReal p)
      (volume.restrict ((fun x : Sp N => x + a) ⁻¹' Ω)) :=
    memLp_translate_restrict_preimage_generic hΩ.measurableSet u.memLp_grad a
  have hpair := translated_cutoff_mem_W1p0_generic hp hΩ a hVb hmem hgrad
    u.weak hφcd hφV hφU hφ1 hC hderC
  exact ⟨ρ, φ, hρ, hφcd, hφcs, hφV, hφeq, hφder, hpair⟩

/-- Finite sums preserve `W¹,ᵖ₀` on any open subset of `Sp N`. -/
theorem finite_sum_mem_W1p0_generic {N m : ℕ} {ι : Type*}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Sp N)} (s : Finset ι)
    (v : ι → (Sp N → Tgt m) × (Sp N → Mat m N))
    (hv : ∀ i ∈ s, v i ∈ W1p0 p U) :
    (∑ i ∈ s, v i) ∈ W1p0 p U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change ((0 : Sp N → Tgt m), (0 : Sp N → Mat m N)) ∈ W1p0 p U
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

/-- Assemble finitely many inward-translated pieces into one `W¹,ᵖ₀` pair
in arbitrary dimension. -/
theorem exists_finite_translated_W1p0_sum_generic {N m : ℕ}
    {Ω : Set (Sp N)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ι : Type*} (s : Finset ι) (a : ι → Sp N) (w : ι → Sp N → ℝ)
    (hwcs : ∀ i ∈ s, HasCompactSupport (w i))
    (hwcd : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (w i))
    (hwbound : ∀ i ∈ s, ∀ x, w i x ∈ Set.Icc (0 : ℝ) 1)
    (hmove : ∀ i ∈ s, closure Ω ∩ tsupport (w i) ⊆
      (fun x : Sp N => x + a i) ⁻¹' Ω)
    {p : ℝ} (hp : 1 ≤ p) (u : W1p N m (ENNReal.ofReal p) Ω) :
    ∃ (ρ : ℝ) (V : (Sp N → Tgt m) × (Sp N → Mat m N)), 0 < ρ ∧
      V ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0) ∧
      (∀ x ∈ Ω, V.1 x = ∑ i ∈ s.attach,
        w i.1 x • u.toFun (x + a i.1)) ∧
      (∀ x ∈ Ω, V.2 x = ∑ i ∈ s.attach,
        (w i.1 x • u.grad (x + a i.1) +
          (fderiv ℝ (w i.1) x).smulRight (u.toFun (x + a i.1)))) := by
  classical
  let ι' := {i // i ∈ s}
  letI : Fintype ι' := Fintype.ofFinite ι'
  let q : ∀ i : ι', ∃ (ρ : ℝ) (φ : Sp N → ℝ), 0 < ρ ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (fun x : Sp N => x + a i.1) ⁻¹' Ω ∧
      (∀ x ∈ Ω, φ x = w i.1 x) ∧
      (∀ x ∈ Ω, fderiv ℝ φ x = fderiv ℝ (w i.1) x) ∧
      ((fun x => φ x • u.toFun (x + a i.1),
        fun x => φ x • u.grad (x + a i.1) +
          (fderiv ℝ φ x).smulRight (u.toFun (x + a i.1))) ∈
        W1p0 (ENNReal.ofReal p) (cube ρ 0)) := fun i =>
    exists_translated_W1p0_piece_generic hΩ hΩb (a := a i.1) (w := w i.1)
      (hwcs i.1 i.2) (hwcd i.1 i.2) (hwbound i.1 i.2) (hmove i.1 i.2) hp u
  let ρi : ι' → ℝ := fun i => Classical.choose (q i)
  let ψ : ι' → Sp N → ℝ := fun i => Classical.choose (Classical.choose_spec (q i))
  have hdata : ∀ i : ι', 0 < ρi i ∧ ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
      HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ (fun x : Sp N => x + a i.1) ⁻¹' Ω ∧
      (∀ x ∈ Ω, ψ i x = w i.1 x) ∧
      (∀ x ∈ Ω, fderiv ℝ (ψ i) x = fderiv ℝ (w i.1) x) ∧
      ((fun x => ψ i x • u.toFun (x + a i.1),
        fun x => ψ i x • u.grad (x + a i.1) +
          (fderiv ℝ (ψ i) x).smulRight (u.toFun (x + a i.1))) ∈
        W1p0 (ENNReal.ofReal p) (cube (ρi i) 0)) := by
    intro i
    dsimp [ψ, ρi]
    exact Classical.choose_spec (Classical.choose_spec (q i))
  let K : Set (Sp N) := ⋃ i ∈ (Finset.univ : Finset ι'), tsupport (ψ i)
  have hK : IsCompact K := by
    dsimp [K]
    exact Finset.univ.isCompact_biUnion (fun i hi => (hdata i).2.2.1)
  obtain ⟨ρ, hρ, hKcube⟩ := exists_cube_contains_compact_generic hK
  let vi : ι' → (Sp N → Tgt m) × (Sp N → Mat m N) := fun i =>
    (fun x => ψ i x • u.toFun (x + a i.1),
      fun x => ψ i x • u.grad (x + a i.1) +
        (fderiv ℝ (ψ i) x).smulRight (u.toFun (x + a i.1)))
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hvi : ∀ i : ι', vi i ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0) := by
    intro i
    obtain ⟨_, _, _, _, _, _, hpair⟩ := hdata i
    rcases hpair with ⟨_, hfun, hgrad, hweak⟩
    have hzero : ∀ x ∉ cube ρ 0, (vi i).1 x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport (ψ i) := by
        intro hts
        exact hx (hKcube (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hts⟩))
      have hz : ψ i x = 0 := by
        by_contra hne
        exact hnot (subset_tsupport (ψ i) (Function.mem_support.mpr hne))
      simp [vi, hz]
    exact ⟨hzero, hfun, hgrad, hweak⟩
  let V : (Sp N → Tgt m) × (Sp N → Mat m N) :=
    (∑ i : ι', (vi i).1, ∑ i : ι', (vi i).2)
  have hVsum : V = ∑ i : ι', vi i := by
    ext <;> simp [V, Prod.fst_sum, Prod.snd_sum]
  have hVmem : V ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0) := by
    rw [hVsum]
    exact finite_sum_mem_W1p0_generic Finset.univ vi (by simpa using hvi)
  refine ⟨ρ, V, hρ, hVmem, ?_, ?_⟩
  · intro x hx
    dsimp [V]
    change ((∑ i : ι', (vi i).1) x) = _
    rw [Finset.sum_apply]
    rw [show (Finset.univ : Finset ι') = s.attach by
      ext i
      simp [ι']]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_, _, _, _, hval, _, _⟩ := hdata i
    dsimp [vi]
    rw [hval x hx]
  · intro x hx
    dsimp [V]
    change ((∑ i : ι', (vi i).2) x) = _
    rw [Finset.sum_apply]
    rw [show (Finset.univ : Finset ι') = s.attach by
      ext i
      simp [ι']]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_, _, _, _, hval, hder, _⟩ := hdata i
    dsimp [vi]
    rw [hval x hx, hder x hx]

theorem exists_smooth_cutoff_with_deriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, χ x = 1) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ C := by
  obtain ⟨χ, hχ, hχcs, hχU, hχrange, hχone⟩ :=
    exists_smooth_cutoff_eq_one_on_compact_subset_open hK hU hKU
  obtain ⟨Kχ, hKχ⟩ := hχ.lipschitzWith_of_hasCompactSupport hχcs (by simp)
  refine ⟨χ, hχ, hχcs, hχU, hχrange, hχone, Kχ, ?_, ?_⟩
  · exact NNReal.coe_nonneg Kχ
  · intro x
    exact norm_fderiv_le_of_lipschitz ℝ hKχ

/-- Finite smooth bump covers in any finite-dimensional real normed space. This is the dimension-free
partition-of-unity input for the higher-dimensional segment-property approximation. -/
theorem exists_finite_smooth_subordinate_bump_cover_generic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {ι : Type*} (I : Finset ι) (U : ι → Set E)
    (hUopen : ∀ i ∈ I, IsOpen (U i)) (hcover : K ⊆ ⋃ i ∈ I, U i) :
    ∃ (J : Finset K) (b : K → E → ℝ) (idx : K → ι),
      K ⊆ ⋃ x ∈ J, Function.support (b x) ∧
      ∀ x, idx x ∈ I ∧ (x : E) ∈ U (idx x) ∧
        tsupport (b x) ⊆ U (idx x) ∧ HasCompactSupport (b x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (b x) ∧ b x x = 1 := by
  classical
  have hpick : ∀ x : K, ∃ i, i ∈ I ∧ (x : E) ∈ U i := by
    intro x
    rcases Set.mem_iUnion₂.mp (hcover x.2) with ⟨i, hi, hix⟩
    exact ⟨i, hi, hix⟩
  choose idx hidx hxU using hpick
  have hbump : ∀ x : K, ∃ f : E → ℝ,
      tsupport f ⊆ U (idx x) ∧ HasCompactSupport f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ f x = 1 := by
    intro x
    obtain ⟨f, hf, hcs, hts, hrange, hone⟩ :=
      exists_smooth_cutoff_eq_one_on_compact_subset_open isCompact_singleton
        (hUopen (idx x) (hidx x)) (by intro y hy; simpa using hy ▸ hxU x)
    refine ⟨f, hts, hcs, hf, hrange, ?_⟩
    exact hone (x : E) (by simp)
  choose b hbts hbcs hbcd hbr hbval using hbump
  have hcover' : K ⊆ ⋃ x : K, Function.support (b x) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Function.mem_support.mpr ?_⟩
    rw [hbval]
    norm_num
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun x : K => Function.support (b x))
    (fun x => (hbcd x).continuous.isOpen_support) hcover'
  exact ⟨J, b, idx, hJ,
    fun x => ⟨hidx x, hxU x, hbts x, hbcs x, hbcd x, hbval x⟩⟩

/-- A zero-boundary Sobolev pair on a cube in any finite dimension can be mollified to a
compactly supported smooth function with its derivative approximating the weak-gradient field in
the same `Lᵖ` norm. This is the global convolution step used after cutting off a Sobolev map on an
arbitrary open set. -/
theorem exists_smooth_compact_W1p0_approx_general
    {p ρ σ : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) (hσ : 0 < σ)
    {u : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hu : u ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Sp N → Tgt m, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.1) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - u.2) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε ∧
      ∀ y ∉ cube (ρ + 2 * σ) 0, φ y = 0 := by
  let η : ℕ → ContDiffBump (0 : Sp N) := fun n =>
    Homogenization.halfBump (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 1))
  have hrad : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    simpa [η, Homogenization.halfBump] using hrad
  have hu_mem := hu
  rcases hu with ⟨hzero, hfunLp, hgradLp, hweak⟩
  have hfunT := Homogenization.tendsto_eLpNorm_bump_convolution_sub hp hfunLp hη
  have hgradT := Homogenization.tendsto_eLpNorm_bump_convolution_sub hp hgradLp hη
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hpENN : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hfunEv : ∀ᶠ n : ℕ in atTop,
      eLpNorm ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.1 - u.1)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε :=
    (ENNReal.tendsto_nhds_zero.1 hfunT) _ hεpos
  have hgradEv : ∀ᶠ n : ℕ in atTop,
      eLpNorm ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.2 - u.2)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε :=
    (ENNReal.tendsto_nhds_zero.1 hgradT) _ hεpos
  have hradEv : ∀ᶠ n : ℕ in atTop, (η n).rOut < σ :=
    hη (Iio_mem_nhds hσ)
  obtain ⟨n, hnfun, hnrest⟩ := (hfunEv.and (hgradEv.and hradEv)).exists
  obtain ⟨hngrad, hnradius⟩ := hnrest
  let φ : Sp N → Tgt m :=
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.1
  have hloc : LocallyIntegrable u.1 volume :=
    hfunLp.locallyIntegrable hpENN
  have hφsmooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    exact (η n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (η n).contDiff_normed hloc
  have hφderiv : fderiv ℝ φ =
      (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.2 := by
    funext x
    exact (Homogenization.W1p0.fderiv_convolution_eq_convolution_grad hp hu_mem (η n) x)
  have hsupp := Homogenization.W1p0.convolution_support_subset_enlarged_cube hzero (η n)
  have hφcs : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isBounded_cube (ρ + 2 * (η n).rOut) (0 : Sp N)).isCompact_closure
    intro x hx
    by_contra hne
    exact hx (subset_closure (hsupp hne))
  refine ⟨φ, hφcs, hφsmooth, ?_, ?_, ?_⟩
  · exact hnfun
  · rw [hφderiv]
    exact hngrad
  · intro y hy
    by_contra hne
    have hySupport : y ∈ Function.support φ := by
      simpa [Function.mem_support] using hne
    exact hy ((SubaddCube.cube_subset_cube (by linarith) 0) (hsupp hySupport))

/-- Localize an arbitrary Sobolev map by an interior smooth cutoff, then mollify the resulting
zero-boundary pair on an enclosing cube. This gives simultaneous local approximation of the value
and the product-rule gradient without assuming any regularity of the boundary of `Ω`. -/
theorem exists_mollified_cutoff_approx_general
    {r ρ σ : ℝ} (hr : 1 ≤ r) (hρ : 0 < ρ) (hσ : 0 < σ)
    {Ω : Set (Sp N)} (hΩ : GoodDomain Ω)
    (u : W1p N m (ENNReal.ofReal r) Ω) (χ : Sp N → ℝ)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχΩ : tsupport χ ⊆ Ω) (hχcube : tsupport χ ⊆ cube ρ 0)
    (hχrange : ∀ y, |χ y| ≤ 1)
    (hχgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ χ y‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Sp N → Tgt m, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - fun y => χ y • u.toFun y) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - fun y =>
        χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y))
        (ENNReal.ofReal r) volume ≤ ENNReal.ofReal ε ∧
      ∀ y ∉ cube (ρ + 2 * σ) 0, φ y = 0 := by
  letI : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  obtain ⟨C, hC, hCgrad⟩ := hχgrad
  have hχzero : ∀ y ∉ cube ρ 0, χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hχcube h)
  have hχW1p0 :
      ((fun y => χ y • u.toFun y),
        (fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y))) ∈
        W1p0 (ENNReal.ofReal r) (cube ρ 0) := by
    exact Homogenization.cutoff_mem_W1p0 hΩ.1 hΩ.2.1 u.memLp u.memLp_grad u.weak
      hχsmooth hχΩ hχzero hχrange hC hCgrad
  exact exists_smooth_compact_W1p0_approx_general hr hρ hσ hχW1p0 hε

/-- Mollify a finite `W1p0` assembly and transfer its global convolution error to the
original Sobolev field on an open set where the assembled value and gradient agree exactly. -/
theorem exists_smooth_approx_of_W1p0_assembly_generic
    {N m : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {p ρ σ ε : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) (hσ : 0 < σ) (hε : 0 < ε)
    (u : W1p N m (ENNReal.ofReal p) Ω)
    (V : (Sp N → Tgt m) × (Sp N → Mat m N))
    (hV : V ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0))
    (hvalue : ∀ x ∈ Ω, V.1 x = u.toFun x)
    (hgradient : ∀ x ∈ Ω, V.2 x = u.grad x) :
    ∃ φ : Sp N → Tgt m, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - u.grad) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  have hsmall : 0 < ε / 2 := by linarith
  obtain ⟨φ, hφcs, hφcd, hφfun, hφgrad, _⟩ :=
    exists_smooth_compact_W1p0_approx_general hp hρ hσ hV hsmall
  have hfunEq : (fun x => φ x - u.toFun x) =ᵐ[volume.restrict Ω]
      (fun x => φ x - V.1 x) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
    filter_upwards [] with x hx
    rw [hvalue x hx]
  have hgradEq : (fun x => fderiv ℝ φ x - u.grad x) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ φ x - V.2 x) := by
    apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
    filter_upwards [] with x hx
    rw [hgradient x hx]
  refine ⟨φ, hφcs, hφcd, ?_, ?_⟩
  · change eLpNorm (fun x => φ x - u.toFun x) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ ENNReal.ofReal ε
    rw [eLpNorm_congr_ae hfunEq]
    calc
      eLpNorm (fun x => φ x - V.1 x) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm (fun x => φ x - V.1 x) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (ε / 2) := hφfun
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  · change eLpNorm (fun x => fderiv ℝ φ x - u.grad x) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ ENNReal.ofReal ε
    rw [eLpNorm_congr_ae hgradEq]
    calc
      eLpNorm (fun x => fderiv ℝ φ x - V.2 x) (ENNReal.ofReal p)
          (volume.restrict Ω) ≤
          eLpNorm (fun x => fderiv ℝ φ x - V.2 x) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (ε / 2) := hφgrad
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 6000000 in
/-- If a finite zero-boundary Sobolev assembly already approximates a field and its weak
gradient, convolution gives one smooth compactly supported approximation with both errors small. -/
theorem exists_smooth_approx_of_W1p0_assembly_errors_generic
    {N m : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {p ρ σ ε : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) (hσ : 0 < σ) (hε : 0 < ε)
    (u : W1p N m (ENNReal.ofReal p) Ω)
    (V : (Sp N → Tgt m) × (Sp N → Mat m N))
    (hV : V ∈ W1p0 (ENNReal.ofReal p) (cube ρ 0))
    (hfun : eLpNorm (V.1 - u.toFun) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2))
    (hgrad : eLpNorm (V.2 - u.grad) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2)) :
    ∃ φ : Sp N → Tgt m, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - u.grad) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  have hsmall : 0 < ε / 2 := by linarith
  obtain ⟨φ, hφcs, hφcd, hφfun, hφgrad, _⟩ :=
    exists_smooth_compact_W1p0_approx_general hp hρ hσ hV hsmall
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  have hpENN : 1 ≤ p' := by simpa [p'] using ENNReal.ofReal_le_ofReal hp
  have hφfun' : eLpNorm (φ - V.1) p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ eLpNorm (φ - V.1) p' volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (ε / 2) := hφfun
  have hφgrad' : eLpNorm (fderiv ℝ φ - V.2) p'
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ eLpNorm (fderiv ℝ φ - V.2) p' volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (ε / 2) := hφgrad
  have hφmeas : AEStronglyMeasurable φ (volume.restrict Ω) :=
    hφcd.continuous.aestronglyMeasurable.restrict
  have hφderivMeas : AEStronglyMeasurable (fderiv ℝ φ) (volume.restrict Ω) :=
    (hφcd.continuous_fderiv (by norm_num : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).aestronglyMeasurable.restrict
  have hVfunMeas : AEStronglyMeasurable V.1 (volume.restrict Ω) := hV.2.1.1.restrict
  have hVgradMeas : AEStronglyMeasurable V.2 (volume.restrict Ω) := hV.2.2.1.1.restrict
  have huFunMeas : AEStronglyMeasurable u.toFun (volume.restrict Ω) := u.memLp.1
  have huGradMeas : AEStronglyMeasurable u.grad (volume.restrict Ω) := u.memLp_grad.1
  have hsplitFun : (fun x => φ x - u.toFun x) =
      (fun x => (φ x - V.1 x) + (V.1 x - u.toFun x)) := by
    funext x
    abel
  have hsplitGrad : (fun x => fderiv ℝ φ x - u.grad x) =
      (fun x => (fderiv ℝ φ x - V.2 x) + (V.2 x - u.grad x)) := by
    funext x
    abel
  have hfunBound : eLpNorm ((φ - V.1) + (V.1 - u.toFun)) p'
      (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ eLpNorm (φ - V.1) p' (volume.restrict Ω) +
          eLpNorm (V.1 - u.toFun) p' (volume.restrict Ω) :=
        MeasureTheory.eLpNorm_add_le
          (f := fun x => φ x - V.1 x) (g := fun x => V.1 x - u.toFun x)
          (hφmeas.sub hVfunMeas) (hVfunMeas.sub huFunMeas) hpENN
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hφfun' hfun
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith : 0 ≤ ε / 2) (by linarith : 0 ≤ ε / 2)]
        congr 1
        ring
  have hgradBound : eLpNorm ((fderiv ℝ φ - V.2) + (V.2 - u.grad)) p'
      (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ eLpNorm (fderiv ℝ φ - V.2) p' (volume.restrict Ω) +
          eLpNorm (V.2 - u.grad) p' (volume.restrict Ω) :=
        MeasureTheory.eLpNorm_add_le
          (f := fun x => fderiv ℝ φ x - V.2 x) (g := fun x => V.2 x - u.grad x)
          (hφderivMeas.sub hVgradMeas) (hVgradMeas.sub huGradMeas) hpENN
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hφgrad' hgrad
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith : 0 ≤ ε / 2) (by linarith : 0 ≤ ε / 2)]
        congr 1
        ring
  refine ⟨φ, hφcs, hφcd, ?_, ?_⟩
  · change eLpNorm (fun x => φ x - u.toFun x) p' (volume.restrict Ω) ≤ _
    rw [hsplitFun]
    exact hfunBound
  · change eLpNorm (fun x => fderiv ℝ φ x - u.grad x) p' (volume.restrict Ω) ≤ _
    rw [hsplitGrad]
    exact hgradBound

set_option maxHeartbeats 6000000 in
/-- A bounded domain with the segment property admits linked smooth compactly supported
approximants to every Sobolev map, in every finite dimension. -/
theorem exists_smooth_compact_approx_w1p_segment_generic
    {N m : ℕ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hseg : SegmentProperty Ω)
    {p : ℝ} (hp : 1 ≤ p) [Nontrivial (Tgt m)]
    (u : W1p N m (ENNReal.ofReal p) Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Sp N → Tgt m, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ - u.grad) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  classical
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp' : 1 ≤ p' := by simpa [p'] using ENNReal.ofReal_le_ofReal hp
  have hpTop : p' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmall : 0 < ε / 4 := by linarith
  obtain ⟨I, U, d, J, idx, w, hU, hcover, hmove, hpw, hsum, hfun, hgrad⟩ :=
    exists_segment_partition_strong_gradient_approximation_generic hΩ hbounded hseg
      hp' hpTop u
  have hfunEv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => (∑ j ∈ J.attach, w j x • u.toFun (x + t • d (idx j))) -
        u.toFun x) p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 4) := by
    exact (ENNReal.tendsto_nhds_zero.mp hfun) _ (ENNReal.ofReal_pos.mpr hsmall)
  have hgradEv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => (∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) +
        (∑ j ∈ J.attach, (fderiv ℝ (w j) x).smulRight
          (u.toFun (x + t • d (idx j)))) - u.grad x)
        p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 4) := by
    exact (ENNReal.tendsto_nhds_zero.mp hgrad) _ (ENNReal.ofReal_pos.mpr hsmall)
  have htlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hsmallStep : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => (∑ j ∈ J.attach, w j x • u.toFun (x + t • d (idx j))) -
        u.toFun x) p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 4) ∧
      eLpNorm (fun x => (∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) +
        (∑ j ∈ J.attach, (fderiv ℝ (w j) x).smulRight
          (u.toFun (x + t • d (idx j)))) - u.grad x)
        p' (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 4) ∧ 0 < t ∧ t < 1 := by
    filter_upwards [hfunEv, hgradEv, self_mem_nhdsWithin, htlt]
      with t hf hg ht0 ht1
    exact ⟨hf, hg, ht0, ht1⟩
  obtain ⟨t, ht⟩ := hsmallStep.exists
  rcases ht with ⟨htfun, htgrad, ht0, ht1⟩
  let a : {x // x ∈ closure Ω} → Sp N := fun j =>
    if hj : j ∈ J then t • d (idx ⟨j, hj⟩) else 0
  let wTotal : {x // x ∈ closure Ω} → Sp N → ℝ := fun j =>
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
  have hmove' : ∀ j ∈ J, closure Ω ∩ tsupport (wTotal j) ⊆
      (fun x : Sp N => x + a j) ⁻¹' Ω := by
    intro j hj x hx
    have hxU : x ∈ U (idx ⟨j, hj⟩) := by
      have h := (hpw ⟨j, hj⟩).2.2.2.1 (by simpa [wTotal, hj] using hx.2)
      exact h
    simpa [a, hj] using hmove (idx ⟨j, hj⟩) x hx.1 hxU t ht0 ht1
  obtain ⟨ρ, V, hρ, hV, hVfun, hVgrad⟩ :=
    exists_finite_translated_W1p0_sum_generic hΩ hbounded J a wTotal
      hwcs hwcd hwbound hmove' hp u
  have hVfunErr : eLpNorm (V.1 - u.toFun) p' (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 4) := by
    have heq : (fun x => V.1 x - u.toFun x) =ᵐ[volume.restrict Ω]
        (fun x => (∑ j ∈ J.attach, w j x • u.toFun (x + t • d (idx j))) - u.toFun x) := by
      apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
      filter_upwards [] with x hx
      have hval := hVfun x hx
      simpa [a, wTotal] using congrArg (fun z : Tgt m => z - u.toFun x) hval
    change eLpNorm (fun x => V.1 x - u.toFun x) p' (volume.restrict Ω) ≤ _
    rw [eLpNorm_congr_ae heq]
    exact htfun
  have hVgradErr : eLpNorm (V.2 - u.grad) p' (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 4) := by
    have heq : (fun x => V.2 x - u.grad x) =ᵐ[volume.restrict Ω]
        (fun x => (∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) +
          (∑ j ∈ J.attach, (fderiv ℝ (w j) x).smulRight
            (u.toFun (x + t • d (idx j)))) - u.grad x) := by
      apply (MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2
      filter_upwards [] with x hx
      have hsumD : ∑ j ∈ J.attach, fderiv ℝ (w j) x = 0 :=
        sum_fderiv_segment_partition_eq_zero_generic hΩ w
          (fun j => (hpw j).2.2.1) hsum x hx
      have hcor := sum_covector_smulRight_sub_of_sum_eq_zero J.attach
        (fun j => fderiv ℝ (w j) x)
        (fun j => u.toFun (x + t • d (idx j))) (u.toFun x) hsumD
      have hval := hVgrad x hx
      have hV' : V.2 x =
          (∑ j ∈ J.attach, w j x • u.grad (x + t • d (idx j))) +
            ∑ j ∈ J.attach, (fderiv ℝ (w j) x).smulRight
              (u.toFun (x + t • d (idx j))) := by
        simpa [a, wTotal, Finset.sum_add_distrib] using hval
      rw [hV']
    change eLpNorm (fun x => V.2 x - u.grad x) p' (volume.restrict Ω) ≤ _
    rw [eLpNorm_congr_ae heq]
    exact htgrad
  have hhalf : 0 ≤ ε / 2 := by linarith
  have hfunHalf : eLpNorm (V.1 - u.toFun) p' (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 2) := hVfunErr.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hgradHalf : eLpNorm (V.2 - u.grad) p' (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 2) := hVgradErr.trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact exists_smooth_approx_of_W1p0_assembly_errors_generic hΩ hp hρ
    (by positivity) hε u V hV hfunHalf hgradHalf

/-- Replace a Sobolev map by a smooth function on an interior compact set. The difference is a
zero-boundary correction in an interior cube, so the construction is valid on arbitrary bounded
open domains. Both the function and weak gradient errors are controlled by the same mollification
tolerance. -/
theorem exists_local_smooth_W1p_replacement
    {r ρ σ : ℝ} (hr : 1 ≤ r) (hρ : 0 < ρ) (hσ : 0 < σ)
    {Ω : Set (Sp N)} (hΩ : GoodDomain Ω)
    (hinner : cube (ρ + 2 * σ) 0 ⊆ Ω)
    (u : W1p N m (ENNReal.ofReal r) Ω) (χ : Sp N → ℝ)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχΩ : tsupport χ ⊆ Ω) (hχcube : tsupport χ ⊆ cube ρ 0)
    (hχrange : ∀ y, |χ y| ≤ 1)
    (hχgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ χ y‖ ≤ C)
    {K : Set (Sp N)} (hKcube : K ⊆ cube ρ 0)
    (hχone : ∀ y ∈ K, χ y = 1)
    (hχdzero : ∀ y ∈ K, fderiv ℝ χ y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Sp N → Tgt m, ∃ w : W1p N m (ENNReal.ofReal r) Ω,
      HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      w.toFun = u.toFun + (φ - fun y => χ y • u.toFun y) ∧
      w.grad = u.grad + (fderiv ℝ φ - fun y =>
        χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y)) ∧
      eLpNorm (w.toFun - u.toFun) (ENNReal.ofReal r) (volume.restrict Ω) ≤
        ENNReal.ofReal ε ∧
      eLpNorm (w.grad - u.grad) (ENNReal.ofReal r) (volume.restrict Ω) ≤
        ENNReal.ofReal ε ∧
      (∀ y ∈ K, w.toFun y = φ y) ∧
      (∀ y ∈ K, w.grad y = fderiv ℝ φ y) := by
  letI : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  obtain ⟨φ, hφcs, hφsmooth, hφfunerr, hφgraderr, hφzero⟩ :=
    exists_mollified_cutoff_approx_general hr hρ hσ hΩ u χ hχsmooth hχΩ hχcube
      hχrange hχgrad hε
  let φpair : (Sp N → Tgt m) × (Sp N → Mat m N) := (φ, fderiv ℝ φ)
  let χpair : (Sp N → Tgt m) × (Sp N → Mat m N) :=
    (fun y => χ y • u.toFun y,
      fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y))
  have hφpair : φpair ∈ W1p0 (ENNReal.ofReal r) (cube (ρ + 2 * σ) 0) := by
    have hderiv : Continuous (fderiv ℝ φ) := hφsmooth.continuous_fderiv (by simp)
    have hderivcs : HasCompactSupport (fderiv ℝ φ) := hφcs.fderiv (𝕜 := ℝ)
    obtain ⟨L, hL⟩ := hφsmooth.lipschitzWith_of_hasCompactSupport hφcs (by simp)
    refine ⟨hφzero, hφsmooth.continuous.memLp_of_hasCompactSupport hφcs,
      hderiv.memLp_of_hasCompactSupport hderivcs, ?_⟩
    exact hL.hasWeakGrad univ
  have hχpair : χpair ∈ W1p0 (ENNReal.ofReal r) (cube ρ 0) := by
    obtain ⟨C, hC, hCgrad⟩ := hχgrad
    have hχzero : ∀ y ∉ cube ρ 0, χ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hχcube h)
    exact Homogenization.cutoff_mem_W1p0 hΩ.1 hΩ.2.1 u.memLp u.memLp_grad u.weak
      hχsmooth hχΩ hχzero hχrange hC hCgrad
  have hχpairBig : χpair ∈ W1p0 (ENNReal.ofReal r) (cube (ρ + 2 * σ) 0) :=
    Homogenization.W1p0.mono_of_subset
      (SubaddCube.cube_subset_cube (by linarith [hσ]) 0) hχpair
  have hχpairNeg : (-1 : ℝ) • χpair ∈
      W1p0 (ENNReal.ofReal r) (cube (ρ + 2 * σ) 0) :=
    Homogenization.W1p0.smul hχpairBig (-1 : ℝ)
  let corr : (Sp N → Tgt m) × (Sp N → Mat m N) := φpair + (-1 : ℝ) • χpair
  have hcorr : corr ∈ W1p0 (ENNReal.ofReal r) (cube (ρ + 2 * σ) 0) := by
    exact Homogenization.W1p0.add subset_rfl subset_rfl hφpair hχpairNeg
  let Q : Fin 1 → Set (Sp N) := fun _ => cube (ρ + 2 * σ) 0
  let V : Fin 1 → (Sp N → Tgt m) × (Sp N → Mat m N) := fun _ => corr
  have hV : ∀ i, V i ∈ W1p0 (ENNReal.ofReal r) (Q i) := by
    intro i
    simpa [Q, V] using hcorr
  obtain ⟨w, hwfun, hwgrad⟩ :=
    Homogenization.W1p.add_finiteCubeCorrection hΩ.1 hΩ.2.1 u
      (Q := Q) (v := V) (fun i => hinner) hV
  have hsumFun : (Homogenization.finiteCubeCorrection V).1 = corr.1 := by
    simp [Homogenization.finiteCubeCorrection, V]
  have hsumGrad : (Homogenization.finiteCubeCorrection V).2 = corr.2 := by
    simp [Homogenization.finiteCubeCorrection, V]
  have hcorrFun : corr.1 = φ - (fun y => χ y • u.toFun y) := by
    funext y
    simp [corr, φpair, χpair, sub_eq_add_neg, Pi.smul_apply, smul_eq_mul]
  have hcorrGrad : corr.2 = fderiv ℝ φ -
      (fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y)) := by
    funext y
    simp [corr, φpair, χpair, sub_eq_add_neg, Pi.smul_apply, smul_eq_mul]
    abel_nf
  have hwfun' : w.toFun = u.toFun +
      (φ - fun y => χ y • u.toFun y) := by
    rw [hwfun, hsumFun, hcorrFun]
  have hwgrad' : w.grad = u.grad + (fderiv ℝ φ -
      fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y)) := by
    rw [hwgrad, hsumGrad, hcorrGrad]
  have hfunerr' : eLpNorm (w.toFun - u.toFun) (ENNReal.ofReal r)
      (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    have heq : w.toFun - u.toFun = φ - (fun y => χ y • u.toFun y) := by
      funext y
      rw [hwfun']
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    rw [heq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hφfunerr
  have hgraderr' : eLpNorm (w.grad - u.grad) (ENNReal.ofReal r)
      (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    have heq : w.grad - u.grad = fderiv ℝ φ -
        (fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y)) := by
      funext y
      rw [hwgrad']
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    rw [heq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hφgraderr
  refine ⟨φ, w, hφcs, hφsmooth, hwfun', hwgrad', hfunerr', hgraderr', ?_, ?_⟩
  · intro y hy
    simp [hwfun', Pi.add_apply, Pi.sub_apply, hχone y hy]
  · intro y hy
    simp [hwgrad', Pi.add_apply, Pi.sub_apply, hχone y hy, hχdzero y hy]

set_option maxHeartbeats 2000000 in
/-- A smooth compactly supported field whose support lies strictly inside a cube, together with
its classical derivative, is an admissible zero-boundary Sobolev pair on that cube. -/
theorem smooth_compact_pair_mem_W1p0
    {r R : ℝ} (hr : 1 ≤ r) (hR : 0 < R)
    {φ : Sp N → Tgt m} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφcs : HasCompactSupport φ)
    (hφzero : ∀ y ∉ cube R 0, φ y = 0) :
    (φ, fderiv ℝ φ) ∈ W1p0 (ENNReal.ofReal r) (cube R 0) := by
  letI : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have hderiv : Continuous (fderiv ℝ φ) :=
    hφ.continuous_fderiv (by simp)
  have hderivcs : HasCompactSupport (fderiv ℝ φ) := hφcs.fderiv (𝕜 := ℝ)
  have hLip : ∃ K : ℝ≥0, LipschitzWith K φ :=
    hφ.lipschitzWith_of_hasCompactSupport hφcs (by simp)
  rcases hLip with ⟨K, hK⟩
  refine ⟨hφzero, hφ.continuous.memLp_of_hasCompactSupport hφcs,
    hderiv.memLp_of_hasCompactSupport hderivcs, ?_⟩
  exact hK.hasWeakGrad univ

/-- Restricting a zero-boundary pair to its open domain gives the corresponding `W¹ᵖ` field. -/
noncomputable def W1p.ofW1p0_pair
    {r : ℝ} (hr : 1 ≤ r) {Ω : Set (Sp N)}
    {f : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hpair : (f, g) ∈ W1p0 (ENNReal.ofReal r) Ω) :
    W1p N m (ENNReal.ofReal r) Ω := by
  letI : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  exact {
    toFun := f
    grad := g
    memLp := MemLp.restrict Ω hpair.2.1
    memLp_grad := MemLp.restrict Ω hpair.2.2.1
    weak := fun ψ hψ hψcs hψsupp v =>
      hpair.2.2.2 ψ hψ hψcs (hψsupp.trans (subset_univ Ω)) v }

/-- A smooth compactly supported field, restricted to any open domain, is an element of `W¹ᵖ`. -/
noncomputable def W1p.of_smooth_compact
    {r : ℝ} (hr : 1 ≤ r) {Ω : Set (Sp N)}
    {φ : Sp N → Tgt m} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφcs : HasCompactSupport φ) :
    W1p N m (ENNReal.ofReal r) Ω := by
  letI : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have hderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hderivcs : HasCompactSupport (fderiv ℝ φ) := hφcs.fderiv (𝕜 := ℝ)
  let hLip := hφ.lipschitzWith_of_hasCompactSupport hφcs (by simp)
  let K : ℝ≥0 := Classical.choose hLip
  have hK : LipschitzWith K φ := Classical.choose_spec hLip
  exact {
    toFun := φ
    grad := fderiv ℝ φ
    memLp := MemLp.restrict Ω (hφ.continuous.memLp_of_hasCompactSupport hφcs)
    memLp_grad := MemLp.restrict Ω (hderiv.memLp_of_hasCompactSupport hderivcs)
    weak := fun ψ hψ hψcs hψsupp v =>
      hK.hasWeakGrad univ ψ hψ hψcs (hψsupp.trans (subset_univ Ω)) v }

set_option maxHeartbeats 10000000 in
/-- On an arbitrary bounded open set, a smooth compactly supported cutoff times a Sobolev field
defines a zero-boundary pair on a large ambient cube. Convolution there gives a globally smooth,
compactly supported field that approximates both the product and its weak-gradient formula in
`Lᵖ`, without any regularity assumption on the boundary. -/
theorem exists_smooth_approx_of_compact_cutoff
    {r : ℝ} (hr : 1 ≤ r) {Ω : Set (Sp N)} (hΩ : GoodDomain Ω)
    (u : W1p N m (ENNReal.ofReal r) Ω) (χ : Sp N → ℝ)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχΩ : tsupport χ ⊆ Ω) (hχrange : ∀ y, |χ y| ≤ 1)
    (hχgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ χ y‖ ≤ C)
    {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    ∃ φ : Sp N → Tgt m,
      HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - (fun y => χ y • u.toFun y)) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ φ -
        (fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y)))
        (ENNReal.ofReal r) volume ≤ ENNReal.ofReal ε := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hpTop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  letI : Fact (1 ≤ p) := ⟨by simpa [p] using ENNReal.ofReal_le_ofReal hr⟩
  obtain ⟨R, hR⟩ := hΩ.2.1.closure.subset_closedBall (0 : Sp N)
  let s : ℝ := max R 0 + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hRs : R < s := by dsimp [s]; linarith [le_max_left R 0]
  let ρ : ℝ := 2 * s
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hΩcube : Ω ⊆ cube ρ 0 := by
    intro y hy
    rw [← Homogenization.ball_eq_cube hs]
    exact Metric.closedBall_subset_ball hRs (hR (subset_closure hy))
  obtain ⟨C, hC, hCgrad⟩ := hχgrad
  have hχzero : ∀ y ∉ Ω, χ y = 0 := by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hχΩ h))
  have hχpair :
      ((fun y => χ y • u.toFun y),
        (fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y))) ∈
          W1p0 p Ω :=
    Homogenization.cutoff_mem_W1p0 (p := r) hΩ.1 hΩ.2.1
      (w := u.toFun) (g := u.grad) u.memLp u.memLp_grad u.weak
      hχsmooth hχΩ hχzero hχrange (C := C) hC hCgrad
  have hχpairCube :
      ((fun y => χ y • u.toFun y),
        (fun y => χ y • u.grad y + (fderiv ℝ χ y).smulRight (u.toFun y))) ∈
          W1p0 p (cube ρ 0) :=
    Homogenization.W1p0.mono_of_subset hΩcube hχpair
  obtain ⟨φ, hφcs, hφsmooth, hφfunerr, hφgraderr, hφzero⟩ :=
    exists_smooth_compact_W1p0_approx_general hr hρ hσ hχpairCube hε
  refine ⟨φ, hφcs, hφsmooth, ?_, ?_⟩
  · simpa using hφfunerr
  · simpa using hφgraderr

/-- A finite piecewise-affine target admits a weak recovery family with vanishing energy error.
The explicit finiteness assumption is discharged in the full theorem from the growth bound. -/
theorem exists_pwaffine_weak_recovery_with_limsup
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hQfinite : ∀ F, QW W F ≠ ⊤)
    (hcoer : IsCoercive r W) (hformula : QW W = ZW W)
    (u : W1p N m (ENNReal.ofReal r) Ω)
    (hu : u ∈ AffSet (ENNReal.ofReal r) Ω)
    (hEnergyFinite : energy (QW W) u ≠ ⊤) :
    ∃ w : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω w u ∧
      (∀ n, energy W (w n) ≤ energy (QW W) u +
        volume Ω * ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
      (∀ n, energy (QW W) u ≤ energy W (w n)) ∧
      (∀ n, w n ∈ AffSet (ENNReal.ofReal r) Ω) := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by dsimp [p]; exact ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p := le_of_lt hp
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  have hδ (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hstages : ∀ n : ℕ, ∃ w : W1p N m p Ω, ∃ g : Sp N → Tgt m,
      w.toFun = u.toFun + g ∧ w.grad = u.grad + fderiv ℝ g ∧
      (∃ K : ℝ≥0, LipschitzWith K g) ∧
      (∀ x, x ∉ Ω → g x = 0) ∧
      (∃ b : ℝ, 0 ≤ b ∧ (∀ x, ‖g x‖ ≤ b) ∧
        ENNReal.ofReal b ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
      energy W w ≤ energy (QW W) u +
        volume Ω * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      energy (QW W) u ≤ energy W w ∧
      w ∈ AffSet p Ω := by
    intro n
    obtain ⟨wSeq, gSeq, hfun, hgrad, hLip, hLipUniform, hzero, ⟨bSeq, hbSeq, hbound⟩,
        henergy, henergyLower, hAffine⟩ :=
      exists_pwaffine_energy_competitor hr hΩ hQfinite hformula u hu
        (ε := 1 / ((n : ℝ) + 1)) (hδ n)
    have hsmall : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (bSeq k) <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      have hmem : Set.Iio (ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∈ 𝓝 (0 : ℝ≥0∞) :=
        isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hδ n))
      have hevent := hbSeq.eventually hmem
      filter_upwards [hevent] with k hk
      exact hk
    obtain ⟨k, hk⟩ := hsmall.exists
    have hbSeq0 : 0 ≤ bSeq k := le_trans (norm_nonneg (gSeq k 0)) (hbound k 0)
    exact ⟨wSeq k, gSeq k, hfun k, hgrad k, hLip k, hzero k,
      ⟨bSeq k, hbSeq0, hbound k, le_of_lt hk⟩, henergy k, henergyLower k,
      hAffine k⟩
  choose w g hfun hgrad hLip hzero hbound henergy henergyLower hAffine using hstages
  let b : ℕ → ℝ := fun n => Classical.choose (hbound n)
  have hb0 (n : ℕ) : 0 ≤ b n := (Classical.choose_spec (hbound n)).1
  have hgbound (n : ℕ) : ∀ x, ‖g n x‖ ≤ b n := (Classical.choose_spec (hbound n)).2.1
  have hbsmall (n : ℕ) : ENNReal.ofReal (b n) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := (Classical.choose_spec (hbound n)).2.2
  have hbT : Tendsto (fun n : ℕ => ENNReal.ofReal (b n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (0 : ℝ≥0∞))
      (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    · exact tendsto_const_nhds
    · rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards [] with n
      exact bot_le
    · exact Filter.Eventually.of_forall hbsmall
  have hLip' (n : ℕ) : ∃ K : ℝ≥0, LipschitzWith K (g n) := hLip n
  have hzero' (n : ℕ) (x : Sp N) (hx : x ∉ Ω) : g n x = 0 := hzero n x hx
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hfunMem (n : ℕ) : MemLp (g n) p μ := by
    obtain ⟨K, hK⟩ := hLip' n
    apply MemLp.of_le_mul (c := b n) (memLp_const (1 : ℝ))
      hK.continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hgbound n x
  have hfunSmall : WeakLpTendsto p Ω g 0 :=
    weakLpTendsto_zero_of_varyingLipschitz_vanishing_bound hΩ.2.1 hLip' b hbT hgbound
  have hfunTarget : MemLp u.toFun p μ := u.memLp
  have hfunWeak := weakLpTendsto_add_const_of_zero hfunTarget hfunMem hfunSmall
  have hfunWeak' : WeakLpTendsto p Ω (fun n => (w n).toFun) u.toFun := by
    have heq : (fun n x => (w n).toFun x) = fun n x => u.toFun x + g n x := by
      funext n x
      exact congrFun (hfun n) x
    rw [heq]
    exact hfunWeak
  have henergyBound : ∀ n, energy W (w n) ≤
      energy (QW W) u + volume Ω * 1 := by
    intro n
    calc
      energy W (w n) ≤ energy (QW W) u + volume Ω *
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := henergy n
      _ ≤ energy (QW W) u + volume Ω * 1 := by
        gcongr
        · simpa only [ENNReal.ofReal_one] using
            (ENNReal.ofReal_le_ofReal (show 1 / ((n : ℝ) + 1) ≤ 1 by
              have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              have hden : 0 < (n : ℝ) + 1 := by linarith
              apply (div_le_one hden).2
              linarith))
  have hB : (energy (QW W) u + volume Ω * 1) + 1 ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact ENNReal.add_ne_top.mpr ⟨hEnergyFinite,
        ENNReal.mul_ne_top hΩ.2.1.measure_lt_top.ne ENNReal.one_ne_top⟩
    · exact ENNReal.one_ne_top
  obtain ⟨L, hLtop, hL⟩ := coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
    (p := r) (Ω := Ω) (W := W) (u := w) (lt_trans zero_lt_one hr) hcoer
    (fun n => (henergyBound n).trans (le_add_right le_rfl)) hB
  have hderivMem (n : ℕ) : MemLp (fderiv ℝ (g n)) p μ := by
    obtain ⟨K, hK⟩ := hLip' n
    exact memLp_fderiv_of_lipschitz_bounded_domain hΩ.2.1 hK
  have htargetGradMem : MemLp u.grad p μ := u.memLp_grad
  have hderivBound (n : ℕ) : eLpNorm (fderiv ℝ (g n)) p μ ≤
      L + eLpNorm u.grad p μ := by
    have heq : (fun x : Sp N => fderiv ℝ (g n) x) = (w n).grad - u.grad := by
      funext x
      rw [hgrad n]
      simp
    calc
      eLpNorm (fderiv ℝ (g n)) p μ = eLpNorm ((w n).grad - u.grad) p μ := by
        exact congrArg (fun f : Sp N → Mat m N => eLpNorm f p μ) heq
      _ ≤ eLpNorm (w n).grad p μ + eLpNorm u.grad p μ :=
        eLpNorm_sub_le (w n).memLp_grad.1 htargetGradMem.1 hp1
      _ ≤ L + eLpNorm u.grad p μ := by gcongr; exact hL n
  have hderivBoundTop : L + eLpNorm u.grad p μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hLtop, u.memLp_grad.eLpNorm_ne_top⟩
  have hdist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v) atTop (𝓝 0) := by
    intro ψ hψ hψcs v
    exact tendsto_integral_smul_fderiv_of_glued_amplitude_varyingLipschitz hr.le
      hLip' b hbT hgbound hψ hψcs v
  have hderivZero (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Ω → fderiv ℝ (g n) x = 0 :=
    ae_fderiv_eq_zero_of_lipschitz_zero_outside hΩ.1 (Classical.choose_spec (hLip' n))
      (hzero' n)
  have hdistMatrix : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
    intro Ψ hΨ hΨcs
    exact tendsto_integral_restricted_smooth_matrixField_of_varyingLipschitz_distributional_gradient
      hΩ.1 hLip' hdist hderivZero Ψ hΨ hΨcs
  have hgradZero : WeakLpTendsto p Ω (fun n x => fderiv ℝ (g n) x) 0 :=
    weakLpTendsto_of_distributional_tests_of_uniform_bound hΩ.1 hΩ.2.1 hp hpTop
      hderivMem hderivBoundTop hderivBound hdistMatrix
  have hgradWeak := weakLpTendsto_add_const_of_zero htargetGradMem hderivMem hgradZero
  have hgradWeak' : WeakLpTendsto p Ω (fun n => (w n).grad) u.grad := by
    have heq : (fun n x => (w n).grad x) = fun n x => u.grad x + fderiv ℝ (g n) x := by
      funext n x
      exact congrFun (hgrad n) x
    rw [heq]
    exact hgradWeak
  exact ⟨w, ⟨hfunWeak', hgradWeak'⟩, henergy, henergyLower, hAffine⟩

 /-- The finite-cell formula supplies a lower bound for the glued piecewise-affine competitors,
so the affine-target recovery sequence has exact energy convergence without using the
Acerbi--Fusco lower-semicontinuity theorem. -/
theorem exists_pwaffine_weak_recovery_energy_tendsto
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hQfinite : ∀ F, QW W F ≠ ⊤)
    (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W) (u : W1p N m (ENNReal.ofReal r) Ω)
    (hu : u ∈ AffSet (ENNReal.ofReal r) Ω)
    (hEnergyFinite : energy (QW W) u ≠ ⊤) :
    ∃ w : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω w u ∧
      Tendsto (fun n => energy W (w n)) atTop (𝓝 (energy (QW W) u)) ∧
      (∀ n, w n ∈ AffSet (ENNReal.ofReal r) Ω) := by
  obtain ⟨w, hweak, henergyUpper, henergyTail⟩ :=
    exists_pwaffine_weak_recovery_with_limsup hr hΩ hQfinite
      hcoer hformula u hu hEnergyFinite
  let error : ℕ → ℝ≥0∞ := fun n => volume Ω * ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have herror : Tendsto error atTop (𝓝 0) := by
    have hδ : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [error] using ENNReal.Tendsto.const_mul (a := volume Ω) (b := 0) hδ
      (Or.inr hΩ.2.1.measure_lt_top.ne)
  have hupper : Tendsto (fun n => energy (QW W) u + error n) atTop
      (𝓝 (energy (QW W) u)) := by
    simpa using (tendsto_const_nhds.add herror)
  have hpoint (n : ℕ) : energy W (w n) ≤ energy (QW W) u + error n := by
    simpa [error] using henergyUpper n
  have hlow : energy (QW W) u ≤ liminf (fun n => energy W (w n)) atTop := by
    rw [liminf_eq_iSup_iInf_of_nat]
    apply le_iSup_of_le 0
    apply le_iInf
    intro n
    apply le_iInf
    intro _
    exact henergyTail.1 n
  have hlimsup : limsup (fun n => energy W (w n)) atTop ≤ energy (QW W) u :=
    (limsup_le_limsup (Filter.Eventually.of_forall hpoint)).trans hupper.limsup_eq.le
  have hIL : liminf (fun n => energy W (w n)) atTop ≤
      limsup (fun n => energy W (w n)) atTop := Filter.liminf_le_limsup
  have hliminf : liminf (fun n => energy W (w n)) atTop = energy (QW W) u :=
    le_antisymm (hIL.trans hlimsup) hlow
  have hlimsupEq : limsup (fun n => energy W (w n)) atTop = energy (QW W) u :=
    le_antisymm hlimsup (hlow.trans hIL)
  exact ⟨w, hweak, tendsto_of_liminf_eq_limsup hliminf hlimsupEq, henergyTail.2⟩

/-- The finiteness side condition in the piecewise-affine recovery theorem follows from the
upper `p`-growth bound: a Sobolev gradient has finite `p`-moment, hence so does `W(∇u)`, and
`QW ≤ W` transfers that finiteness to the relaxed integrand. -/
theorem energy_ne_top_of_growth
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 0 < r) (hΩb : Bornology.IsBounded Ω) (hGrowth : HasGrowth r W)
    (u : W1p N m (ENNReal.ofReal r) Ω) : energy W u ≠ ⊤ := by
  obtain ⟨c, hc, hbound⟩ := hGrowth
  let μ : Measure (Sp N) := volume.restrict Ω
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hpTop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let frob : Sp N → ℝ := fun x => matrixFrobeniusNorm (u.grad x)
  have hfrobNonneg (x : Sp N) : 0 ≤ frob x := by
    simp only [frob]
    unfold matrixFrobeniusNorm
    positivity
  have hFrobBound (A : Mat m N) :
      matrixFrobeniusNorm A ≤ Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ := by
    rw [Homogenization.matrixFrobeniusNorm_eq_sqrt_sum]
    let e := Homogenization.matCoordEquiv m N
    have hcoord (ij : Fin m × Fin N) : |e A ij| ≤ ‖A‖ := by
      calc
        |e A ij| = ‖e A ij‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖WithLp.toLp ∞ (e A)‖ := by
          simpa using (PiLp.norm_apply_le (WithLp.toLp ∞ (e A)) ij)
        _ = ‖e A‖ := PiLp.norm_toLp _
        _ ≤ ‖A‖ := Homogenization.matCoordEquiv_norm_le A
    have hsum : ∑ ij, (e A ij) ^ 2 ≤ ∑ ij, ‖A‖ ^ 2 :=
      Finset.sum_le_sum fun ij _ => by
        have habs := hcoord ij
        have hs := (sq_le_sq₀ (abs_nonneg (e A ij)) (norm_nonneg A)).2 habs
        simpa only [sq_abs] using hs
    have hsum' : ∑ ij : Fin m × Fin N, ‖A‖ ^ 2 =
        (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2 := by simp
    have hsq : (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2 =
        (Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt]
      positivity
    calc
      √(∑ ij, (e A ij) ^ 2) ≤ √((Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2) :=
        Real.sqrt_le_sqrt (hsum.trans hsum'.le)
      _ = Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ := by
        rw [hsq]
        exact Real.sqrt_sq_eq_abs _ |>.trans
          (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hFrobMeas : AEStronglyMeasurable frob μ := by
    have hcont : Continuous (matrixFrobeniusNorm (m := m) (N := N)) := by
      unfold matrixFrobeniusNorm
      fun_prop
    exact hcont.comp_aestronglyMeasurable u.memLp_grad.1
  have hFrobMem : MemLp frob p μ := by
    apply (u.memLp_grad.norm).of_le_mul
      (c := Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ)) hFrobMeas
    filter_upwards [] with x
    simpa [frob, Real.norm_of_nonneg (hfrobNonneg x)] using hFrobBound (u.grad x)
  have hFrobPow : Integrable (fun x => frob x ^ r) μ := by
    have htmp := hFrobMem.integrable_norm_rpow hp0 hpTop
    have hpr : p.toReal = r := by
      dsimp [p]
      exact ENNReal.toReal_ofReal hr.le
    simpa only [Real.norm_of_nonneg (hfrobNonneg _), hpr] using htmp
  let growth : Sp N → ℝ := fun x => c * (1 + frob x ^ r)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hgrowthInt : Integrable growth μ := by
    have hconst : Integrable (fun _ : Sp N => c) μ := integrable_const c
    have hsum : Integrable (fun x : Sp N => c + c * frob x ^ r) μ :=
      hconst.add (hFrobPow.const_mul c)
    have heq : growth = fun x : Sp N => c + c * frob x ^ r := by
      funext x
      simp [growth]
      ring
    rw [heq]
    exact hsum
  unfold energy
  apply ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => hbound (u.grad x))
    hgrowthInt.lintegral_lt_top)

/-- The relaxed density has finite energy on every Sobolev target whenever the original density
has `p`-growth. This is the finiteness side condition needed by the affine recovery theorem, so
it does not need to be assumed separately. -/
theorem relaxed_energy_ne_top_of_growth
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 0 < r) (hΩb : Bornology.IsBounded Ω) (hGrowth : HasGrowth r W)
    (u : W1p N m (ENNReal.ofReal r) Ω) : energy (QW W) u ≠ ⊤ := by
  apply ne_top_of_le_ne_top
    (energy_ne_top_of_growth hr hΩb hGrowth u)
  unfold energy
  exact lintegral_mono fun x => QW_le_integrand W (u.grad x)

/-- A globally `C¹`, compactly supported target has affine-piece approximants on any bounded open
set, without a boundary condition or boundary regularity. Kuhn interpolation controls both values
and a.e. gradients uniformly; this is the interpolation step for the later Sobolev-density
argument. -/
theorem exists_affSet_approx_of_C1_compactSupport
    {r : ℝ} {Ω : Set (Sp N)} (hΩ : GoodDomain Ω) {f : Sp N → Tgt m}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : W1p N m (ENNReal.ofReal r) Ω,
      v ∈ AffSet (ENNReal.ofReal r) Ω ∧
      (∀ x, ‖v.toFun x - f x‖ ≤ ε) ∧
      ∀ᵐ x ∂(volume.restrict Ω), ‖v.grad x - fderiv ℝ f x‖ ≤ ε := by
  obtain ⟨h, hh, hvalue, hgrad⟩ :=
    Homogenization.exists_pwInterp_approx_of_contDiff hf hfs hε
  obtain ⟨Kf, hKf⟩ := hf.lipschitzWith_of_hasCompactSupport hfs one_ne_zero
  have hLip := Homogenization.lipschitzWith_pwInterp hKf hh
  let g : Sp N → Tgt m := Homogenization.pwInterp h f
  obtain ⟨v, hvfun, hvgrad⟩ := exists_w1p_of_lipschitz hLip hΩ.2.1
    hΩ.1.measurableSet (ENNReal.ofReal r)
  have hg : IsPWAffine Ω g := Homogenization.pwInterp_isPWAffine
    hΩ.1 hΩ.2.1 hKf hh
  have hPWA : IsPWAffine Ω v.toFun := by rw [hvfun]; exact hg
  have hgradEq : v.grad =ᵐ[volume.restrict Ω] fderiv ℝ v.toFun := by
    filter_upwards [] with x
    rw [hvgrad, hvfun]
  refine ⟨v, ⟨hPWA, hgradEq⟩, ?_, ?_⟩
  · simpa [g, hvfun] using hvalue
  · filter_upwards [ae_restrict_of_ae hgrad] with x hx
    rw [hvgrad]
    exact hx

/-- Sequential form of the compactly supported `C¹` approximation: the same finite-element
class approximates both values uniformly and gradients almost everywhere. This is useful for
passing energy estimates through the finite-element stage without a boundary regularity
assumption. -/
theorem exists_affSet_sequence_approx_of_C1_compactSupport
    {r : ℝ} {Ω : Set (Sp N)} (hΩ : GoodDomain Ω) {f : Sp N → Tgt m}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    ∃ v : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      (∀ n, v n ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      (∀ n x, ‖(v n).toFun x - f x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
        ‖(v n).grad x - fderiv ℝ f x‖ ≤ 1 / ((n : ℝ) + 1) := by
  classical
  have hstage : ∀ n : ℕ, ∃ v : W1p N m (ENNReal.ofReal r) Ω,
      v ∈ AffSet (ENNReal.ofReal r) Ω ∧
      (∀ x, ‖v.toFun x - f x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        ‖v.grad x - fderiv ℝ f x‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    apply exists_affSet_approx_of_C1_compactSupport hΩ hf hfs
    positivity
  choose v hv using hstage
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun n => (hv n).1
  · exact fun n => (hv n).2.1
  · exact fun n => (hv n).2.2

/-- The piecewise-affine sequence above converges strongly in both components of `W¹ᵖ` on the
bounded domain. The estimate is independent of any boundary regularity. -/
theorem exists_affSet_strong_sequence_approx_of_C1_compactSupport
    {r : ℝ} {Ω : Set (Sp N)} (hΩ : GoodDomain Ω) {f : Sp N → Tgt m}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    ∃ v : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      (∀ n, v n ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      Tendsto (fun n => eLpNorm ((v n).toFun - f) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((v n).grad - fderiv ℝ f) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨v, hv, hvalue, hgrad⟩ :=
    exists_affSet_sequence_approx_of_C1_compactSupport hΩ hf hfs
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hsmall : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v, hv, ?_, ?_⟩
  · exact tendsto_eLpNorm_zero_of_ae_bound (ENNReal.ofReal r)
      (fun n x => (v n).toFun x - f x) (fun n => 1 / ((n : ℝ) + 1)) hsmall
      (fun n => Filter.Eventually.of_forall (hvalue n))
  · exact tendsto_eLpNorm_zero_of_ae_bound (ENNReal.ofReal r)
      (fun n x => (v n).grad x - fderiv ℝ f x) (fun n => 1 / ((n : ℝ) + 1)) hsmall
      hgrad

theorem exists_pwaffine_weak_recovery_energy_tendsto_of_growth
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hWfinite : ∀ F, W F ≠ ⊤) (hGrowth : HasGrowth r W)
    (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W) (u : W1p N m (ENNReal.ofReal r) Ω)
    (hu : u ∈ AffSet (ENNReal.ofReal r) Ω) :
    ∃ w : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω w u ∧
      Tendsto (fun n => energy W (w n)) atTop (𝓝 (energy (QW W) u)) ∧
      (∀ n, w n ∈ AffSet (ENNReal.ofReal r) Ω) := by
  have hGrowth' := hGrowth
  have hQenergy := relaxed_energy_ne_top_of_growth (r := r) (Ω := Ω) (W := W)
    (by linarith : 0 < r) hΩ.2.1 hGrowth' u
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F
    exact ne_top_of_le_ne_top (hWfinite F) (QW_le_integrand W F)
  exact exists_pwaffine_weak_recovery_energy_tendsto hr hΩ hQfinite
    hcoer hformula u hu hQenergy

set_option maxHeartbeats 100000000 in
/-- A pointwise gradient identity gives the usual `Lᵖ` triangle bound for the derivative of a
gluing correction. Kept as a separate lemma to avoid unfolding the finite-dimensional product
norm while elaborating the full diagonal argument. -/
theorem eLpNorm_fderiv_gluing_le_of_grad_identity
    {r : ℝ} {Ω : Set (Sp N)}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (u z : W1p N m (ENNReal.ofReal r) Ω) (g : Sp N → Tgt m)
    (hgradEq : z.grad = u.grad + fderiv ℝ g) :
    eLpNorm (fderiv ℝ g) (ENNReal.ofReal r) (volume.restrict Ω) ≤
      eLpNorm z.grad (ENNReal.ofReal r) (volume.restrict Ω) +
        eLpNorm u.grad (ENNReal.ofReal r) (volume.restrict Ω) := by
  have heq : (fun x : Sp N => fderiv ℝ g x) = z.grad - u.grad := by
    funext x
    rw [hgradEq]
    simp
  calc
    eLpNorm (fderiv ℝ g) (ENNReal.ofReal r) (volume.restrict Ω) =
        eLpNorm (z.grad - u.grad) (ENNReal.ofReal r) (volume.restrict Ω) := by
      exact congrArg (fun f : Sp N → Mat m N =>
        eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω)) heq
    _ ≤ eLpNorm z.grad (ENNReal.ofReal r) (volume.restrict Ω) +
        eLpNorm u.grad (ENNReal.ofReal r) (volume.restrict Ω) :=
      eLpNorm_sub_le z.memLp_grad.1 u.memLp_grad.1 (Fact.out)

theorem weakLpTendsto_of_varying_small_function_gluing
    {r : ℝ} {Ω : Set (Sp N)} (hΩ : GoodDomain Ω)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u z : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (g : ℕ → Sp N → Tgt m) (b : ℕ → ℝ)
    (hfunEq : ∀ n, (z n).toFun = (u n).toFun + g n)
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n))
    (hgbound : ∀ n x, ‖g n x‖ ≤ b n)
    (hbT : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0)) :
    WeakLpTendsto (ENNReal.ofReal r) Ω (fun n => (z n).toFun) v.toFun := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hvalueMem (n : ℕ) : MemLp (g n) p μ := by
    obtain ⟨K, hK⟩ := hLip n
    apply MemLp.of_le_mul (c := b n) (memLp_const (1 : ℝ))
      hK.continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hgbound n x
  have hvalueSmall : WeakLpTendsto p Ω g 0 :=
    weakLpTendsto_zero_of_varyingLipschitz_vanishing_bound hΩ.2.1 hLip b hbT hgbound
  have hbaseFunMem (n : ℕ) : MemLp (fun x => (u n).toFun x - v.toFun x) p μ :=
    (u n).memLp.sub v.memLp
  have hbaseFunWeak : WeakLpTendsto p Ω
      (fun n x => (u n).toFun x - v.toFun x) 0 :=
    weakLpTendsto_zero_of_eLpNorm_zero hbaseFunMem hfun
  have hfunSumMem (n : ℕ) : MemLp
      (fun x => ((u n).toFun x - v.toFun x) + g n x) p μ :=
    (hbaseFunMem n).add (hvalueMem n)
  have hfunSumWeak := weakLpTendsto_add_of_zero hbaseFunMem hvalueMem
    hbaseFunWeak hvalueSmall
  have hfunWeak0 := weakLpTendsto_add_const_of_zero v.memLp hfunSumMem hfunSumWeak
  have heq : (fun n x => (z n).toFun x) =
      fun n x => v.toFun x + ((u n).toFun x - v.toFun x + g n x) := by
    funext n x
    have hcancel : v.toFun x + ((u n).toFun x - v.toFun x) = (u n).toFun x := by
      calc
        v.toFun x + ((u n).toFun x - v.toFun x) =
            ((u n).toFun x - v.toFun x) + v.toFun x := add_comm _ _
        _ = (u n).toFun x := sub_add_cancel _ _
    calc
      (z n).toFun x = (u n).toFun x + g n x := congrFun (hfunEq n) x
      _ = (v.toFun x + ((u n).toFun x - v.toFun x)) + g n x := by rw [hcancel]
      _ = v.toFun x + ((u n).toFun x - v.toFun x + g n x) := by rw [← add_assoc]
  rw [heq]
  exact hfunWeak0

set_option maxHeartbeats 10000000 in
theorem memLp_W1p_gradient_sub
    {r : ℝ} {Ω : Set (Sp N)}
    (u v : W1p N m (ENNReal.ofReal r) Ω) :
    MemLp (fun x => u.grad x - v.grad x) (ENNReal.ofReal r)
      (volume.restrict Ω) :=
  u.memLp_grad.sub v.memLp_grad

set_option maxHeartbeats 10000000 in
/-- Strong convergence of a difference plus weak convergence of the remaining difference imply
weak convergence of the full sequence. This linear lemma is stated for an arbitrary Banach-valued
field so that it avoids unfolding matrix-space norms at each application. -/
theorem weakLpTendsto_of_strong_sub_weak_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} {Ω : Set (Sp N)} {v : Sp N → E}
    (u z : ℕ → Sp N → E)
    (hvMem : MemLp v p (volume.restrict Ω))
    (huvMem : ∀ n, MemLp (fun x => u n x - v x) p (volume.restrict Ω))
    (hzuMem : ∀ n, MemLp (fun x => z n x - u n x) p (volume.restrict Ω))
    (hstrong : Tendsto (fun n => eLpNorm (fun x => u n x - v x)
      p (volume.restrict Ω)) atTop (𝓝 0))
    (hweak : WeakLpTendsto p Ω (fun n x => z n x - u n x) 0) :
    WeakLpTendsto p Ω z v := by
  have hstrongWeak : WeakLpTendsto p Ω (fun n x => u n x - v x) 0 := by
    intro q ℓ hconj hℓ
    letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
    simpa [WeakLpTendsto] using
      tendsto_integral_clm_apply_of_eLpNorm_zero huvMem hstrong hℓ
  have hsumMem (n : ℕ) : MemLp (fun x => (u n x - v x) + (z n x - u n x))
      p (volume.restrict Ω) := (huvMem n).add (hzuMem n)
  have hsumWeak := weakLpTendsto_add_of_zero huvMem hzuMem hstrongWeak hweak
  have hsumTarget : WeakLpTendsto p Ω (fun n x => v x +
      ((u n x - v x) + (z n x - u n x))) v :=
    weakLpTendsto_add_const_of_zero hvMem hsumMem hsumWeak
  have heq : z = fun n x => v x + ((u n x - v x) + (z n x - u n x)) := by
    funext n x
    abel
  rw [heq]
  exact hsumTarget

set_option maxHeartbeats 10000000 in
/-- Diagonal recovery from a strongly `W¹ᵖ`-approximating `AffSet` family. The finite-patch
competitors are chosen with vanishing amplitude along the varying targets; coercivity supplies
one uniform gradient bound, and integration by parts yields weak convergence of the oscillating
gradients. This isolates the remaining density input for `DacorognaWeakRecovery`. -/
theorem weakW1pTendsto_of_varying_small_gluing_corrections
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u z : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (g : ℕ → Sp N → Tgt m) (b : ℕ → ℝ)
    (hfunEq : ∀ n, (z n).toFun = (u n).toFun + g n)
    (hgradEq : ∀ n, (z n).grad = (u n).grad + fderiv ℝ (g n))
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n => eLpNorm ((u n).grad - v.grad)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n))
    (hzero : ∀ n x, x ∉ Ω → g n x = 0)
    (hb0 : ∀ n, 0 ≤ b n) (hgbound : ∀ n x, ‖g n x‖ ≤ b n)
    (hbT : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0))
    (hgradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ L)
    (hEnergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n, energy W (z n) ≤ B)
    (hcoer : IsCoercive r W) :
    WeakW1pTendsto (ENNReal.ofReal r) Ω z v := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by dsimp [p]; exact ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p := le_of_lt hp
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  have hfunWeak : WeakLpTendsto p Ω (fun n => (z n).toFun) v.toFun :=
    weakLpTendsto_of_varying_small_function_gluing hΩ u z g b hfunEq hfun
      hLip hgbound hbT
  have hdist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ a : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x a) atTop (𝓝 0) := by
    intro ψ hψ hψcs a
    exact tendsto_integral_smul_fderiv_of_glued_amplitude_varyingLipschitz
      hr.le hLip b hbT hgbound hψ hψcs a
  have hzeroGrad (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Ω → fderiv ℝ (g n) x = 0 := by
    obtain ⟨K, hK⟩ := hLip n
    exact ae_fderiv_eq_zero_of_lipschitz_zero_outside hΩ.1 hK (hzero n)
  have hdistMatrix : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
    intro Ψ hΨ hΨcs
    exact tendsto_integral_restricted_smooth_matrixField_of_varyingLipschitz_distributional_gradient
      hΩ.1 hLip hdist hzeroGrad Ψ hΨ hΨcs
  have ⟨B, hBtop, hB⟩ := hEnergyBound
  obtain ⟨Lz, hLztop, hLz⟩ :=
    coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
      (p := r) (Ω := Ω) (W := W) (u := z)
      (by linarith : 0 < r) hcoer hB hBtop
  have hderivMem (n : ℕ) : MemLp (fderiv ℝ (g n)) p (volume.restrict Ω) := by
    obtain ⟨K, hK⟩ := hLip n
    exact memLp_fderiv_of_lipschitz_bounded_domain hΩ.2.1 hK
  obtain ⟨Lu, hLutop, hLu⟩ := hgradBound
  have hderivBound' (n : ℕ) :
      eLpNorm (fderiv ℝ (g n)) p (volume.restrict Ω) ≤ Lz + Lu := by
    calc
      eLpNorm (fderiv ℝ (g n)) p (volume.restrict Ω) ≤
          eLpNorm (z n).grad p (volume.restrict Ω) +
            eLpNorm (u n).grad p (volume.restrict Ω) :=
        eLpNorm_fderiv_gluing_le_of_grad_identity (u n) (z n) (g n)
          (hgradEq n)
      _ ≤ Lz + Lu := add_le_add (hLz n) (hLu n)
  have hderivBoundTop : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (fderiv ℝ (g n)) p (volume.restrict Ω) ≤ L := by
    refine ⟨Lz + Lu, ENNReal.add_ne_top.mpr ⟨hLztop, hLutop⟩, ?_⟩
    intro n
    exact (hderivBound' n).trans le_rfl
  have hderivWeak : WeakLpTendsto p Ω (fun n x => fderiv ℝ (g n) x) 0 :=
    weakLpTendsto_of_distributional_tests_of_uniform_bound hΩ.1 hΩ.2.1 hp hpTop
      hderivMem (Classical.choose_spec hderivBoundTop).1
      (Classical.choose_spec hderivBoundTop).2 hdistMatrix
  have hgradDiffMem (n : ℕ) : MemLp
      (fun x => (z n).grad x - (u n).grad x) p (volume.restrict Ω) :=
    (z n).memLp_grad.sub (u n).memLp_grad
  have hgradDiffEq : (fun n x => (z n).grad x - (u n).grad x) =
      fun n x => fderiv ℝ (g n) x := by
    funext n x
    rw [hgradEq n]
    exact add_sub_cancel_left _ _
  have hgradDiffWeak : WeakLpTendsto p Ω
      (fun n x => (z n).grad x - (u n).grad x) 0 := by
    rw [hgradDiffEq]
    exact hderivWeak
  have hgradWeak : WeakLpTendsto p Ω (fun n => (z n).grad) v.grad :=
    weakLpTendsto_of_strong_sub_weak_difference
      (u := fun n x => (u n).grad x) (z := fun n x => (z n).grad x)
      (v := v.grad) v.memLp_grad (fun n => memLp_W1p_gradient_sub (u n) v)
      hgradDiffMem hgrad hgradDiffWeak
  exact ⟨hfunWeak, hgradWeak⟩

set_option maxHeartbeats 100000000 in
/-- A vanishing-amplitude gluing correction preserves an already weakly convergent target
sequence. This version is useful for the affine relaxation in the fundamental lemma: the target
sequence itself need not converge strongly. Coercivity and a uniform energy bound on the glued
competitors provide the uniform gradient bound needed to pass from distributional convergence
of the correction gradients to weak `Lᵖ` convergence. -/
theorem weakW1pTendsto_of_weak_targets_and_small_gluing_corrections
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u z : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (g : ℕ → Sp N → Tgt m) (b : ℕ → ℝ)
    (hTarget : WeakW1pTendsto (ENNReal.ofReal r) Ω u v)
    (hfunEq : ∀ n, (z n).toFun = (u n).toFun + g n)
    (hgradEq : ∀ n, (z n).grad = (u n).grad + fderiv ℝ (g n))
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n))
    (hzero : ∀ n x, x ∉ Ω → g n x = 0)
    (hb0 : ∀ n, 0 ≤ b n) (hgbound : ∀ n x, ‖g n x‖ ≤ b n)
    (hbT : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0))
    (hgradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ L)
    (hEnergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n, energy W (z n) ≤ B)
    (hcoer : IsCoercive r W) :
    WeakW1pTendsto (ENNReal.ofReal r) Ω z v := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by dsimp [p]; exact ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p := le_of_lt hp
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  obtain ⟨Lz, hLztop, hLz⟩ :=
    coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
      (p := r) (Ω := Ω) (W := W) (u := z) (lt_trans zero_lt_one hr)
      hcoer (Classical.choose_spec hEnergyBound).2 (Classical.choose_spec hEnergyBound).1
  have hfunMem (n : ℕ) : MemLp (g n) p (volume.restrict Ω) := by
    obtain ⟨K, hK⟩ := hLip n
    exact MemLp.of_le_mul (c := b n) (memLp_const (1 : ℝ))
      hK.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hgbound n x)
  have hfunZero : WeakLpTendsto p Ω g 0 :=
    weakLpTendsto_zero_of_varyingLipschitz_vanishing_bound hΩ.2.1 hLip b hbT hgbound
  have hfunWeak : WeakLpTendsto p Ω (fun n => (z n).toFun) v.toFun := by
    intro q ℓ hconj hℓ
    letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
    have hprod (f : Sp N → Tgt m) (hf : MemLp f p (volume.restrict Ω)) :
        Integrable (fun x => ℓ x (f x)) (volume.restrict Ω) := by
      have hmem : MemLp (fun x => ℓ x (f x)) 1 (volume.restrict Ω) := by
        refine MemLp.of_bilin (fun L : (Tgt m →L[ℝ] ℝ) => fun z : Tgt m => L z)
          1 hℓ hf
          ((ContinuousLinearMap.id ℝ (Tgt m →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
            hℓ.1 hf.1) ?_
        filter_upwards [] with x
        have hx := (ℓ x).le_opNorm (f x)
        rw [one_mul]
        exact_mod_cast hx
      exact memLp_one_iff_integrable.mp hmem
    have huInt (n : ℕ) := hprod (u n).toFun (u n).memLp
    have hgInt (n : ℕ) := hprod (g n) (hfunMem n)
    have hsumT := (hTarget.1 q ℓ hconj hℓ).add (hfunZero q ℓ hconj hℓ)
    have heq : (fun n => ∫ x in Ω, ℓ x ((z n).toFun x)) =
        fun n => (∫ x in Ω, ℓ x ((u n).toFun x)) +
          (∫ x in Ω, ℓ x (g n x)) := by
      funext n
      calc
        ∫ x in Ω, ℓ x ((z n).toFun x) =
            ∫ x in Ω, ℓ x (((u n).toFun + g n) x) :=
          congrArg (fun f => ∫ x in Ω, ℓ x (f x)) (hfunEq n)
        _ = _ := by
          simpa only [Pi.add_apply, map_add] using integral_add (huInt n) (hgInt n)
    rw [heq]
    simpa using hsumT
  have hdist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ a : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x a) atTop (𝓝 0) := by
    intro ψ hψ hψcs a
    exact tendsto_integral_smul_fderiv_of_glued_amplitude_varyingLipschitz
      hr.le hLip b hbT hgbound hψ hψcs a
  have hzeroGrad (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Ω → fderiv ℝ (g n) x = 0 := by
    obtain ⟨K, hK⟩ := hLip n
    exact ae_fderiv_eq_zero_of_lipschitz_zero_outside hΩ.1 hK (hzero n)
  have hdistMatrix : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
    intro Ψ hΨ hΨcs
    exact tendsto_integral_restricted_smooth_matrixField_of_varyingLipschitz_distributional_gradient
      hΩ.1 hLip hdist hzeroGrad Ψ hΨ hΨcs
  have hderivMem (n : ℕ) : MemLp (fderiv ℝ (g n)) p (volume.restrict Ω) := by
    obtain ⟨K, hK⟩ := hLip n
    exact memLp_fderiv_of_lipschitz_bounded_domain hΩ.2.1 hK
  obtain ⟨Lu, hLutop, hLu⟩ := hgradBound
  have hderivBound (n : ℕ) :
      eLpNorm (fderiv ℝ (g n)) p (volume.restrict Ω) ≤
        Lz + Lu := by
    calc
      eLpNorm (fderiv ℝ (g n)) p (volume.restrict Ω) ≤
          eLpNorm (z n).grad p (volume.restrict Ω) +
            eLpNorm (u n).grad p (volume.restrict Ω) :=
        eLpNorm_fderiv_gluing_le_of_grad_identity (u n) (z n) (g n) (hgradEq n)
      _ ≤ Lz + Lu := add_le_add (hLz n) (hLu n)
  have hderivBoundTop : Lz + Lu ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hLztop, hLutop⟩
  have hderivWeak : WeakLpTendsto p Ω (fun n x => fderiv ℝ (g n) x) 0 :=
    weakLpTendsto_of_distributional_tests_of_uniform_bound hΩ.1 hΩ.2.1 hp hpTop
      hderivMem hderivBoundTop hderivBound hdistMatrix
  have hgradDiffMem (n : ℕ) : MemLp
      (fun x => (z n).grad x - (u n).grad x) p (volume.restrict Ω) :=
    (z n).memLp_grad.sub (u n).memLp_grad
  have hgradDiffWeak : WeakLpTendsto p Ω
      (fun n x => (z n).grad x - (u n).grad x) 0 := by
    have heq : (fun n x => (z n).grad x - (u n).grad x) =
        fun n x => fderiv ℝ (g n) x := by
      funext n x
      rw [hgradEq n]
      exact add_sub_cancel_left _ _
    rw [heq]
    exact hderivWeak
  have hgradWeak : WeakLpTendsto p Ω (fun n => (z n).grad) v.grad := by
    intro q ℓ hconj hℓ
    letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
    have hprod (f : Sp N → Mat m N) (hf : MemLp f p (volume.restrict Ω)) :
        Integrable (fun x => ℓ x (f x)) (volume.restrict Ω) := by
      have hmem : MemLp (fun x => ℓ x (f x)) 1 (volume.restrict Ω) := by
        refine MemLp.of_bilin (fun L : (Mat m N →L[ℝ] ℝ) => fun z : Mat m N => L z)
          1 hℓ hf
          ((ContinuousLinearMap.id ℝ (Mat m N →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
            hℓ.1 hf.1) ?_
        filter_upwards [] with x
        have hx := (ℓ x).le_opNorm (f x)
        rw [one_mul]
        exact_mod_cast hx
      exact memLp_one_iff_integrable.mp hmem
    have huInt (n : ℕ) := hprod (u n).grad (u n).memLp_grad
    have hdInt (n : ℕ) := hprod (fun x => (z n).grad x - (u n).grad x)
      (hgradDiffMem n)
    have hsumT := (hTarget.2 q ℓ hconj hℓ).add (hgradDiffWeak q ℓ hconj hℓ)
    have heq : (fun n => ∫ x in Ω, ℓ x ((z n).grad x)) =
        fun n => (∫ x in Ω, ℓ x ((u n).grad x)) +
          (∫ x in Ω, ℓ x ((z n).grad x - (u n).grad x)) := by
      funext n
      calc
        ∫ x in Ω, ℓ x ((z n).grad x) =
            ∫ x in Ω, ℓ x ((u n).grad x +
              ((z n).grad x - (u n).grad x)) := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact congrArg (ℓ x) (by abel : (z n).grad x =
            (u n).grad x + ((z n).grad x - (u n).grad x))
        _ = _ := by
          simpa only [map_add] using integral_add (huInt n) (hdInt n)
    rw [heq]
    simpa using hsumT
  exact ⟨hfunWeak, hgradWeak⟩

set_option maxHeartbeats 10000000 in
/-- Quantitative diagonal principle for weak `W¹ᵖ` convergence on an arbitrary bounded open
set. Strong convergence of the function fields handles the zeroth order part. For the gradients,
uniform `Lᵖ` bounds and convergence against smooth compactly supported matrix tests suffice; the
proof does not use a boundary regularity or a global piecewise-affine density theorem. -/
theorem weakW1pTendsto_of_strong_function_and_distributional_gradient
    {r : ℝ} {Ω : Set (Sp N)} (hr : 1 < r) (hΩ : GoodDomain Ω)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hgradBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ B)
    (hDist : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x ((u n).grad x - v.grad x)) atTop (𝓝 0)) :
    WeakW1pTendsto (ENNReal.ofReal r) Ω u v := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by dsimp [p]; exact ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p := le_of_lt hp
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  have hfunMem (n : ℕ) : MemLp
      (fun x => (u n).toFun x - v.toFun x) p (volume.restrict Ω) :=
    (u n).memLp.sub v.memLp
  have hfunZero : WeakLpTendsto p Ω
      (fun n x => (u n).toFun x - v.toFun x) 0 :=
    weakLpTendsto_zero_of_eLpNorm_zero hfunMem hfun
  have hfunWeak : WeakLpTendsto p Ω (fun n => (u n).toFun) v.toFun := by
    have h := weakLpTendsto_add_const_of_zero v.memLp hfunMem hfunZero
    have heq : (fun n x => (u n).toFun x) =
        fun n x => v.toFun x + ((u n).toFun x - v.toFun x) := by
      funext n x
      abel
    simpa [p] using h
  obtain ⟨B, hBtop, hB⟩ := hgradBound
  have hgradDiffMem (n : ℕ) : MemLp
      (fun x => (u n).grad x - v.grad x) p (volume.restrict Ω) :=
    (u n).memLp_grad.sub v.memLp_grad
  have hgradDiffBound (n : ℕ) : eLpNorm
      (fun x => (u n).grad x - v.grad x) p (volume.restrict Ω) ≤
        B + eLpNorm v.grad p (volume.restrict Ω) := by
    calc
      eLpNorm (fun x => (u n).grad x - v.grad x) p (volume.restrict Ω) =
          eLpNorm ((u n).grad - v.grad) p (volume.restrict Ω) := rfl
      _ ≤ eLpNorm (u n).grad p (volume.restrict Ω) +
          eLpNorm v.grad p (volume.restrict Ω) :=
        eLpNorm_sub_le (u n).memLp_grad.1 v.memLp_grad.1 hp1
      _ ≤ B + eLpNorm v.grad p (volume.restrict Ω) := add_le_add (hB n) le_rfl
  have hdiffBoundTop : B + eLpNorm v.grad p (volume.restrict Ω) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hBtop, v.memLp_grad.eLpNorm_ne_top⟩
  have hgradDiffZero : WeakLpTendsto p Ω
      (fun n x => (u n).grad x - v.grad x) 0 :=
    weakLpTendsto_of_distributional_tests_of_uniform_bound hΩ.1 hΩ.2.1 hp hpTop
      hgradDiffMem hdiffBoundTop hgradDiffBound hDist
  have hgradWeak : WeakLpTendsto p Ω (fun n => (u n).grad) v.grad := by
    have h := weakLpTendsto_add_const_of_zero v.memLp_grad hgradDiffMem hgradDiffZero
    have heq : (fun n x => (u n).grad x) =
        fun n x => v.grad x + ((u n).grad x - v.grad x) := by
      funext n x
      abel
    simpa [p] using h
  exact ⟨hfunWeak, hgradWeak⟩

set_option maxHeartbeats 100000000 in
/-- Quantitative diagonal recovery: if target energies converge, the competitors have vanishing
`Lᵖ` error in their function fields, and their gradients satisfy the distributional tests with
one coercive bound, then they converge weakly in `W¹ᵖ` and attain the relaxed limsup. This is the
abstract diagonal step for the locally-smoothed targets on an arbitrary bounded open domain. -/
theorem diagonal_recovery_of_distributional_tests
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hgradBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ B)
    (hDist : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x ((u n).grad x - v.grad x)) atTop (𝓝 0))
    (hTargetEnergy : Tendsto (fun n => energy (QW W) (u n)) atTop
      (𝓝 (energy (QW W) v)))
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hRecovery : ∀ n, energy W (u n) ≤ energy (QW W) (u n) + δ n) :
    WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      limsup (fun n => energy W (u n)) atTop ≤ energy (QW W) v := by
  refine ⟨weakW1pTendsto_of_strong_function_and_distributional_gradient
    hr hΩ u hfun hgradBound hDist, ?_⟩
  have hupper : Tendsto (fun n => energy (QW W) (u n) + δ n) atTop
      (𝓝 (energy (QW W) v)) := by
    simpa using hTargetEnergy.add hδ
  exact (limsup_le_limsup (Filter.Eventually.of_forall hRecovery)).trans
    hupper.limsup_eq.le

set_option maxHeartbeats 100000000 in
/-- The same quantitative diagonal principle with its uniform gradient bound deduced directly
from coercivity and a uniform energy bound, as in the recovery construction. -/
theorem diagonal_recovery_of_distributional_tests_of_coercivity
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hcoer : IsCoercive r W)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hEnergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n, energy W (u n) ≤ B)
    (hDist : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x ((u n).grad x - v.grad x)) atTop (𝓝 0))
    (hTargetEnergy : Tendsto (fun n => energy (QW W) (u n)) atTop
      (𝓝 (energy (QW W) v)))
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hRecovery : ∀ n, energy W (u n) ≤ energy (QW W) (u n) + δ n) :
    WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      limsup (fun n => energy W (u n)) atTop ≤ energy (QW W) v := by
  obtain ⟨B, hBtop, hB⟩ := hEnergyBound
  have hgradBound := coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
    (lt_trans zero_lt_one hr) hcoer hB hBtop
  exact diagonal_recovery_of_distributional_tests hr hΩ u hfun hgradBound hDist
    hTargetEnergy δ hδ hRecovery

theorem exists_weak_recovery_competitor_of_strong_AffSet_approximation
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hQfinite : ∀ F, QW W F ≠ ⊤)
    (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (hu : ∀ n, u n ∈ AffSet (ENNReal.ofReal r) Ω)
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n => eLpNorm ((u n).grad - v.grad)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (henergy : Tendsto (fun n => energy (QW W) (u n)) atTop
      (𝓝 (energy (QW W) v)))
    (henergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, energy (QW W) (u n) ≤ B)
    (hgradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ L) :
    ∃ w : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω w v ∧
      (∀ n, energy W (w n) ≤ energy (QW W) (u n) +
        volume Ω * ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
      (∀ n, energy (QW W) (u n) ≤ energy W (w n)) ∧
      (∀ n, w n ∈ AffSet (ENNReal.ofReal r) Ω) := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by dsimp [p]; exact ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p := le_of_lt hp
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hcompetitor : ∀ n, ∃ z : W1p N m p Ω, ∃ g : Sp N → Tgt m,
      z.toFun = (u n).toFun + g ∧ z.grad = (u n).grad + fderiv ℝ g ∧
      (∃ K : ℝ≥0, LipschitzWith K g) ∧ (∀ x, x ∉ Ω → g x = 0) ∧
      (∃ b : ℝ, 0 ≤ b ∧ (∀ x, ‖g x‖ ≤ b) ∧ ENNReal.ofReal b ≤ ENNReal.ofReal (δ n)) ∧
      energy W z ≤ energy (QW W) (u n) + volume Ω * ENNReal.ofReal (δ n) ∧
      energy (QW W) (u n) ≤ energy W z ∧
      z ∈ AffSet p Ω := by
    intro n
    obtain ⟨zSeq, gSeq, hfunEq, hgradEq, hLip, _hLipUniform, hzero, ⟨bSeq, hbSeq, hbound⟩,
        hE, hELower, hAffine⟩ :=
      exists_pwaffine_energy_competitor hr hΩ hQfinite hformula
        (u n) (hu n) (hδpos n)
    have hsmall : ∀ᶠ k : ℕ in atTop,
        ENNReal.ofReal (bSeq k) < ENNReal.ofReal (δ n) := by
      have hmem : Set.Iio (ENNReal.ofReal (δ n)) ∈ 𝓝 (0 : ℝ≥0∞) :=
        isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hδpos n))
      filter_upwards [hbSeq.eventually hmem] with k hk
      exact hk
    obtain ⟨k, hk⟩ := hsmall.exists
    have hbnonneg : 0 ≤ bSeq k := le_trans (norm_nonneg (gSeq k 0)) (hbound k 0)
    exact ⟨zSeq k, gSeq k, hfunEq k, hgradEq k, hLip k, hzero k,
      ⟨bSeq k, hbnonneg, hbound k, hk.le⟩, hE k, hELower k, hAffine k⟩
  choose z hz using hcompetitor
  choose g hg using hz
  choose b hb using fun n => (hg n).2.2.2.2.1
  have hfunEq (n : ℕ) := (hg n).1
  have hgradEq (n : ℕ) := (hg n).2.1
  have hLip (n : ℕ) := (hg n).2.2.1
  have hzero (n : ℕ) := (hg n).2.2.2.1
  have hb0 (n : ℕ) := (hb n).1
  have hgbound (n : ℕ) := (hb n).2.1
  have hbsmall (n : ℕ) := (hb n).2.2
  have hE (n : ℕ) := (hg n).2.2.2.2.2.1
  have hELower (n : ℕ) := (hg n).2.2.2.2.2.2.1
  have hAffine (n : ℕ) : z n ∈ AffSet p Ω := by
    rcases hg n with ⟨_, _, _, _, _, _, _, hAff⟩
    exact hAff
  have hbT : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (0 : ℝ≥0∞)) (h := fun n => ENNReal.ofReal (δ n))
    · exact tendsto_const_nhds
    · rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards [] with n
      exact bot_le
    · exact Filter.Eventually.of_forall hbsmall
  obtain ⟨B₀, hB₀top, hB₀⟩ := henergyBound
  have hBtotal : B₀ + volume Ω * 1 ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨hB₀top, ENNReal.mul_ne_top hΩ.2.1.measure_lt_top.ne ENNReal.one_ne_top⟩
  have henergyUniform : ∀ n, energy W (z n) ≤ B₀ + volume Ω * 1 := by
    intro n
    calc
      energy W (z n) ≤ energy (QW W) (u n) + volume Ω * ENNReal.ofReal (δ n) := hE n
      _ ≤ B₀ + volume Ω * 1 := by
        gcongr
        · exact hB₀ n
        · have hδle : δ n ≤ 1 := by
            dsimp [δ]
            apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
            have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hδle
  have hweak : WeakW1pTendsto p Ω z v :=
    weakW1pTendsto_of_varying_small_gluing_corrections hr hΩ u z g b
      hfunEq hgradEq hfun hgrad hLip hzero hb0 hgbound hbT hgradBound
      ⟨B₀ + volume Ω * 1, hBtotal, henergyUniform⟩ hcoer
  exact ⟨z, hweak, hE, hELower, hAffine⟩

set_option maxHeartbeats 10000000 in
theorem exists_weak_recovery_of_strong_AffSet_approximation
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hQfinite : ∀ F, QW W F ≠ ⊤)
    (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W)
    {v : W1p N m (ENNReal.ofReal r) Ω}
    (u : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (hu : ∀ n, u n ∈ AffSet (ENNReal.ofReal r) Ω)
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n => eLpNorm ((u n).grad - v.grad)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0))
    (henergy : Tendsto (fun n => energy (QW W) (u n)) atTop
      (𝓝 (energy (QW W) v)))
    (henergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, energy (QW W) (u n) ≤ B)
    (hgradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ L) :
    ∃ w : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω w v ∧
      Tendsto (fun n => energy W (w n)) atTop (𝓝 (energy (QW W) v)) ∧
      (∀ n, w n ∈ AffSet (ENNReal.ofReal r) Ω) := by
  obtain ⟨w, hwWeak, hwUpper, hwTail⟩ :=
    exists_weak_recovery_competitor_of_strong_AffSet_approximation
      hr hΩ hQfinite hcoer hformula u hu hfun hgrad henergy
      henergyBound hgradBound
  have hmono : liminf (fun n => energy (QW W) (u n)) atTop ≤
      liminf (fun n => energy W (w n)) atTop := by
    rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
    apply iSup_le
    intro k
    apply le_iSup_of_le k
    apply le_iInf
    intro n
    apply le_iInf
    intro hkn
    exact iInf_le_of_le n (iInf_le_of_le hkn (hwTail.1 n))
  have hlow : energy (QW W) v ≤ liminf (fun n => energy W (w n)) atTop := by
    rw [← henergy.liminf_eq]
    exact hmono
  have hδT : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have herrT : Tendsto (fun n : ℕ => volume Ω * ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := volume Ω) (b := 0) hδT
      (Or.inr hΩ.2.1.measure_lt_top.ne)
  have hupperT : Tendsto (fun n : ℕ => energy (QW W) (u n) +
      volume Ω * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (energy (QW W) v)) := by
    simpa [energy] using henergy.add herrT
  have hlimsup : limsup (fun n => energy W (w n)) atTop ≤ energy (QW W) v :=
    (limsup_le_limsup (Filter.Eventually.of_forall hwUpper)).trans hupperT.limsup_eq.le
  have hIL : liminf (fun n => energy W (w n)) atTop ≤
      limsup (fun n => energy W (w n)) atTop := Filter.liminf_le_limsup
  have hliminf : liminf (fun n => energy W (w n)) atTop = energy (QW W) v :=
    le_antisymm (hIL.trans hlimsup) hlow
  have hlimsupEq : limsup (fun n => energy W (w n)) atTop = energy (QW W) v :=
    le_antisymm hlimsup (hlow.trans hIL)
  exact ⟨w, hwWeak, tendsto_of_liminf_eq_limsup hliminf hlimsupEq, hwTail.2⟩

/-- Continuity of the integral energy under almost-everywhere convergence of gradients,
provided the nonnegative integrands have a common finite bound. This is the dominated-convergence
step needed after approximating a smooth target by piecewise-affine maps. -/
theorem energy_tendsto_of_ae_grad_tendsto_of_uniform_bound
    {p : ℝ≥0∞} {Ω : Set (Sp N)} {V : Mat m N → ℝ≥0∞}
    {u : ℕ → W1p N m p Ω} {g : Sp N → Mat m N}
    (hΩ : GoodDomain Ω) (hV : Continuous V)
    (hbounded : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, (fun x => V ((u n).grad x)) ≤ᵐ[volume.restrict Ω] fun _ => B)
    (hgrad : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n => (u n).grad x) atTop (𝓝 (g x))) :
    Tendsto (fun n => energy V (u n)) atTop (𝓝 (∫⁻ x in Ω, V (g x))) := by
  obtain ⟨B, hBtop, hB⟩ := hbounded
  let μ : Measure (Sp N) := volume.restrict Ω
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hFmeas (n : ℕ) : AEMeasurable (fun x => V ((u n).grad x)) μ := by
    exact hV.measurable.comp_aemeasurable (u n).memLp_grad.1.aemeasurable
  have hFbound (n : ℕ) : (fun x => V ((u n).grad x)) ≤ᵐ[μ] fun _ => B := by
    simpa [μ] using hB n
  have hBint : (∫⁻ x, B ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hBtop (measure_lt_top _ _).ne
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun n => V ((u n).grad x)) atTop (𝓝 (V (g x))) := by
    filter_upwards [hgrad] with x hx
    exact hV.continuousAt.tendsto.comp hx
  have hDCT := tendsto_lintegral_of_dominated_convergence'
    (fun _ : Sp N => B) hFmeas hFbound hBint hlim
  change Tendsto (fun n => ∫⁻ x, V ((u n).grad x) ∂μ) atTop
    (𝓝 (∫⁻ x, V (g x) ∂μ)) at ⊢
  simpa [μ, energy] using hDCT

/-- Dominated convergence for the Sobolev energy with a variable integrable majorant. This is the
form needed after extracting a summably close subsequence from a strong `Lᵖ` approximation: unlike
the compactly supported `C¹` case, the gradients need not have a common pointwise constant bound. -/
theorem energy_tendsto_of_ae_grad_tendsto_of_integrable_majorant
    {p : ℝ≥0∞} {Ω : Set (Sp N)} {V : Mat m N → ℝ≥0∞}
    {u : ℕ → W1p N m p Ω} {g : Sp N → Mat m N} {B : Sp N → ℝ≥0∞}
    (hΩ : GoodDomain Ω) (hV : Continuous V)
    (hbound : ∀ n, (fun x => V ((u n).grad x)) ≤ᵐ[volume.restrict Ω] B)
    (hBint : (∫⁻ x in Ω, B x) ≠ ⊤)
    (hgrad : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n => (u n).grad x) atTop (𝓝 (g x))) :
    Tendsto (fun n => energy V (u n)) atTop (𝓝 (∫⁻ x in Ω, V (g x))) := by
  let μ : Measure (Sp N) := volume.restrict Ω
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hFmeas (n : ℕ) : AEMeasurable (fun x => V ((u n).grad x)) μ := by
    exact hV.measurable.comp_aemeasurable (u n).memLp_grad.1.aemeasurable
  have hFbound (n : ℕ) : (fun x => V ((u n).grad x)) ≤ᵐ[μ] B := by
    simpa [μ] using hbound n
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun n => V ((u n).grad x)) atTop (𝓝 (V (g x))) := by
    filter_upwards [hgrad] with x hx
    exact hV.continuousAt.tendsto.comp hx
  have hDCT := tendsto_lintegral_of_dominated_convergence'
    B hFmeas hFbound hBint hlim
  change Tendsto (fun n => ∫⁻ x, V ((u n).grad x) ∂μ) atTop
    (𝓝 (∫⁻ x, V (g x) ∂μ)) at ⊢
  simpa [μ, energy] using hDCT

/-- A null sequence in `ℝ≥0∞` admits a reindexing tending to infinity on which the errors
are bounded by a summable geometric sequence. This is the quantitative diagonal used to turn
strong Sobolev approximation into almost-everywhere control of a subsequence. -/
theorem exists_subsequence_with_geometric_error {a : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      ∀ k, a (s k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  have hsmall : ∀ k, ∀ᶠ n : ℕ in atTop,
      a n ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    apply (ENNReal.tendsto_nhds_zero.mp ha)
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hlarge : ∀ k, ∃ b : ℕ, ∀ n, b ≤ n →
      a n ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    exact Filter.eventually_atTop.mp (hsmall k)
  choose b hb using hlarge
  let s : ℕ → ℕ := fun k => max k (b k)
  refine ⟨s, ?_, ?_⟩
  · apply Filter.tendsto_atTop_mono (f := id) (g := s)
    · intro k
      exact Nat.le_max_left k (b k)
    · exact tendsto_id
  · intro k
    exact hb k (s k) (Nat.le_max_right k (b k))

/-- Summable `Lᵖ` errors admit one `Lᵖ` pointwise majorant. The proof forms the series of the
scalar norms in `Lp ℝ p μ`; its `Lp` sum represents the pointwise sum almost everywhere. -/
theorem exists_memLp_majorant_of_summable_eLpNorm
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → E}
    (hf : ∀ n, MemLp (f n) p μ)
    (hs : ∑' n, eLpNorm (f n) p μ ≠ ∞) :
    ∃ H : α → ℝ, MemLp H p μ ∧ ∀ᵐ x ∂μ, ∀ n, ‖f n x‖ ≤ H x := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let F : ℕ → Lp ℝ p μ := fun n =>
    MemLp.toLp (fun x => ‖f n x‖) (hf n).norm
  have hFnorm (n : ℕ) : ‖F n‖ₑ = eLpNorm (f n) p μ := by
    dsimp [F]
    rw [Lp.enorm_toLp, eLpNorm_norm]
  have hsum : ∑' n, ‖F n‖ₑ ≠ ∞ := by
    have heq : (∑' n, ‖F n‖ₑ) = ∑' n, eLpNorm (f n) p μ :=
      tsum_congr fun n => hFnorm n
    rw [heq]
    exact hs
  let S : Lp ℝ p μ := ∑' n, F n
  have hpoint := summable_norm_of_tsum_eLpNorm_ne_top hp
    (fun n => (hf n).aestronglyMeasurable) hs
  have hcoeff := Lp.coeFn_tsum hsum
  have hFcoeff : ∀ᵐ x ∂μ, ∀ n, F n x = ‖f n x‖ := by
    rw [ae_all_iff]
    exact fun n => (hf n).norm.coeFn_toLp
  refine ⟨S, Lp.memLp S, ?_⟩
  filter_upwards [hpoint, hcoeff, hFcoeff] with x hx hsx hfx
  intro n
  have hle : ‖f n x‖ ≤ ∑' i, ‖f i x‖ :=
    hx.le_tsum n (fun i hi => norm_nonneg _)
  change ‖f n x‖ ≤ ((S : Lp ℝ p μ) : α → ℝ) x
  calc
    ‖f n x‖ ≤ ∑' i, ‖f i x‖ := hle
    _ = ∑' i, ((F i : Lp ℝ p μ) : α → ℝ) x :=
      tsum_congr fun i => (hfx i).symm
    _ = ((S : Lp ℝ p μ) : α → ℝ) x := hsx.symm

/-- In the fixed finite-dimensional matrix space, the Frobenius norm is bounded by the operator
norm times the square root of the number of coordinates. -/
theorem matrixFrobeniusNorm_le_sqrt_card_mul_norm (m N : ℕ) (A : Mat m N) :
    matrixFrobeniusNorm A ≤ Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ := by
  rw [Homogenization.matrixFrobeniusNorm_eq_sqrt_sum]
  let e := Homogenization.matCoordEquiv m N
  have hcoord (ij : Fin m × Fin N) : |e A ij| ≤ ‖A‖ := by
    calc
      |e A ij| = ‖e A ij‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp ∞ (e A)‖ := by
        simpa using (PiLp.norm_apply_le (WithLp.toLp ∞ (e A)) ij)
      _ = ‖e A‖ := PiLp.norm_toLp _
      _ ≤ ‖A‖ := Homogenization.matCoordEquiv_norm_le A
  have hsum : ∑ ij, (e A ij) ^ 2 ≤ ∑ ij, ‖A‖ ^ 2 :=
    Finset.sum_le_sum fun ij _ => by
      have habs := hcoord ij
      have hs := (sq_le_sq₀ (abs_nonneg (e A ij)) (norm_nonneg A)).2 habs
      simpa only [sq_abs] using hs
  have hsum' : ∑ ij : Fin m × Fin N, ‖A‖ ^ 2 =
      (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2 := by simp
  have hsq : (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2 =
      (Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt]
    positivity
  calc
    √(∑ ij, (e A ij) ^ 2) ≤
        √((Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2) := Real.sqrt_le_sqrt (hsum.trans hsum'.le)
    _ = Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ := by
      rw [hsq]
      exact Real.sqrt_sq_eq_abs _ |>.trans
        (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- Summably small `Lᵖ` gradient errors give an integrable majorant for any energy with `p`
growth. This is the coercive-diagonal ingredient needed to apply dominated convergence to
general strong Sobolev approximations. -/
theorem exists_growth_majorant_of_summable_gradient_errors
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    {u : ℕ → W1p N m (ENNReal.ofReal r) Ω} {g : Sp N → Mat m N}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hGrowth : HasGrowth r W)
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict Ω))
    (hs : ∑' n, eLpNorm ((u n).grad - g) (ENNReal.ofReal r)
      (volume.restrict Ω) ≠ ∞) :
    ∃ B : Sp N → ℝ≥0∞, (∫⁻ x in Ω, B x) ≠ ∞ ∧
      ∀ n, (fun x => W ((u n).grad x)) ≤ᵐ[volume.restrict Ω] B := by
  let μ : Measure (Sp N) := volume.restrict Ω
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 ≤ p := by
    dsimp [p]
    simpa using (ENNReal.ofReal_le_ofReal hr.le)
  letI : Fact (1 ≤ p) := ⟨hp⟩
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hdiff (n : ℕ) : MemLp (fun x => (u n).grad x - g x) p μ :=
    (u n).memLp_grad.sub hg
  have hsum : ∑' n, eLpNorm (fun x => (u n).grad x - g x) p μ ≠ ∞ := by
    have heq n : eLpNorm (fun x => (u n).grad x - g x) p μ =
        eLpNorm ((u n).grad - g) p μ :=
      eLpNorm_congr_ae (Filter.Eventually.of_forall fun _ => rfl)
    have htsum : (∑' n, eLpNorm (fun x => (u n).grad x - g x) p μ) =
        ∑' n, eLpNorm ((u n).grad - g) p μ := tsum_congr heq
    rw [htsum]
    simpa [p, μ] using hs
  obtain ⟨H, hH, hHbound⟩ :=
    exists_memLp_majorant_of_summable_eLpNorm hp hdiff hsum
  let A : Sp N → ℝ := fun x => ‖g x‖ + ‖H x‖
  have hA : MemLp A p μ := hg.norm.add hH.norm
  have hpzero : p ≠ 0 := by
    dsimp [p]
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < r)).ne'
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hApow : Integrable (fun x => A x ^ r) μ := by
    have h := hA.integrable_norm_rpow hpzero hptop
    convert h using 1
    ext x
    have hA0 : 0 ≤ A x := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hA0]
    dsimp [p]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ r)]
  obtain ⟨c, hc, hbound⟩ := hGrowth
  let D : ℝ := Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hscaled : Integrable (fun x => (D * A x) ^ r) μ := by
    have heq : (fun x => (D * A x) ^ r) = fun x => D ^ r * A x ^ r := by
      funext x
      rw [Real.mul_rpow hD (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [heq]
    exact hApow.const_mul (D ^ r)
  have hconst : Integrable (fun _ : Sp N => (1 : ℝ)) μ := integrable_const 1
  have hBreal : Integrable (fun x => c * (1 + (D * A x) ^ r)) μ := by
    have hsum' : Integrable (fun x => 1 + (D * A x) ^ r) μ := hconst.add hscaled
    exact hsum'.const_mul c
  let B : Sp N → ℝ≥0∞ := fun x => ENNReal.ofReal (c * (1 + (D * A x) ^ r))
  have hBint : (∫⁻ x in Ω, B x) ≠ ∞ := by
    have hlt := hBreal.lintegral_lt_top
    simpa [B, μ] using hlt.ne
  refine ⟨B, hBint, ?_⟩
  intro n
  filter_upwards [hHbound] with x hx
  have hHnonneg : 0 ≤ H x :=
    le_trans (norm_nonneg ((u 0).grad x - g x)) (hx 0)
  have hgrad : ‖(u n).grad x‖ ≤ A x := by
    calc
      ‖(u n).grad x‖ = ‖((u n).grad x - g x) + g x‖ := by congr 1; abel
      _ ≤ ‖(u n).grad x - g x‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ H x + ‖g x‖ := add_le_add (hx n) (le_rfl)
      _ = A x := by simp [A, abs_of_nonneg hHnonneg, add_comm]
  have hFrob : matrixFrobeniusNorm ((u n).grad x) ≤ D * A x := by
    calc
      matrixFrobeniusNorm ((u n).grad x) ≤ D * ‖(u n).grad x‖ :=
        matrixFrobeniusNorm_le_sqrt_card_mul_norm m N _
      _ ≤ D * A x := mul_le_mul_of_nonneg_left hgrad hD
  have hFrobNonneg : 0 ≤ matrixFrobeniusNorm ((u n).grad x) := by
    unfold matrixFrobeniusNorm
    positivity
  have hpow : matrixFrobeniusNorm ((u n).grad x) ^ r ≤ (D * A x) ^ r := by
    apply Real.rpow_le_rpow hFrobNonneg hFrob
    linarith
  calc
    W ((u n).grad x) ≤ ENNReal.ofReal
        (c * (1 + matrixFrobeniusNorm ((u n).grad x) ^ r)) := hbound _
    _ ≤ ENNReal.ofReal (c * (1 + (D * A x) ^ r)) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr

/-- Summable `Lᵖ` errors also converge pointwise almost everywhere along the chosen sequence. -/
theorem ae_tendsto_zero_of_summable_eLpNorm
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hs : ∑' n, eLpNorm (f n) p μ ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hpoint := summable_norm_of_tsum_eLpNorm_ne_top hp hf hs
  filter_upwards [hpoint] with x hx
  have hnorm : Tendsto (fun n => ‖f n x‖) atTop (𝓝 0) := hx.tendsto_atTop_zero
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- A norm error on the gradients that vanishes uniformly almost everywhere implies convergence
of the energies whenever the integrands stay under one finite constant. This form is designed for
the Kuhn approximants of a compactly supported `C¹` target. -/
theorem energy_tendsto_of_vanishing_ae_gradient_error
    {p : ℝ≥0∞} {Ω : Set (Sp N)} {V : Mat m N → ℝ≥0∞}
    {u : ℕ → W1p N m p Ω} {g : Sp N → Mat m N} {ε : ℕ → ℝ}
    (hΩ : GoodDomain Ω) (hV : Continuous V)
    (hbounded : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, (fun x => V ((u n).grad x)) ≤ᵐ[volume.restrict Ω] fun _ => B)
    (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
      ‖(u n).grad x - g x‖ ≤ ε n) :
    Tendsto (fun n => energy V (u n)) atTop (𝓝 (∫⁻ x in Ω, V (g x))) := by
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ n,
      ‖(u n).grad x - g x‖ ≤ ε n := MeasureTheory.ae_all_iff.mpr herr
  have hgrad : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n => (u n).grad x) atTop (𝓝 (g x)) := by
    filter_upwards [hall] with x hx
    have hn : Tendsto (fun n => ‖(u n).grad x - g x‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hε
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (Filter.Eventually.of_forall hx)
    have hdiff : Tendsto (fun n => (u n).grad x - g x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hn
    have hadd := hdiff.add_const (g x)
    simpa using hadd
  exact energy_tendsto_of_ae_grad_tendsto_of_uniform_bound hΩ hV hbounded hgrad

/-- The envelope energy is continuous along the Kuhn approximations of a compactly supported
`C¹` map. The gradient errors are uniformly small almost everywhere, so the growth bound gives a
single finite majorant and the preceding dominated-convergence lemma applies. -/
theorem energy_tendsto_of_compact_C1_affSet_approx
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hWfinite : ∀ F, W F ≠ ⊤) (hGrowth : HasGrowth r W)
    (hformula : QW W = ZW W) {f : Sp N → Tgt m}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (u : ℕ → W1p N m (ENNReal.ofReal r) Ω)
    (herr : ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
      ‖(u n).grad x - fderiv ℝ f x‖ ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => energy (QW W) (u n)) atTop
      (𝓝 (∫⁻ x in Ω, QW W (fderiv ℝ f x))) := by
  have hV : Continuous (QW W) := by
    rw [hformula]
    exact continuous_ZW_of_finite hWfinite
  obtain ⟨c, hc, hgrowth⟩ := hGrowth
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hfs one_ne_zero
  let M : ℝ := Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ((K : ℝ) + 1)
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hgradBound (n : ℕ) : ∀ᵐ x ∂(volume.restrict Ω),
      matrixFrobeniusNorm ((u n).grad x) ≤ M := by
    filter_upwards [herr n] with x hx
    have hfd : ‖fderiv ℝ f x‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ hK
    have hdiff : ‖(u n).grad x - fderiv ℝ f x‖ ≤ 1 / ((n : ℝ) + 1) := hx
    have hdiff1 : ‖(u n).grad x - fderiv ℝ f x‖ ≤ 1 := by
      calc
        _ ≤ 1 / ((n : ℝ) + 1) := hdiff
        _ ≤ 1 := by
          apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
    have hnorm : ‖(u n).grad x‖ ≤ (K : ℝ) + 1 := by
      calc
        ‖(u n).grad x‖ ≤ ‖(u n).grad x - fderiv ℝ f x‖ + ‖fderiv ℝ f x‖ := by
          calc
            _ = ‖((u n).grad x - fderiv ℝ f x) + fderiv ℝ f x‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        _ ≤ 1 + (K : ℝ) := add_le_add hdiff1 hfd
        _ = (K : ℝ) + 1 := by ring
    have hfrobBound (A : Mat m N) :
        matrixFrobeniusNorm A ≤
          Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ := by
      rw [Homogenization.matrixFrobeniusNorm_eq_sqrt_sum]
      let e := Homogenization.matCoordEquiv m N
      have hcoord (ij : Fin m × Fin N) : |e A ij| ≤ ‖A‖ := by
        calc
          |e A ij| = ‖e A ij‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖WithLp.toLp ∞ (e A)‖ := by
            simpa using (PiLp.norm_apply_le (WithLp.toLp ∞ (e A)) ij)
          _ = ‖e A‖ := PiLp.norm_toLp _
          _ ≤ ‖A‖ := Homogenization.matCoordEquiv_norm_le A
      have hsum : ∑ ij, (e A ij) ^ 2 ≤ ∑ ij, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun ij _ => by
          have habs := hcoord ij
          have hs := (sq_le_sq₀ (abs_nonneg (e A ij)) (norm_nonneg A)).2 habs
          simpa only [sq_abs] using hs
      have hsum' : ∑ ij : Fin m × Fin N, ‖A‖ ^ 2 =
          (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2 := by simp
      have hsq : (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2 =
          (Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt]
        positivity
      calc
        √(∑ ij, (e A ij) ^ 2) ≤
            √((Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ ^ 2) :=
          Real.sqrt_le_sqrt (hsum.trans hsum'.le)
        _ = Real.sqrt (Fintype.card (Fin m × Fin N) : ℝ) * ‖A‖ := by
          rw [hsq]
          exact Real.sqrt_sq_eq_abs _ |>.trans
            (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    have hfrob := hfrobBound ((u n).grad x)
    dsimp [M]
    exact hfrob.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
  have hBbound (n : ℕ) :
      (fun x => QW W ((u n).grad x)) ≤ᵐ[volume.restrict Ω] fun _ =>
        ENNReal.ofReal (c * (1 + M ^ r)) := by
    filter_upwards [hgradBound n] with x hx
    calc
      QW W ((u n).grad x) ≤ W ((u n).grad x) := QW_le_integrand W _
      _ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm ((u n).grad x) ^ r)) :=
        hgrowth ((u n).grad x)
      _ ≤ ENNReal.ofReal (c * (1 + M ^ r)) := by
        apply ENNReal.ofReal_le_ofReal
        have hpow : matrixFrobeniusNorm ((u n).grad x) ^ r ≤ M ^ r := by
          apply Real.rpow_le_rpow
          · unfold matrixFrobeniusNorm
            positivity
          · exact hx
          · linarith
        gcongr
  have hmajorant : ENNReal.ofReal (c * (1 + M ^ r)) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact energy_tendsto_of_vanishing_ae_gradient_error hΩ hV
    ⟨ENNReal.ofReal (c * (1 + M ^ r)), hmajorant, hBbound⟩
    (by
      exact tendsto_one_div_add_atTop_nhds_zero_nat)
    herr

/-- A compactly supported `C¹` target has `AffSet` approximants that converge strongly in both
Sobolev components and have convergent relaxed-envelope energies. This packages the interpolation
and dominated-convergence steps for later diagonal recovery arguments. -/
theorem exists_affSet_strong_energy_approx_C1_compactSupport
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hWfinite : ∀ F, W F ≠ ⊤)
    (hGrowth : HasGrowth r W) (hformula : QW W = ZW W)
    {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      (∀ n, u n ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      Tendsto (fun n => eLpNorm ((u n).toFun - f) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((u n).grad - fderiv ℝ f) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => energy (QW W) (u n)) atTop
        (𝓝 (∫⁻ x in Ω, QW W (fderiv ℝ f x))) := by
  obtain ⟨u, huAff, hvalue, hgradAE⟩ :=
    exists_affSet_sequence_approx_of_C1_compactSupport hΩ hf hfs
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.2.1.measure_lt_top.ne
  have hsmall : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hfun : Tendsto (fun n => eLpNorm ((u n).toFun - f) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound (ENNReal.ofReal r)
      (fun n x => (u n).toFun x - f x) (fun n => 1 / ((n : ℝ) + 1)) hsmall
      (fun n => Filter.Eventually.of_forall (hvalue n))
  have hgrad : Tendsto (fun n => eLpNorm ((u n).grad - fderiv ℝ f)
      (ENNReal.ofReal r) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound (ENNReal.ofReal r)
      (fun n x => (u n).grad x - fderiv ℝ f x) (fun n => 1 / ((n : ℝ) + 1)) hsmall
      hgradAE
  have herr (n : ℕ) : ∀ᵐ x ∂μ,
      ‖(u n).grad x - fderiv ℝ f x‖ ≤ 1 / ((n : ℝ) + 1) := by
    simpa [μ] using hgradAE n
  have hE := energy_tendsto_of_compact_C1_affSet_approx hr hΩ
    hWfinite hGrowth hformula hf hfs u herr
  exact ⟨u, huAff, by simpa [μ] using hfun, by simpa [μ] using hgrad, hE⟩

/-- Smooth compactly supported approximants from the segment-domain density theorem. -/
theorem exists_smooth_compact_sequence_w1p_segment
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hseg : SegmentProperty Ω) {p : ℝ} (hp : 1 ≤ p)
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
    exact exists_smooth_compact_approx_w1p_segment hΩ hbounded hseg hp u (hεpos n)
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

/-- Smooth compactly supported approximation on a bounded Lipschitz domain in arbitrary
dimension, obtained from the segment property and the generic cutoff/mollification argument. -/
theorem exists_smooth_compact_sequence_w1p_segment_generic
    {N m : ℕ} {Ω : Set (Sp N)} (hΩ : GoodDomain Ω)
    {p : ℝ} (hp : 1 ≤ p) [Nontrivial (Tgt m)]
    (u : W1p N m (ENNReal.ofReal p) Ω) :
    ∃ φ : ℕ → Sp N → Tgt m,
      (∀ n, HasCompactSupport (φ n) ∧ ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u.toFun) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - u.grad) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have happrox : ∀ n, ∃ φ : Sp N → Tgt m,
      HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (φ - u.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (ε n) ∧
      eLpNorm (fderiv ℝ φ - u.grad) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤ ENNReal.ofReal (ε n) := by
    intro n
    exact exists_smooth_compact_approx_w1p_segment_generic hΩ.1 hΩ.2.1
      (segmentProperty_of_lipschitzDomainN hΩ.2.2.2) hp u (hεpos n)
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
    exact ((hφ n).2.2.1).trans hn
  · rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp hENN) δ hδ] with n hn
    exact ((hφ n).2.2.2).trans hn

/-- On a bounded Lipschitz domain in arbitrary finite dimension, Sobolev data admit strong
`AffSet` approximations by combining segment-domain smooth density and Kuhn interpolation. -/
theorem exists_affSet_strong_approx_w1p_lipschitz
    {N m : ℕ} {r : ℝ} {Ω : Set (Sp N)} (hΩ : GoodDomain Ω)
    (hr : 1 ≤ r) [Nontrivial (Tgt m)]
    (u : W1p N m (ENNReal.ofReal r) Ω) :
    ∃ v : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      (∀ n, v n ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      Tendsto (fun n => eLpNorm ((v n).toFun - u.toFun) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((v n).grad - u.grad) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) := by
  exact exists_affSet_strong_approx_w1p_of_smooth_sequence hΩ hr
    (exists_smooth_compact_sequence_w1p_segment_generic hΩ hr u)

/-- On a bounded Lipschitz plane domain, arbitrary Sobolev data admit a strong
`AffSet` approximation. The graph definition in `GoodDomain` gives the segment property;
the construction is a diagonal of smooth density and global Kuhn interpolation. -/
theorem exists_affSet_strong_approx_w1p_lipschitz_plane
    {r : ℝ} {Ω : Set (Sp 2)} (hΩ : GoodDomain Ω)
    (hr : 1 ≤ r)
    (u : W1p 2 3 (ENNReal.ofReal r) Ω) :
    ∃ v : ℕ → W1p 2 3 (ENNReal.ofReal r) Ω,
      (∀ n, v n ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      Tendsto (fun n => eLpNorm ((v n).toFun - u.toFun) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((v n).grad - u.grad) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  have hseg : SegmentProperty Ω := segmentProperty_of_lipschitzDomainN_plane hΩ.2.2.2
  obtain ⟨f, hf, hfun, hgrad⟩ := exists_smooth_compact_sequence_w1p_segment
    hΩ.1 hΩ.2.1 hseg hr u
  have hstage : ∀ n : ℕ, ∃ a : ℕ → W1p 2 3 (ENNReal.ofReal r) Ω,
      (∀ k, a k ∈ AffSet (ENNReal.ofReal r) Ω) ∧
      (∀ k x, ‖(a k).toFun x - f n x‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∀ k, ∀ᵐ x ∂(volume.restrict Ω),
        ‖(a k).grad x - fderiv ℝ (f n) x‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro n
    exact exists_affSet_sequence_approx_of_C1_compactSupport hΩ
      ((hf n).2.of_le (by exact_mod_cast le_top)) (hf n).1
  choose a ha hval hder using hstage
  let v : ℕ → W1p 2 3 (ENNReal.ofReal r) Ω := fun n => a n n
  have hsmall : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  let μ : Measure (Sp 2) := volume.restrict Ω
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.2.1.measure_lt_top.ne
  have hinterpFun : Tendsto (fun n => eLpNorm
      (fun x => (v n).toFun x - f n x) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound (ENNReal.ofReal r)
      (fun n x => (v n).toFun x - f n x) (fun n => 1 / ((n : ℝ) + 1))
      hsmall (fun n => Filter.Eventually.of_forall (hval n n))
  have hinterpGrad : Tendsto (fun n => eLpNorm
      (fun x => (v n).grad x - fderiv ℝ (f n) x) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound (ENNReal.ofReal r)
      (fun n x => (v n).grad x - fderiv ℝ (f n) x) (fun n => 1 / ((n : ℝ) + 1))
      hsmall (fun n => hder n n)
  have hfunMeas₁ (n : ℕ) : AEStronglyMeasurable
      (fun x => (v n).toFun x - f n x) μ :=
    (v n).memLp.1.sub (hf n).2.continuous.aestronglyMeasurable
  have hfunMeas₂ (n : ℕ) : AEStronglyMeasurable
      (fun x => f n x - u.toFun x) μ :=
    (hf n).2.continuous.aestronglyMeasurable.sub u.memLp.1
  have hgradMeas₁ (n : ℕ) : AEStronglyMeasurable
      (fun x => (v n).grad x - fderiv ℝ (f n) x) μ :=
    (v n).memLp_grad.1.sub (measurable_fderiv ℝ (f n)).aestronglyMeasurable
  have hgradMeas₂ (n : ℕ) : AEStronglyMeasurable
      (fun x => fderiv ℝ (f n) x - u.grad x) μ :=
    (measurable_fderiv ℝ (f n)).aestronglyMeasurable.sub u.memLp_grad.1
  have hfunTarget : Tendsto (fun n => eLpNorm (fun x =>
      ((v n).toFun x - f n x) + (f n x - u.toFun x)) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_add_of_tendsto_zero (by simpa using ENNReal.ofReal_le_ofReal hr)
      hfunMeas₁ hfunMeas₂ hinterpFun hfun
  have hgradTarget : Tendsto (fun n => eLpNorm (fun x =>
      ((v n).grad x - fderiv ℝ (f n) x) + (fderiv ℝ (f n) x - u.grad x))
      (ENNReal.ofReal r) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_add_of_tendsto_zero (by simpa using ENNReal.ofReal_le_ofReal hr)
      hgradMeas₁ hgradMeas₂ hinterpGrad hgrad
  have hfunEq : (fun n => fun x => (v n).toFun x - u.toFun x) =
      (fun n x => ((v n).toFun x - f n x) + (f n x - u.toFun x)) := by
    funext n x
    abel
  have hgradEq : (fun n => fun x => (v n).grad x - u.grad x) =
      (fun n x => ((v n).grad x - fderiv ℝ (f n) x) +
        (fderiv ℝ (f n) x - u.grad x)) := by
    funext n x
    abel
  refine ⟨v, fun n => ha n n, ?_, ?_⟩
  · rw [show (fun n => eLpNorm ((v n).toFun - u.toFun)
        (ENNReal.ofReal r) (volume.restrict Ω)) =
      (fun n => eLpNorm (fun x =>
        ((v n).toFun x - f n x) + (f n x - u.toFun x))
        (ENNReal.ofReal r) (volume.restrict Ω)) by
        funext n
        exact congrArg (fun g : Sp 2 → Tgt 3 =>
          eLpNorm g (ENNReal.ofReal r) (volume.restrict Ω)) (congrFun hfunEq n)]
    simpa [μ] using hfunTarget
  · rw [show (fun n => eLpNorm ((v n).grad - u.grad)
        (ENNReal.ofReal r) (volume.restrict Ω)) =
      (fun n => eLpNorm (fun x =>
        ((v n).grad x - fderiv ℝ (f n) x) +
          (fderiv ℝ (f n) x - u.grad x))
        (ENNReal.ofReal r) (volume.restrict Ω)) by
        funext n
        exact congrArg (fun g : Sp 2 → Mat 3 2 =>
          eLpNorm g (ENNReal.ofReal r) (volume.restrict Ω)) (congrFun hgradEq n)]
    simpa [μ] using hgradTarget

/-- Dacorogna's weak recovery sequence on the plane: the strong `AffSet` approximants are
reindexed with summable gradient errors, which supplies the integrable energy majorant needed for
the final dominated-convergence diagonal. -/
theorem dacorognaWeakRecovery_lipschitz_plane_of_QW_growth_affine
    {r : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hQfinite : ∀ F, QW W F ≠ ⊤)
    (hQGrowth : HasGrowth r (QW W)) (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W)
    (v : W1p 2 3 (ENNReal.ofReal r) Ω) :
    ∃ u : ℕ → W1p 2 3 (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (∫⁻ x in Ω, QW W (v.grad x))) ∧
      (∀ n, u n ∈ AffSet (ENNReal.ofReal r) Ω) := by
  obtain ⟨a, ha, hfun, hgrad⟩ :=
    exists_affSet_strong_approx_w1p_lipschitz_plane hΩ (by linarith) v
  obtain ⟨s, hsAtTop, hsGeom⟩ := exists_subsequence_with_geometric_error hgrad
  let b : ℕ → W1p 2 3 (ENNReal.ofReal r) Ω := fun n => a (s n)
  have hbAff (n : ℕ) : b n ∈ AffSet (ENNReal.ofReal r) Ω := ha (s n)
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    exact (summable_nat_add_iff 1).2 summable_geometric_two
  have hgeomNonneg (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hgeomENN : (∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hgeomNonneg hgeom]
    exact ENNReal.ofReal_ne_top
  have herrle (n : ℕ) :
      eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r) (volume.restrict Ω) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    exact hsGeom n
  have herrorSum :
      (∑' n, eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r)
        (volume.restrict Ω)) ≠ ∞ := by
    have hle := ENNReal.tsum_le_tsum herrle
    exact ne_of_lt (lt_of_le_of_lt hle hgeomENN.lt_top)
  obtain ⟨B, hBint, hBbound⟩ := exists_growth_majorant_of_summable_gradient_errors
    hr hΩ hQGrowth v.memLp_grad herrorSum
  have hVcont : Continuous (QW W) := by
    rw [hformula]
    apply continuous_ZW_of_finite_values
    intro F
    rw [← hformula]
    exact hQfinite F
  have herrorMeas (n : ℕ) : AEStronglyMeasurable
      (fun x => (b n).grad x - v.grad x) (volume.restrict Ω) :=
    (b n).memLp_grad.1.sub v.memLp_grad.1
  have haeErr := ae_tendsto_zero_of_summable_eLpNorm
    (ENNReal.one_le_ofReal.mpr (by linarith))
    herrorMeas herrorSum
  have hgradPoint : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n => (b n).grad x) atTop (𝓝 (v.grad x)) := by
    filter_upwards [haeErr] with x hx
    have h := hx.add_const (v.grad x)
    simpa using h
  have henergy := energy_tendsto_of_ae_grad_tendsto_of_integrable_majorant
    hΩ hVcont hBbound hBint hgradPoint
  have henergy' : Tendsto (fun n => energy (QW W) (b n)) atTop
      (𝓝 (energy (QW W) v)) := by
    simpa [energy] using henergy
  let E : ℝ≥0∞ := ∫⁻ x in Ω, B x
  have hEtop : E ≠ ∞ := by simpa [E] using hBint
  have henergyBound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, energy (QW W) (b n) ≤ C := by
    refine ⟨E, hEtop, fun n => ?_⟩
    unfold energy
    exact lintegral_mono_ae (hBbound n)
  have hgradBound : ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ n,
      eLpNorm (b n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ L := by
    let L : ℝ≥0∞ := 1 + eLpNorm v.grad (ENNReal.ofReal r) (volume.restrict Ω)
    have hLtop : L ≠ ∞ := by
      dsimp [L]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, v.memLp_grad.eLpNorm_ne_top⟩
    refine ⟨L, hLtop, fun n => ?_⟩
    have hmeas : AEStronglyMeasurable ((b n).grad - v.grad) (volume.restrict Ω) :=
      herrorMeas n
    have hsum := eLpNorm_add_le hmeas v.memLp_grad.1
      (ENNReal.one_le_ofReal.mpr (by linarith))
    have hrepr : (b n).grad = ((b n).grad - v.grad) + v.grad := by
      funext x
      ext i j
      simp
    calc
      eLpNorm (b n).grad (ENNReal.ofReal r) (volume.restrict Ω) =
          eLpNorm (((b n).grad - v.grad) + v.grad) (ENNReal.ofReal r)
            (volume.restrict Ω) := congrArg
              (fun g : Sp 2 → Mat 3 2 =>
                eLpNorm g (ENNReal.ofReal r) (volume.restrict Ω)) hrepr
      _ ≤ eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r) (volume.restrict Ω) +
          eLpNorm v.grad (ENNReal.ofReal r) (volume.restrict Ω) := hsum
      _ ≤ 1 + eLpNorm v.grad (ENNReal.ofReal r) (volume.restrict Ω) := by
        gcongr
        calc
          eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r) (volume.restrict Ω) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := herrle n
          _ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (pow_le_one₀ (by norm_num) (by norm_num))
  have hfun' : Tendsto (fun n => eLpNorm ((b n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := hfun.comp hsAtTop
  have hgrad' : Tendsto (fun n => eLpNorm ((b n).grad - v.grad)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := hgrad.comp hsAtTop
  obtain ⟨u, huWeak, huEnergy, _huAffine⟩ := exists_weak_recovery_of_strong_AffSet_approximation
    hr hΩ hQfinite hcoer hformula b hbAff hfun' hgrad' henergy'
    henergyBound hgradBound
  exact ⟨u, huWeak, by simpa [energy] using huEnergy, _huAffine⟩

/-- Weak recovery on an arbitrary bounded Lipschitz domain and in arbitrary finite dimensions.
The strong `AffSet` approximation is selected with summable gradient errors; the growth bound
then supplies an integrable majorant for the energy diagonal. -/
theorem dacorognaWeakRecovery_lipschitz_of_QW_growth_affine
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    [Nontrivial (Tgt m)]
    (hQfinite : ∀ F, QW W F ≠ ⊤)
    (hQGrowth : HasGrowth r (QW W)) (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W)
    (v : W1p N m (ENNReal.ofReal r) Ω) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (∫⁻ x in Ω, QW W (v.grad x))) ∧
      (∀ n, u n ∈ AffSet (ENNReal.ofReal r) Ω) := by
  obtain ⟨a, ha, hfun, hgrad⟩ :=
    exists_affSet_strong_approx_w1p_lipschitz (r := r) (Ω := Ω) hΩ (by linarith) v
  obtain ⟨s, hsAtTop, hsGeom⟩ := exists_subsequence_with_geometric_error hgrad
  let b : ℕ → W1p N m (ENNReal.ofReal r) Ω := fun n => a (s n)
  have hbAff (n : ℕ) : b n ∈ AffSet (ENNReal.ofReal r) Ω := ha (s n)
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    exact (summable_nat_add_iff 1).2 summable_geometric_two
  have hgeomNonneg (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hgeomENN : (∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hgeomNonneg hgeom]
    exact ENNReal.ofReal_ne_top
  have herrle (n : ℕ) :
      eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r) (volume.restrict Ω) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := hsGeom n
  have herrorSum :
      (∑' n, eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r)
        (volume.restrict Ω)) ≠ ∞ := by
    have hle := ENNReal.tsum_le_tsum herrle
    exact ne_of_lt (lt_of_le_of_lt hle hgeomENN.lt_top)
  obtain ⟨B, hBint, hBbound⟩ := exists_growth_majorant_of_summable_gradient_errors
    hr hΩ hQGrowth v.memLp_grad herrorSum
  have hVcont : Continuous (QW W) := by
    rw [hformula]
    apply continuous_ZW_of_finite_values
    intro F
    rw [← hformula]
    exact hQfinite F
  have herrorMeas (n : ℕ) : AEStronglyMeasurable
      (fun x => (b n).grad x - v.grad x) (volume.restrict Ω) :=
    (b n).memLp_grad.1.sub v.memLp_grad.1
  have haeErr := ae_tendsto_zero_of_summable_eLpNorm
    (ENNReal.one_le_ofReal.mpr (by linarith)) herrorMeas herrorSum
  have hgradPoint : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n => (b n).grad x) atTop (𝓝 (v.grad x)) := by
    filter_upwards [haeErr] with x hx
    have h := hx.add_const (v.grad x)
    simpa using h
  have henergy := energy_tendsto_of_ae_grad_tendsto_of_integrable_majorant
    hΩ hVcont hBbound hBint hgradPoint
  have henergy' : Tendsto (fun n => energy (QW W) (b n)) atTop
      (𝓝 (energy (QW W) v)) := by
    simpa [energy] using henergy
  let E : ℝ≥0∞ := ∫⁻ x in Ω, B x
  have hEtop : E ≠ ∞ := by simpa [E] using hBint
  have henergyBound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, energy (QW W) (b n) ≤ C := by
    refine ⟨E, hEtop, fun n => ?_⟩
    unfold energy
    exact lintegral_mono_ae (hBbound n)
  have hgradBound : ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ n,
      eLpNorm (b n).grad (ENNReal.ofReal r) (volume.restrict Ω) ≤ L := by
    let L : ℝ≥0∞ := 1 + eLpNorm v.grad (ENNReal.ofReal r) (volume.restrict Ω)
    have hLtop : L ≠ ∞ := by
      dsimp [L]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, v.memLp_grad.eLpNorm_ne_top⟩
    refine ⟨L, hLtop, fun n => ?_⟩
    have hmeas : AEStronglyMeasurable ((b n).grad - v.grad) (volume.restrict Ω) :=
      herrorMeas n
    have hsum := eLpNorm_add_le hmeas v.memLp_grad.1
      (ENNReal.one_le_ofReal.mpr (by linarith))
    have hrepr : (b n).grad = ((b n).grad - v.grad) + v.grad := by
      funext x
      ext i j
      simp
    calc
      eLpNorm (b n).grad (ENNReal.ofReal r) (volume.restrict Ω) =
          eLpNorm (((b n).grad - v.grad) + v.grad) (ENNReal.ofReal r)
            (volume.restrict Ω) := congrArg
              (fun g : Sp N → Mat m N => eLpNorm g (ENNReal.ofReal r)
                (volume.restrict Ω)) hrepr
      _ ≤ eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r) (volume.restrict Ω) +
          eLpNorm v.grad (ENNReal.ofReal r) (volume.restrict Ω) := hsum
      _ ≤ 1 + eLpNorm v.grad (ENNReal.ofReal r) (volume.restrict Ω) := by
        gcongr
        calc
          eLpNorm ((b n).grad - v.grad) (ENNReal.ofReal r) (volume.restrict Ω) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := herrle n
          _ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (pow_le_one₀ (by norm_num) (by norm_num))
  have hfun' : Tendsto (fun n => eLpNorm ((b n).toFun - v.toFun)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := hfun.comp hsAtTop
  have hgrad' : Tendsto (fun n => eLpNorm ((b n).grad - v.grad)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := hgrad.comp hsAtTop
  obtain ⟨u, huWeak, huEnergy, _huAffine⟩ :=
    exists_weak_recovery_of_strong_AffSet_approximation hr hΩ hQfinite hcoer hformula
      b hbAff hfun' hgrad' henergy' henergyBound hgradBound
  exact ⟨u, huWeak, by simpa [energy] using huEnergy, _huAffine⟩

/-- Public weak-recovery statement with only the energy information retained. -/
theorem dacorognaWeakRecovery_lipschitz_plane_of_QW_growth
    {r : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hQfinite : ∀ F, QW W F ≠ ⊤)
    (hQGrowth : HasGrowth r (QW W)) (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W)
    (v : W1p 2 3 (ENNReal.ofReal r) Ω) :
    ∃ u : ℕ → W1p 2 3 (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (∫⁻ x in Ω, QW W (v.grad x))) := by
  obtain ⟨u, hweak, henergy, _haffine⟩ :=
    dacorognaWeakRecovery_lipschitz_plane_of_QW_growth_affine
      hr hΩ hQfinite hQGrowth hcoer hformula v
  exact ⟨u, hweak, henergy⟩

/-- Under the original `p`-growth assumption on `W`, the relaxed integrand also has
`p`-growth because `QW W ≤ W`. This compatibility wrapper gives the original Dacorogna
statement from the sharper recovery theorem under growth of `QW W` alone. -/
theorem dacorognaWeakRecovery_lipschitz_plane
    {r : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hWfinite : ∀ F, W F ≠ ⊤)
    (hGrowth : HasGrowth r W) (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W)
    (v : W1p 2 3 (ENNReal.ofReal r) Ω) :
    ∃ u : ℕ → W1p 2 3 (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (∫⁻ x in Ω, QW W (v.grad x))) := by
  have hQGrowth : HasGrowth r (QW W) := by
    obtain ⟨c, hc, hcW⟩ := hGrowth
    refine ⟨c, hc, fun F => ?_⟩
    exact (QW_le_integrand W F).trans (hcW F)
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F
    exact ne_top_of_le_ne_top (hWfinite F) (QW_le_integrand W F)
  exact dacorognaWeakRecovery_lipschitz_plane_of_QW_growth hr hΩ hQfinite
    hQGrowth hcoer hformula v

end

end BenBelgacemBennequin
