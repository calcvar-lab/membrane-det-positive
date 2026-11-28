import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MeasureRegular
import BenBelgacemBennequin.AFVendor.Soboxmeasures.ShortCutMass

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

























open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}



theorem le_ball_of_le_closedBall {α β : Measure (Sp N)} {x : Sp N} {c : ℝ≥0∞}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), c * α (closedBall x s) ≤ β (closedBall x s)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * α (ball x r) ≤ β (ball x r) := by
  obtain ⟨s₀, hs₀, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hs₀] with r ⟨hr0, hrs⟩
  set rn : ℕ → ℝ := fun n => r - r / (n + 2) with hrn_def
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n => by
    have : r / (n + 2) < r := div_lt_self hr0 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    simp only [hrn_def]; linarith
  have hrn_lt : ∀ n : ℕ, rn n < r := fun n => by
    simp only [hrn_def]; have : 0 < r / (n + 2) := by positivity
    linarith
  have hmono : Monotone fun n => closedBall x (rn n) := by
    intro m n hmn
    apply closedBall_subset_closedBall
    simp only [hrn_def]
    have : r / ((n : ℝ) + 2) ≤ r / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr0.le (by positivity)
        (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    linarith
  have hU : ball x r = ⋃ n, closedBall x (rn n) := by
    apply Subset.antisymm
    · intro y hy
      rw [mem_ball] at hy
      have hgap : 0 < r - dist y x := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist y x))
      refine mem_iUnion.2 ⟨n, ?_⟩
      rw [mem_closedBall]
      simp only [hrn_def]
      have h1 : r / (r - dist y x) < n + 2 := by linarith
      have h2 : r / ((n : ℝ) + 2) < r - dist y x := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hgap] at h1
        linarith
      linarith
    · exact iUnion_subset fun n => closedBall_subset_ball (hrn_lt n)
  rw [hU, hmono.measure_iUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_mono fun n => hP ⟨hrn_pos n, (hrn_lt n).trans hrs⟩


theorem tendsto_half_nhdsGT' : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_Ioi.2 (div_pos (mem_Ioi.1 hr) (by norm_num))





theorem ae_tendsto_rnDeriv_cube [NeZero N] (σ lam : Measure (Sp N)) [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure lam] :
    ∀ᵐ x ∂σ, Tendsto (fun ρ => lam (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)
      (𝓝 (lam.rnDeriv σ x)) := by
  filter_upwards [(Besicovitch.vitaliFamily σ).ae_tendsto_rnDeriv lam,
    (Besicovitch.vitaliFamily σ).ae_tendsto_rnDeriv σ, Measure.rnDeriv_self σ,
    Measure.rnDeriv_lt_top lam σ] with x hlam hσ hσ1 hfin
  set L := lam.rnDeriv σ x
  have hlamb := hlam.comp (Besicovitch.tendsto_filterAt σ x)
  have hσb := hσ.comp (Besicovitch.tendsto_filterAt σ x)
  rw [hσ1] at hσb
  have hcBfin : ∀ (μ : Measure (Sp N)) [IsLocallyFiniteMeasure μ] (s : ℝ),
      μ (closedBall x s) ≠ ⊤ := fun μ _ s => (isCompact_closedBall x s).measure_lt_top.ne
  have hBfin : ∀ (μ : Measure (Sp N)) [IsLocallyFiniteMeasure μ] (r : ℝ),
      μ (ball x r) ≠ ⊤ := fun μ _ r => measure_ball_lt_top.ne
  -- positivity of `σ` on small balls
  have hcBpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), σ (closedBall x s) ≠ 0 := by
    have h := hσb.eventually (lt_mem_nhds (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))
    filter_upwards [h] with s hs h0
    simp [h0] at hs
  have hBpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), σ (ball x r) ≠ 0 := by
    filter_upwards [tendsto_half_nhdsGT'.eventually hcBpos, self_mem_nhdsWithin] with r hr hr0
    exact fun h0 => hr (measure_mono_null (closedBall_subset_ball (by
      have : (0 : ℝ) < r := hr0
      linarith)) h0)
  -- the limit along open balls
  have hball : Tendsto (fun r => lam (ball x r) / σ (ball x r)) (𝓝[>] 0) (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨a', haa', ha'L⟩ := exists_between ha
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), a' * σ (closedBall x s) ≤ lam (closedBall x s) := by
        filter_upwards [hlamb.eventually (lt_mem_nhds ha'L)] with s hs
        exact ((ENNReal.lt_div_iff_mul_lt (Or.inr (ne_top_of_lt ha'L))
          (Or.inl (hcBfin σ s))).1 hs).le
      filter_upwards [le_ball_of_le_closedBall h1, hBpos] with r hr hr0
      exact lt_of_lt_of_le haa' ((ENNReal.le_div_iff_mul_le (Or.inl hr0)
        (Or.inl (hBfin σ r))).2 hr)
    · obtain ⟨b', hLb', hb'b⟩ := exists_between hb
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 * lam (closedBall x s) ≤ (b' • σ) (closedBall x s) := by
        filter_upwards [hlamb.eventually (gt_mem_nhds hLb'), hcBpos] with s hs hs0
        rw [one_mul, Measure.smul_apply, smul_eq_mul]
        exact ((ENNReal.div_lt_iff (a := b') (b := σ (closedBall x s))
          (c := lam (closedBall x s)) (Or.inl hs0) (Or.inl (hcBfin σ s))).1 hs).le
      filter_upwards [le_ball_of_le_closedBall h1] with r hr
      rw [one_mul, Measure.smul_apply, smul_eq_mul] at hr
      exact lt_of_le_of_lt (ENNReal.div_le_of_le_mul hr) hb'b
  have hcomp := hball.comp tendsto_half_nhdsGT'
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  simp only [Function.comp_apply, cube_eq_ball (show (0 : ℝ) < ρ from hρ)]


theorem ae_tendsto_add_ratio_cube [NeZero N] (σ τ : Measure (Sp N)) [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure τ] (hτσ : τ ⟂ₘ σ) :
    ∀ᵐ x ∂σ, Tendsto (fun ρ => (σ + τ) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [ae_tendsto_rnDeriv_cube σ σ, ae_tendsto_rnDeriv_cube σ τ,
    Measure.rnDeriv_self σ, (Measure.rnDeriv_eq_zero τ σ).2 hτσ] with x h1 h2 h3 h4
  rw [h3] at h1
  rw [h4, Pi.zero_apply] at h2
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun ρ => ?_)
  simp only [Measure.coe_add, Pi.add_apply, ENNReal.add_div]



theorem ae_restrict_of_ball_cover {Ω : Set (Sp N)} (hΩ : IsOpen Ω) (σ : Measure (Sp N))
    {P : Sp N → Prop}
    (hP : ∀ (c : Sp N) (r : ℝ), 0 < r → closedBall c r ⊆ Ω → ∀ᵐ x ∂(σ.restrict (ball c r)), P x) :
    ∀ᵐ x ∂(σ.restrict Ω), P x := by
  let ι := {q : Sp N × ℝ // 0 < q.2 ∧ closedBall q.1 q.2 ⊆ Ω}
  let s : ι → Set (Sp N) := fun i => ball i.1.1 i.1.2
  have hcover : (⋃ i, s i) = Ω := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => ball_subset_closedBall.trans i.2.2
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
      refine mem_iUnion.2 ⟨⟨(x, ε / 2), half_pos hε,
        (closedBall_subset_ball (by linarith)).trans hball⟩, ?_⟩
      exact mem_ball_self (half_pos hε)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable s fun _ => isOpen_ball
  rw [← hcover, ← hTU, ae_restrict_biUnion_iff s hT]
  exact fun i _ => hP i.1.1 i.1.2 i.2.1 i.2.2




theorem ae_tendsto_rnDeriv_cube_of_isOpen [NeZero N] {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (σ lam : Measure (Sp N)) [IsLocallyFiniteMeasure σ] [SigmaFinite lam]
    (hlam : ∀ K, IsCompact K → K ⊆ Ω → lam K < ⊤) :
    ∀ᵐ x ∂(σ.restrict Ω), Tendsto (fun ρ => lam (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)
      (𝓝 (lam.rnDeriv σ x)) := by
  refine ae_restrict_of_ball_cover hΩ σ fun c r hr hcr => ?_
  set B := ball c r with hB_def
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  have hBfin : lam B ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (hlam _ (isCompact_closedBall _ _) hcr)).ne
  have : IsFiniteMeasure (lam.restrict B) := isFiniteMeasure_restrict.2 hBfin
  filter_upwards [ae_restrict_of_ae (ae_tendsto_rnDeriv_cube σ (lam.restrict B)),
    ae_restrict_of_ae (Measure.rnDeriv_restrict lam σ hBm), ae_restrict_mem hBm]
    with x hx hrn hxB
  rw [hrn, indicator_of_mem hxB] at hx
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 isOpen_ball x hxB
  refine hx.congr' ?_
  have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 2 * δ :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hlt] with ρ hρ hρδ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hsub : cube ρ x ⊆ B := by
    rw [cube_eq_ball hρ0]
    exact (ball_subset_ball (by linarith)).trans hδB
  rw [Measure.restrict_apply (isOpen_cube _ x).measurableSet, inter_eq_left.2 hsub]

variable {l : ℕ}


noncomputable abbrev muOf (νs : VectorMeasure (Sp N) (Rl l)) : Measure (Sp N) :=
  volume + νs.variation





theorem splitting_ratio [NeZero N] (νs : VectorMeasure (Sp N) (Rl l))
    (hsing : νs.variation ⟂ₘ volume) :
    (∀ᵐ x ∂(volume : Measure (Sp N)), Tendsto
      (fun ρ => (muOf νs) (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ᵐ x ∂νs.variation, Tendsto
      (fun ρ => (muOf νs) (cube ρ x) / νs.variation (cube ρ x)) (𝓝[>] 0) (𝓝 1)) := by
  have := isFiniteMeasure_variation νs
  refine ⟨ae_tendsto_add_ratio_cube volume νs.variation hsing, ?_⟩
  have h := ae_tendsto_add_ratio_cube νs.variation volume hsing.symm
  simpa only [add_comm (νs.variation)] using h







theorem splitting_rnDeriv [NeZero N] (νs : VectorMeasure (Sp N) (Rl l))
    (hsing : νs.variation ⟂ₘ volume) (lam : Measure (Sp N)) [SigmaFinite lam] :
    lam.rnDeriv volume =ᵐ[volume] lam.rnDeriv (muOf νs) ∧
    lam.rnDeriv νs.variation =ᵐ[νs.variation] lam.rnDeriv (muOf νs) ∧
    ∀ B : Set (Sp N),
      ∫⁻ x in B, lam.rnDeriv (muOf νs) x ∂(muOf νs) =
        (∫⁻ x in B, lam.rnDeriv volume x) + ∫⁻ x in B, lam.rnDeriv νs.variation x ∂νs.variation ∧
      ∫⁻ x in B, lam.rnDeriv (muOf νs) x ∂(muOf νs) ≤ lam B := by
  have := isFiniteMeasure_variation νs
  have h1 : lam.rnDeriv (muOf νs) =ᵐ[volume] lam.rnDeriv volume :=
    Measure.rnDeriv_add_right_of_mutuallySingular hsing.symm
  have h2 : lam.rnDeriv (muOf νs) =ᵐ[νs.variation] lam.rnDeriv νs.variation := by
    rw [muOf, add_comm]
    exact Measure.rnDeriv_add_right_of_mutuallySingular hsing
  refine ⟨h1.symm, h2.symm, fun B => ⟨?_, Measure.setLIntegral_rnDeriv_le B⟩⟩
  rw [Measure.restrict_add, lintegral_add_measure]
  congr 1
  · exact lintegral_congr_ae (ae_restrict_of_ae h1)
  · exact lintegral_congr_ae (ae_restrict_of_ae h2)














































































































end Soboxmeasures


end BenBelgacemBennequin
