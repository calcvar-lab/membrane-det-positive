import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.VitaliLebesgue

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/























open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}




theorem ae_lower_density [NeZero N] (σ : Measure (Sp N)) [IsLocallyFiniteMeasure σ] :
    ∀ᵐ x ∂σ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c * r ^ N) ≤ σ (cube r x) := by
  filter_upwards [(Besicovitch.vitaliFamily σ).ae_tendsto_rnDeriv volume,
    Measure.rnDeriv_lt_top volume σ] with x hx hfin
  set L := volume.rnDeriv σ x
  set K : ℝ≥0∞ := L + 1 with hK_def
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.one_ne_top⟩
  have hK0 : K ≠ 0 := by simp [hK_def]
  have hKpos : 0 < K.toReal := ENNReal.toReal_pos hK0 hKtop
  have h := hx.comp (Besicovitch.tendsto_filterAt σ x)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (closedBall x r) / σ (closedBall x r) < K :=
    h.eventually (gt_mem_nhds (ENNReal.lt_add_right hfin.ne one_ne_zero))
  have h4 : Tendsto (fun r : ℝ => r / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (4 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_Ioi.2 (div_pos (mem_Ioi.1 hr) (by norm_num))
  refine ⟨(1 / 2) ^ N / K.toReal, by positivity, ?_⟩
  filter_upwards [h4.eventually hev, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  have hvol : volume (closedBall x (r / 4)) = ENNReal.ofReal ((r / 2) ^ N) := by
    rw [Real.volume_pi_closedBall x (by positivity), Fintype.card_fin]
    congr 1
    ring
  have hle : volume (closedBall x (r / 4)) ≤ σ (closedBall x (r / 4)) * K := by
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inr hKtop) (Or.inr hK0)).1 hr.le
  have hsub : closedBall x (r / 4) ⊆ cube r x := by
    rw [cube_eq_ball hr0']
    exact closedBall_subset_ball (by linarith)
  calc ENNReal.ofReal ((1 / 2) ^ N / K.toReal * r ^ N)
      = ENNReal.ofReal ((r / 2) ^ N) / K := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hKtop]
        rw [← ENNReal.ofReal_div_of_pos hKpos]
        congr 1
        rw [div_pow, div_pow]
        field_simp
        ring
    _ ≤ σ (closedBall x (r / 4)) := by
        rw [← hvol]
        exact ENNReal.div_le_of_le_mul hle
    _ ≤ σ (cube r x) := measure_mono hsub




theorem measure_regular [NeZero N] (σ : Measure (Sp N)) [IsLocallyFiniteMeasure σ] :
    ∀ᵐ x ∂σ, ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (t ^ N) ≤ limsup (fun ρ => σ (cube (t * ρ) x) / σ (cube ρ x)) (𝓝[>] 0) := by
  filter_upwards [ae_lower_density σ] with x ⟨c, hc, hlow⟩ t ⟨ht0, ht1⟩
  by_contra hlt
  push Not at hlt
  have htN : 0 < t ^ N := pow_pos ht0 N
  obtain ⟨s, hs0, hls, hst⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  rw [ENNReal.ofReal_lt_ofReal_iff htN] at hst
  set s₂ := max s (t ^ N / 2) with hs₂_def
  have hs₂pos : 0 < s₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hs₂lt : s₂ < t ^ N := max_lt hst (by linarith)
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), σ (cube (t * ρ) x) / σ (cube ρ x) < ENNReal.ofReal s₂ :=
    eventually_lt_of_limsup_lt (lt_of_lt_of_le hls (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨u, hu, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and hlow)
  set ρ₁ := u / 2 with hρ₁_def
  have hρ₁ : 0 < ρ₁ := div_pos hu (by norm_num)
  have hmem : ∀ k : ℕ, t ^ k * ρ₁ ∈ Ioo 0 u := by
    intro k
    refine ⟨by positivity, ?_⟩
    have : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht1.le
    nlinarith
  have hfin : ∀ ρ > 0, σ (cube ρ x) ≠ ⊤ := fun ρ hρ => by
    rw [cube_eq_ball hρ]; exact measure_ball_lt_top.ne
  set a : ℕ → ℝ≥0∞ := fun k => σ (cube (t ^ k * ρ₁) x) with ha_def
  have hstep : ∀ k, a (k + 1) ≤ ENNReal.ofReal s₂ * a k := by
    intro k
    have h := (hP (hmem k)).1
    have heq : t * (t ^ k * ρ₁) = t ^ (k + 1) * ρ₁ := by ring
    rw [heq] at h
    have hb0 : σ (cube (t ^ k * ρ₁) x) ≠ 0 := by
      refine (lt_of_lt_of_le ?_ (hP (hmem k)).2).ne'
      exact ENNReal.ofReal_pos.2 (by have := (hmem k).1; positivity)
    exact ((ENNReal.div_lt_iff (Or.inl hb0) (Or.inl (hfin _ (hmem k).1))).1 h).le
  have hiter : ∀ k, a k ≤ ENNReal.ofReal s₂ ^ k * a 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a (k + 1) ≤ ENNReal.ofReal s₂ * a k := hstep k
        _ ≤ ENNReal.ofReal s₂ * (ENNReal.ofReal s₂ ^ k * a 0) := by gcongr
        _ = ENNReal.ofReal s₂ ^ (k + 1) * a 0 := by ring
  -- the contradiction
  have ha0 : a 0 ≠ ⊤ := hfin _ (by simpa using hρ₁)
  set A := (a 0).toReal with hA_def
  have hA : a 0 = ENNReal.ofReal A := (ENNReal.ofReal_toReal ha0).symm
  have hreal : ∀ k : ℕ, c * ρ₁ ^ N * (t ^ N) ^ k ≤ s₂ ^ k * A := by
    intro k
    have h1 := (hP (hmem k)).2
    have h2 := h1.trans (hiter k)
    rw [hA, ← ENNReal.ofReal_pow hs₂pos.le, ← ENNReal.ofReal_mul (by positivity)] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    calc c * ρ₁ ^ N * (t ^ N) ^ k = c * (t ^ k * ρ₁) ^ N := by ring
      _ ≤ s₂ ^ k * A := h3
  have hq : 1 < t ^ N / s₂ := (one_lt_div hs₂pos).2 hs₂lt
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop
    (A / (c * ρ₁ ^ N))).exists
  have hcρ : 0 < c * ρ₁ ^ N := by positivity
  have h1 : A < (t ^ N / s₂) ^ k * (c * ρ₁ ^ N) := (div_lt_iff₀ hcρ).1 hk
  have h2 : (t ^ N / s₂) ^ k * (c * ρ₁ ^ N) ≤ A := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hs₂pos k)]
    linarith [hreal k]
  exact absurd (h1.trans_le h2) (lt_irrefl _)





theorem measure_regular_of_isOpen [NeZero N] {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (σ : Measure (Sp N)) (hσ : ∀ K, IsCompact K → K ⊆ Ω → σ K < ⊤) :
    ∀ᵐ x ∂(σ.restrict Ω), ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (t ^ N) ≤ limsup (fun ρ => σ (cube (t * ρ) x) / σ (cube ρ x)) (𝓝[>] 0) := by
  -- a countable cover of `Ω` by balls whose closures lie in `Ω`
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
  intro i _
  set B := s i with hB_def
  have hBfin : σ B ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (hσ _ (isCompact_closedBall _ _) i.2.2)).ne
  have : IsFiniteMeasure (σ.restrict B) := isFiniteMeasure_restrict.2 hBfin
  filter_upwards [measure_regular (σ.restrict B), ae_restrict_mem isOpen_ball.measurableSet]
    with x hx hxB t ht
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 isOpen_ball x hxB
  have heq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (σ.restrict B) (cube (t * ρ) x) / (σ.restrict B) (cube ρ x) =
        σ (cube (t * ρ) x) / σ (cube ρ x) := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 2 * δ :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hlt] with ρ hρ hρδ
    have hρ0 : (0 : ℝ) < ρ := hρ
    have hsub : cube ρ x ⊆ B := by
      rw [cube_eq_ball hρ0]
      exact (ball_subset_ball (by linarith)).trans hδB
    have htsub : cube (t * ρ) x ⊆ cube ρ x :=
      SubaddCube.cube_subset_cube (by nlinarith [ht.1, ht.2]) x
    rw [Measure.restrict_apply (isOpen_cube _ x).measurableSet,
      Measure.restrict_apply (isOpen_cube _ x).measurableSet,
      inter_eq_left.2 (htsub.trans hsub), inter_eq_left.2 hsub]
  rw [← limsup_congr heq]
  exact hx t ht

end Soboxmeasures


end BenBelgacemBennequin
