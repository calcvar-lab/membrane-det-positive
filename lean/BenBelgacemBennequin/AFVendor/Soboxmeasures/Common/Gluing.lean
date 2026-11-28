import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Scaling

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}


















variable (N) in














theorem tsum_eq_of_disjoint {E : Type*} [NormedAddCommGroup E] {f : ℕ → Sp N → E}
    {Q : ℕ → Set (Sp N)} (hQd : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hf0 : ∀ i, ∀ y ∉ Q i, f i y = 0) {i : ℕ} {y : Sp N} (hy : y ∈ Q i) :
    ∑' k, f k y = f i y :=
  tsum_eq_single i fun k hk => hf0 k y fun h => (hQd hk).le_bot ⟨h, hy⟩

theorem tsum_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E] {f : ℕ → Sp N → E}
    {Q : ℕ → Set (Sp N)} (hf0 : ∀ i, ∀ y ∉ Q i, f i y = 0) {y : Sp N} (hy : y ∉ ⋃ i, Q i) :
    ∑' k, f k y = 0 := by
  rw [show (fun k => f k y) = fun _ => 0 from funext fun k =>
    hf0 k y fun h => hy (mem_iUnion.2 ⟨k, h⟩), tsum_zero]

theorem hasSum_of_disjoint {E : Type*} [NormedAddCommGroup E] {f : ℕ → Sp N → E}
    {Q : ℕ → Set (Sp N)} (hQd : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hf0 : ∀ i, ∀ y ∉ Q i, f i y = 0) (y : Sp N) : HasSum (fun k => f k y) (∑' k, f k y) := by
  by_cases hy : ∃ i, y ∈ Q i
  · obtain ⟨i, hi⟩ := hy
    rw [tsum_eq_of_disjoint N hQd hf0 hi]
    exact hasSum_single i fun k hk => hf0 k y fun h => (hQd hk).le_bot ⟨h, hi⟩
  · have hy' : y ∉ ⋃ i, Q i := fun h => hy (mem_iUnion.1 h)
    rw [tsum_eq_zero_of_notMem hf0 hy', show (fun k => f k y) = fun _ => 0 from
      funext fun k => hf0 k y fun h => hy' (mem_iUnion.2 ⟨k, h⟩)]
    exact hasSum_zero

section PieceData

variable {W : Sp N → Mat m N → ℝ≥0∞} {ε : ℝ} {Ω : Set (Sp N)} {D : Sp N → Mat m N}
  {n : ℕ} {U : Fin n → Set (Sp N)} {ξ : Fin n → Mat m N}

end PieceData

section Competitor

variable {p : ℝ} [hP : Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}


theorem test_integrable (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Sp N → E}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict Ω)) {ψ : Sp N → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω)
    (v : Sp N) :
    Integrable (fun y => fderiv ℝ ψ y v • f y) ∧ Integrable (fun y => ψ y • f y) ∧
      (∀ y ∉ Ω, fderiv ℝ ψ y v = 0) ∧ ∀ y ∉ Ω, ψ y = 0 := by
  have hzero : ∀ y ∉ Ω, y ∉ tsupport ψ := fun y hy h => hy (hsub h)
  have hc1 : Continuous fun y => fderiv ℝ ψ y v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C1, hC1⟩ := hc1.bounded_above_of_compact_support
    ((hcs.fderiv (𝕜 := ℝ)).mono fun y hy h => hy (by change fderiv ℝ ψ y v = 0; rw [h]; rfl))
  obtain ⟨C2, hC2⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  have hs1 : ∀ y ∉ Ω, fderiv ℝ ψ y v = 0 := fun y hy => by
    have : fderiv ℝ ψ y = 0 := by
      by_contra h; exact hzero y hy (support_fderiv_subset ℝ h)
    rw [this]; rfl
  have hs2 : ∀ y ∉ Ω, ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (hzero y hy)
  exact ⟨integrable_smul_of_memLp hΩo hΩb hf hc1 hC1 hs1,
    integrable_smul_of_memLp hΩo hΩb hf hψ.continuous hC2 hs2, hs1, hs2⟩


theorem HasWeakGrad.congr_grad_ae {U : Set (Sp N)} {f : Sp N → Tgt m} {g g' : Sp N → Mat m N}
    (h : HasWeakGrad U f g) (hgg : g =ᵐ[volume] g') : HasWeakGrad U f g' := by
  intro ψ hψ hcs hsub v
  rw [h ψ hψ hcs hsub v]
  congr 1
  exact integral_congr_ae (hgg.mono fun y hy => by dsimp only; rw [hy])

theorem enorm_rpow_eq_tsum_indicator {E : Type*} [NormedAddCommGroup E]
    {Q : ℕ → Set (Sp N)} (hQd : Pairwise fun i j => Disjoint (Q i) (Q j))
    {F : Sp N → E} {h : ℕ → Sp N → E} (hFQ : ∀ i, ∀ y ∈ Q i, F y = h i y)
    (hFout : ∀ y ∉ ⋃ i, Q i, F y = 0) (y : Sp N) :
    ‖F y‖ₑ ^ p = ∑' i, (Q i).indicator (fun y => ‖h i y‖ₑ ^ p) y := by
  have hp0 : 0 < p := by linarith [ENNReal.one_le_ofReal.1 hP.out]
  by_cases hy : ∃ i, y ∈ Q i
  · obtain ⟨i, hi⟩ := hy
    rw [hFQ i y hi, tsum_eq_single i fun j hj =>
      indicator_of_notMem (fun h' => (hQd hj).le_bot ⟨h', hi⟩) _, indicator_of_mem hi]
  · have hy' : y ∉ ⋃ i, Q i := fun h' => hy (mem_iUnion.1 h')
    rw [hFout y hy', enorm_zero, ENNReal.zero_rpow_of_pos hp0]
    symm
    exact ENNReal.tsum_eq_zero.2 fun i => indicator_of_notMem (fun h' => hy ⟨i, h'⟩) _

theorem lintegral_enorm_rpow_le_tsum {E : Type*} [NormedAddCommGroup E]
    {Q : ℕ → Set (Sp N)} (hQo : ∀ i, IsOpen (Q i))
    (hQd : Pairwise fun i j => Disjoint (Q i) (Q j))
    {F : Sp N → E} {h : ℕ → Sp N → E} (hm : ∀ i, AEStronglyMeasurable (h i) volume)
    (hFQ : ∀ i, ∀ y ∈ Q i, F y = h i y) (hFout : ∀ y ∉ ⋃ i, Q i, F y = 0) :
    ∫⁻ y, ‖F y‖ₑ ^ p ≤ ∑' i, ∫⁻ y, ‖h i y‖ₑ ^ p := by
  rw [lintegral_congr fun y => enorm_rpow_eq_tsum_indicator hQd hFQ hFout y,
    lintegral_tsum fun i => ((hm i).enorm.pow_const p).indicator (hQo i).measurableSet]
  exact ENNReal.tsum_le_tsum fun i => by
    rw [lintegral_indicator (hQo i).measurableSet]
    exact setLIntegral_le_lintegral _ _






theorem W1p0.tsum_of_disjoint {O : Set (Sp N)} {Q : ℕ → Set (Sp N)} (hQo : ∀ i, IsOpen (Q i))
    (hQd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQO : ∀ i, Q i ⊆ O)
    {u : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hu : ∀ i, u i ∈ W1p0 (ENNReal.ofReal p) (Q i))
    (hgoff : ∀ i, ∀ᵐ y, y ∉ Q i → (u i).2 y = 0)
    (hsum1 : ∑' i, ∫⁻ y, ‖(u i).1 y‖ₑ ^ p < ⊤) (hsum2 : ∑' i, ∫⁻ y, ‖(u i).2 y‖ₑ ^ p < ⊤) :
    ((fun y => ∑' i, (u i).1 y), (fun y => ∑' i, (Q i).indicator (u i).2 y)) ∈
      W1p0 (ENNReal.ofReal p) O := by
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.1 hP.out
  have hp0 : 0 < p := by linarith
  have hPt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hP0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  set f : ℕ → Sp N → Tgt m := fun i => (u i).1 with hf_def
  set g : ℕ → Sp N → Mat m N := fun i => (Q i).indicator (u i).2 with hg_def
  have hf0 : ∀ i, ∀ y ∉ Q i, f i y = 0 := fun i => (hu i).1
  have hg0 : ∀ i, ∀ y ∉ Q i, g i y = 0 := fun i y hy => indicator_of_notMem hy _
  set Φ : Sp N → Tgt m := fun y => ∑' i, f i y with hΦ_def
  set Γ : Sp N → Mat m N := fun y => ∑' i, g i y with hΓ_def
  have hΦQ : ∀ i, ∀ y ∈ Q i, Φ y = f i y := fun i y hy => tsum_eq_of_disjoint N hQd hf0 hy
  have hΓQ : ∀ i, ∀ y ∈ Q i, Γ y = (u i).2 y := fun i y hy => by
    change ∑' k, g k y = _
    rw [tsum_eq_of_disjoint N hQd hg0 hy]
    exact indicator_of_mem hy _
  have hΦout : ∀ y ∉ ⋃ i, Q i, Φ y = 0 := fun y hy => tsum_eq_zero_of_notMem hf0 hy
  have hΓout : ∀ y ∉ ⋃ i, Q i, Γ y = 0 := fun y hy => tsum_eq_zero_of_notMem hg0 hy
  have hgae : ∀ i, (u i).2 =ᵐ[volume] g i := fun i => by
    filter_upwards [hgoff i] with y hy
    by_cases hyQ : y ∈ Q i
    · exact (indicator_of_mem hyQ _).symm
    · rw [hy hyQ]; exact (indicator_of_notMem hyQ _).symm
  have hfm : ∀ i, AEStronglyMeasurable (f i) volume := fun i => (hu i).2.1.1
  have hgm : ∀ i, AEStronglyMeasurable (g i) volume := fun i =>
    (hu i).2.2.1.1.indicator (hQo i).measurableSet
  have hΦm : AEStronglyMeasurable Φ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun n y => ∑ i ∈ Finset.range n, f i y)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun i _ => hfm i)
      (ae_of_all _ fun y => (hasSum_of_disjoint hQd hf0 y).tendsto_sum_nat)
  have hΓm : AEStronglyMeasurable Γ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun n y => ∑ i ∈ Finset.range n, g i y)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun i _ => hgm i)
      (ae_of_all _ fun y => (hasSum_of_disjoint hQd hg0 y).tendsto_sum_nat)
  have hΦLp : MemLp Φ (ENNReal.ofReal p) volume := by
    refine ⟨hΦm, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hP0 ENNReal.ofReal_ne_top).2 ?_⟩
    rw [hPt]
    exact (lintegral_enorm_rpow_le_tsum hQo hQd hfm hΦQ hΦout).trans_lt hsum1
  have hΓLp : MemLp Γ (ENNReal.ofReal p) volume := by
    refine ⟨hΓm, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hP0 ENNReal.ofReal_ne_top).2 ?_⟩
    rw [hPt]
    exact (lintegral_enorm_rpow_le_tsum hQo hQd (h := fun i => (u i).2)
      (fun i => (hu i).2.2.1.1) hΓQ hΓout).trans_lt hsum2
  refine ⟨fun y hy => hΦout y fun h' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact hy (hQO i hi), hΦLp, hΓLp, ?_⟩
  -- the weak-gradient identity, piece by piece
  intro ψt hψ hcs _ v
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball (0 : Sp N)
  have hUo : IsOpen (Metric.ball (0 : Sp N) R) := Metric.isOpen_ball
  have hUb : Bornology.IsBounded (Metric.ball (0 : Sp N) R) := Metric.isBounded_ball
  obtain ⟨hi1, -, -, -⟩ := test_integrable hUo hUb (hΦLp.restrict _) hψ hcs hR v
  have hΓv : MemLp (fun y => Γ y v) (ENNReal.ofReal p) volume :=
    hΓLp.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
  obtain ⟨-, hi2, -, -⟩ := test_integrable hUo hUb (hΓv.restrict _) hψ hcs hR v
  have hout1 : ∀ y ∉ ⋃ i, Q i, fderiv ℝ ψt y v • Φ y = 0 := fun y hy => by
    rw [hΦout y hy, smul_zero]
  have hout2 : ∀ y ∉ ⋃ i, Q i, ψt y • Γ y v = 0 := fun y hy => by
    rw [hΓout y hy]; simp
  have key : ∀ i, ∫ y in Q i, fderiv ℝ ψt y v • Φ y = -∫ y in Q i, ψt y • Γ y v := by
    intro i
    rw [setIntegral_congr_fun (hQo i).measurableSet
        (g := fun y => fderiv ℝ ψt y v • f i y) fun y hy => by rw [hΦQ i y hy],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [hf0 i y hy, smul_zero],
      (hu i).2.2.2 ψt hψ hcs (subset_univ _) v]
    congr 1
    rw [setIntegral_congr_fun (hQo i).measurableSet
        (g := fun y => ψt y • (u i).2 y v) fun y hy => by rw [hΓQ i y hy],
      setIntegral_eq_integral_of_ae_compl_eq_zero ((hgoff i).mono fun y hy hyQ => by
        rw [hy hyQ]; simp)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout2,
    integral_iUnion (fun i => (hQo i).measurableSet) hQd hi1.integrableOn,
    integral_iUnion (fun i => (hQo i).measurableSet) hQd hi2.integrableOn]
  simp_rw [key]
  exact tsum_neg

end Competitor

end Soboxmeasures


end BenBelgacemBennequin
