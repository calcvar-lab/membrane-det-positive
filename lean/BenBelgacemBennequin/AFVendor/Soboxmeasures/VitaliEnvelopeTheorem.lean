import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MorseVitali

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/
































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}


def Dominated (μ α : Measure (Sp N)) (Ω : Set (Sp N)) (G : Set (Sp N) → ℝ) : Prop :=
  ∀ O, IsOpen O → O ⊆ Ω → μ (frontier O) = 0 → |G O| ≤ α.real O



def Subadditive (μ : Measure (Sp N)) (Ω : Set (Sp N)) (G : Set (Sp N) → ℝ) : Prop :=
  ∀ U V O, IsOpen U → IsOpen V → IsOpen O → U.Nonempty → V.Nonempty → O ⊆ Ω → Disjoint U V →
    U ⊆ O → V ⊆ O → μ (O \ (U ∪ V)) = 0 → G O ≤ G U + G V


theorem le_sum_of_subadditive {μ : Measure (Sp N)} {Ω : Set (Sp N)} {G : Set (Sp N) → ℝ}
    (hG0 : G ∅ = 0) (hsub : Subadditive μ Ω G) {ι : Type*} (P : ι → Set (Sp N))
    (hPo : ∀ i, IsOpen (P i)) (hPne : ∀ i, (P i).Nonempty) (hPΩ : ∀ i, P i ⊆ Ω)
    (hPd : Pairwise (Disjoint on P)) (s : Finset ι) :
    G (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, G (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hG0]
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    have hUo : IsOpen (⋃ i ∈ s, P i) := isOpen_biUnion fun i _ => hPo i
    have hUne : (⋃ i ∈ s, P i).Nonempty := by
      obtain ⟨y, hy⟩ := hPne i₀
      exact ⟨y, mem_biUnion hi₀ hy⟩
    refine (hsub (P j) (⋃ i ∈ s, P i) _ (hPo j) hUo ((hPo j).union hUo) (hPne j) hUne
      (union_subset (hPΩ j) (iUnion₂_subset fun i _ => hPΩ i)) ?_ subset_union_left
      subset_union_right (by simp)).trans (by linarith)
    rw [disjoint_iUnion₂_right]
    exact fun i hi => hPd (fun h => hj (h ▸ hi))


theorem frontier_biUnion_finset_subset {ι : Type*} (P : ι → Set (Sp N)) (hPo : ∀ i, IsOpen (P i))
    (s : Finset ι) : frontier (⋃ i ∈ s, P i) ⊆ ⋃ i ∈ s, frontier (P i) := by
  intro y hy
  rw [frontier, (isOpen_iUnion fun i => isOpen_iUnion fun _ => hPo i).interior_eq,
    Finset.closure_biUnion] at hy
  obtain ⟨hyc, hyW⟩ := hy
  simp only [mem_iUnion] at hyc hyW ⊢
  obtain ⟨i, hi, hyi⟩ := hyc
  refine ⟨i, hi, ?_⟩
  rw [frontier, (hPo i).interior_eq]
  exact ⟨hyi, fun h => hyW ⟨i, hi, h⟩⟩


theorem frontier_diff_closure_subset (A B : Set (Sp N)) :
    frontier (A \ closure B) ⊆ frontier A ∪ frontier B := by
  intro y hy
  rw [sdiff_eq] at hy
  rcases frontier_inter_subset A (closure B)ᶜ hy with h | h
  · exact Or.inl h.1
  · rw [frontier_compl] at h
    exact Or.inr (frontier_closure_subset h.2)


theorem fam_center (Q : OCube N) : Fam Q.center Q := fun i => by
  simp only [OCube.coord, sub_self, inner_zero_right, abs_zero]
  exact div_pos Q.side_pos (by norm_num)


theorem OCube.toSet_ne_univ [NeZero N] (Q : OCube N) : Q.toSet ≠ univ := by
  intro h
  have hsub := (subset_closure.trans (closure_subset_closedBall_of_fam (fam_center Q)))
  set y : Sp N := Q.center + fun _ => Q.diam + 1
  have hy := hsub (h ▸ mem_univ y)
  have hd : 0 ≤ Q.diam := mul_nonneg Q.side_pos.le (Real.sqrt_nonneg _)
  rw [mem_closedBall, dist_eq_norm, show y - Q.center = fun _ => Q.diam + 1 by simp [y],
    pi_norm_const, Real.norm_eq_abs, abs_of_pos (by linarith)] at hy
  linarith



theorem le_tsum_of_mem_Veta [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure α] (hαμ : α ≪ μ)
    {Ω : Set (Sp N)} {G : Set (Sp N) → ℝ} (hG0 : G ∅ = 0) (hdom : Dominated μ α Ω G)
    (hsub : Subadditive μ Ω G) {Q : OCube N} (hQ : Q ∈ Bal0 μ Ω) {η : ℝ}
    {F : Set (OCube N)} (hF : F ∈ Veta μ η Q.toSet) :
    G Q.toSet ≤ ∑' P : F, G P.1.toSet := by
  obtain ⟨hFc, hFB, hFnull, -, hFd⟩ := hF
  have : Countable F := hFc.to_subtype
  set P : F → Set (Sp N) := fun i => i.1.toSet with hP_def
  have hPo : ∀ i, IsOpen (P i) := fun i => i.1.isOpen_toSet
  have hPm : ∀ i, MeasurableSet (P i) := fun i => (hPo i).measurableSet
  have hPQ : ∀ i, P i ⊆ Q.toSet := fun i => subset_closure.trans (hFB i.2).1
  have hQΩ : Q.toSet ⊆ Ω := subset_closure.trans hQ.1
  have hPΩ : ∀ i, P i ⊆ Ω := fun i => (hPQ i).trans hQΩ
  have hPd : Pairwise (Disjoint on P) := fun i j hne =>
    (hFd i.2 j.2 (Subtype.coe_injective.ne hne)).mono subset_closure subset_closure
  have hPfr : ∀ i, μ (frontier (P i)) = 0 := fun i => (hFB i.2).2.1
  set a : F → ℝ := fun i => α.real (P i) with ha_def
  have hdomP : ∀ i, |G (P i)| ≤ a i := fun i => hdom _ (hPo i) (hPΩ i) (hPfr i)
  have has : Summable a := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hPd hPm]
    exact measure_ne_top _ _
  have hGs : Summable fun i => G (P i) :=
    Summable.of_norm_bounded has fun i => by rw [Real.norm_eq_abs]; exact hdomP i
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- a finite subfamily `s` with a small tail
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero a).eventually
    (Metric.ball_mem_nhds 0 (half_pos hδ))).exists
  set tail : ℝ := ∑' x : {x // x ∉ s}, a x with htail_def
  have htail : tail < δ / 2 := by
    rw [Real.dist_eq, sub_zero] at hs
    exact (le_abs_self _).trans_lt hs
  set W := ⋃ i ∈ s, P i with hW_def
  have hWo : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => hPo i
  have hWQ : W ⊆ Q.toSet := iUnion₂_subset fun i _ => hPQ i
  have hWfr : μ (frontier W) = 0 :=
    measure_mono_null (frontier_biUnion_finset_subset P hPo s)
      ((measure_biUnion_null_iff s.countable_toSet).2 fun i _ => hPfr i)
  have hPne : ∀ i, (P i).Nonempty := fun i =>
    nonempty_of_measure_ne_zero (hFB i.2).2.2.ne'
  have hW1 : G W ≤ ∑ i ∈ s, G (P i) := le_sum_of_subadditive hG0 hsub P hPo hPne hPΩ hPd s
  have hsplitG := hGs.sum_add_tsum_subtype_compl s
  have htailG : -tail ≤ ∑' x : {x // x ∉ s}, G (P x) := by
    rw [htail_def, ← tsum_neg]
    exact Summable.tsum_le_tsum (fun x => by linarith [(abs_le.1 (hdomP x)).1])
      (has.subtype _).neg (hGs.subtype _)
  -- `α(Q ∖ W) ≤ tail`
  have hαQW : α.real (Q.toSet \ W) ≤ tail := by
    have hnullα : α (Q.toSet \ ⋃ i, P i) = 0 := by
      refine hαμ ?_
      rw [hP_def, ← biUnion_eq_iUnion F fun Q _ => Q.toSet]
      exact hFnull
    have hsubset : Q.toSet \ W ⊆ (⋃ x : {x // x ∉ s}, P x) ∪ (Q.toSet \ ⋃ i, P i) := by
      intro y ⟨hyQ, hyW⟩
      by_cases hy : y ∈ ⋃ i, P i
      · left
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        have his : i ∉ s := fun h => hyW (mem_biUnion h hi)
        exact mem_iUnion.2 ⟨⟨i, his⟩, hi⟩
      · exact Or.inr ⟨hyQ, hy⟩
    have hdisj' : Pairwise (Disjoint on fun x : {x // x ∉ s} => P x) := fun x y hne =>
      hPd (Subtype.coe_injective.ne hne)
    have hU : α.real (⋃ x : {x // x ∉ s}, P x) = tail := by
      rw [measureReal_def, measure_iUnion hdisj' fun x => hPm x,
        ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
      rfl
    calc α.real (Q.toSet \ W)
        ≤ α.real ((⋃ x : {x // x ∉ s}, P x) ∪ (Q.toSet \ ⋃ i, P i)) :=
          measureReal_mono hsubset
      _ ≤ α.real (⋃ x : {x // x ∉ s}, P x) + α.real (Q.toSet \ ⋃ i, P i) :=
          measureReal_union_le _ _
      _ = tail := by rw [hU, measureReal_def, hnullα, ENNReal.toReal_zero, add_zero]
  rcases W.eq_empty_or_nonempty with hWe | hWne
  · -- no cube kept: `G(Q) ≤ α(Q) ≤ tail`
    have hGQ : G Q.toSet ≤ α.real Q.toSet :=
      (abs_le.1 (hdom _ Q.isOpen_toSet hQΩ hQ.2.1)).2
    rw [hWe, sdiff_empty] at hαQW
    rw [hWe, hG0] at hW1
    linarith
  -- the remainder `R = Q ∖ closure W`, nonempty since `ℝᴺ` is connected and `Q` bounded
  set R := Q.toSet \ closure W with hR_def
  have hRo : IsOpen R := Q.isOpen_toSet.sdiff isClosed_closure
  have hRΩ : R ⊆ Ω := sdiff_subset.trans hQΩ
  have hRne : R.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hR
    have hQW : Q.toSet ⊆ closure W := Set.sdiff_eq_empty.1 hR
    have hclW : closure W ⊆ Q.toSet := by
      rw [hW_def, Finset.closure_biUnion]
      exact iUnion₂_subset fun i _ => (hFB i.2).1
    have hclopen : IsClopen Q.toSet :=
      ⟨(subset_antisymm hQW hclW) ▸ isClosed_closure, Q.isOpen_toSet⟩
    rcases isClopen_iff.1 hclopen with h | h
    · obtain ⟨y, hy⟩ := hWne
      exact (h ▸ hWQ hy : y ∈ (∅ : Set (Sp N)))
    · exact Q.toSet_ne_univ h
  have hRfr : μ (frontier R) = 0 :=
    measure_mono_null (frontier_diff_closure_subset _ _)
      (measure_union_null hQ.2.1 hWfr)
  have hGR : G R ≤ α.real R := (abs_le.1 (hdom R hRo hRΩ hRfr)).2
  have hαR : α.real R ≤ tail :=
    (measureReal_mono (sdiff_subset_sdiff_right subset_closure)).trans hαQW
  have hsubQ : G Q.toSet ≤ G W + G R := by
    refine hsub W R Q.toSet hWo hRo Q.isOpen_toSet hWne hRne hQΩ ?_ hWQ sdiff_subset ?_
    · exact Set.disjoint_left.2 fun y hyW hyR => hyR.2 (subset_closure hyW)
    · refine measure_mono_null ?_ hWfr
      intro y ⟨hyQ, hyU⟩
      rw [frontier, hWo.interior_eq]
      refine ⟨by_contra fun h => hyU (Or.inr ⟨hyQ, h⟩), fun h => hyU (Or.inl h)⟩
  linarith


theorem le_Vminus [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure α] (hαμ : α ≪ μ)
    {Ω : Set (Sp N)} {G : Set (Sp N) → ℝ} (hG0 : G ∅ = 0) (hdom : Dominated μ α Ω G)
    (hsub : Subadditive μ Ω G) {Q : OCube N} (hQ : Q ∈ Bal0 μ Ω) :
    ((G Q.toSet : ℝ) : EReal) ≤ Vminus μ (fun P => G P.toSet) Q.toSet :=
  le_iSup₂_of_le (1 : ℝ) one_pos (le_iInf₂ fun _ hF =>
    EReal.coe_le_coe_iff.2 (le_tsum_of_mem_Veta hαμ hG0 hdom hsub hQ hF))


theorem Dominated.bal0 {μ α : Measure (Sp N)} {Ω : Set (Sp N)} {G : Set (Sp N) → ℝ}
    (hdom : Dominated μ α Ω G) : ∀ Q ∈ Bal0 μ Ω, |G Q.toSet| ≤ α.real Q.toSet :=
  fun Q hQ => hdom _ Q.isOpen_toSet (subset_closure.trans hQ.1) hQ.2.1


theorem le_setIntegral_Dlower [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {G : Set (Sp N) → ℝ} (hG0 : G ∅ = 0)
    (hdom : Dominated μ α Ω G) (hsub : Subadditive μ Ω G) {Q : OCube N} (hQ : Q ∈ Bal0 μ Ω) :
    G Q.toSet ≤ ∫ x in Q.toSet, (Dlower μ Ω (fun P => G P.toSet) x).toReal ∂μ := by
  have hM := citedMorseVitali_of_isFiniteMeasure μ Ω
  have h := (le_Vminus hαμ hG0 hdom hsub hQ).trans
    ((vitali_envelope_0 hαμ hΩ hM hdom.bal0).2.2 Q.toSet Q.isOpen_toSet
      (subset_closure.trans hQ.1))
  exact EReal.coe_le_coe_iff.1 h



theorem ae_Dlower_eq_Dupper [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {G : Set (Sp N) → ℝ} (hG0 : G ∅ = 0)
    (hdom : Dominated μ α Ω G) (hsub : Subadditive μ Ω G) :
    ∀ᵐ x ∂μ, x ∈ Ω → Dlower μ Ω (fun P => G P.toSet) x = Dupper μ Ω (fun P => G P.toSet) x ∧
      Dlower μ Ω (fun P => G P.toSet) x =
        (((Dlower μ Ω (fun P => G P.toSet) x).toReal : ℝ) : EReal) := by
  have hM := citedMorseVitali_of_isFiniteMeasure μ Ω
  set G' : OCube N → ℝ := fun P => G P.toSet with hG'_def
  set f : Sp N → ℝ := fun y => (Dlower μ Ω G' y).toReal with hf_def
  have hfi : IntegrableOn f Ω μ := integrableOn_Dlower hαμ hΩ hM hdom.bal0
  have hf'i : Integrable (Ω.indicator f) μ := hfi.integrable_indicator hΩ.measurableSet
  filter_upwards [ae_Dlower_bounds hαμ hΩ hM hdom.bal0, hM.2 _ hf'i,
    ae_exists_admissible μ hΩ] with x hb hL hadm hxΩ
  obtain ⟨-, -, hdx⟩ := EReal.toReal_bounds (hb hxΩ).1 (hb hxΩ).2
  refine ⟨le_antisymm ?_ ?_, hdx.symm⟩
  · -- `D⁻ ≤ D⁺`: the admissible sets are nonempty
    refine iSup_le fun k => le_iInf fun j => ?_
    obtain ⟨Q, hQ, hF, hd⟩ := hadm hxΩ (min (1 / (k + 1)) (1 / (j + 1)))
      (lt_min (by positivity) (by positivity))
    exact (iInf₂_le Q ⟨hQ, hF, hd.trans (min_le_left _ _)⟩).trans
      (le_iSup₂ (f := fun Q (_ : Q ∈ {Q | Q ∈ Bal0 μ Ω ∧ Fam x Q ∧ Q.diam ≤ 1 / (j + 1)}) =>
        ((ratio μ G' Q : ℝ) : EReal)) Q ⟨hQ, hF, hd.trans (min_le_right _ _)⟩)
  · -- `D⁺ ≤ D⁻`: `G(Q)/μ(Q) ≤ ⨍_Q D⁻ → D⁻(x)`
    rw [← hdx]
    refine EReal.le_coe_of_forall_pos fun ε hε => ?_
    obtain ⟨ρ₀, hρ₀, hρ⟩ := hL ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ₀
    refine (iInf_le _ k).trans (iSup₂_le fun Q ⟨hQ, hF, hd⟩ => EReal.coe_le_coe_iff.2 ?_)
    have hQΩ : Q.toSet ⊆ Ω := subset_closure.trans hQ.1
    have hpos : 0 < μ.real Q.toSet := ENNReal.toReal_pos hQ.2.2.ne' (measure_ne_top _ _)
    have hLeb := hρ Q hQ hF (hd.trans hk.le)
    have hind : ∫ y in Q.toSet, Ω.indicator f y ∂μ = ∫ y in Q.toSet, f y ∂μ :=
      setIntegral_congr_fun Q.measurableSet_toSet fun y hy => indicator_of_mem (hQΩ hy) f
    rw [setAverage_eq_div, hind, indicator_of_mem hxΩ, abs_le] at hLeb
    have hGQ := le_setIntegral_Dlower hαμ hΩ hG0 hdom hsub hQ
    have : ratio μ G' Q ≤ (∫ y in Q.toSet, f y ∂μ) / μ.real Q.toSet := by
      rw [ratio, ← measureReal_def]
      exact div_le_div_of_nonneg_right hGQ hpos.le
    simp only [hf_def] at hLeb this ⊢
    linarith [hLeb.2]

















theorem ae_tendsto_centred [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {G : Set (Sp N) → ℝ} (hG0 : G ∅ = 0)
    (hdom : Dominated μ α Ω G) (hsub : Subadditive μ Ω G) :
    ∀ᵐ x ∂μ, x ∈ Ω → Tendsto (fun ρ => G (cube ρ x) / (μ (cube ρ x)).toReal)
      (𝓝[{ρ : ℝ | 0 < ρ ∧ μ (frontier (cube ρ x)) = 0}] 0)
      (𝓝 (Dlower μ Ω (fun P => G P.toSet) x).toReal) := by
  set G' : OCube N → ℝ := fun P => G P.toSet with hG'_def
  filter_upwards [ae_Dlower_eq_Dupper hαμ hΩ hG0 hdom hsub, μ.support_mem_ae]
    with x hx hxs hxΩ
  obtain ⟨hlu, hd⟩ := hx hxΩ
  set d := (Dlower μ Ω G' x).toReal with hd_def
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlo : ((d - ε : ℝ) : EReal) < Dlower μ Ω G' x := by
    rw [hd]; exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hup : Dupper μ Ω G' x < ((d + ε : ℝ) : EReal) := by
    rw [← hlu, hd]; exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 hlo
  obtain ⟨j, hj⟩ := iInf_lt_iff.1 hup
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  set t : ℝ := min r (min (1 / ((k : ℝ) + 1)) (1 / ((j : ℝ) + 1)) / √N) with ht_def
  have ht : 0 < t := lt_min hr (div_pos (lt_min (by positivity) (by positivity)) hN)
  refine ⟨t, ht, fun {ρ} hρs hdist => ?_⟩
  obtain ⟨hρ, hfr⟩ := hρs
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ] at hdist
  set Q := axisCube x hρ
  have hdiam : Q.diam ≤ min (1 / ((k : ℝ) + 1)) (1 / ((j : ℝ) + 1)) := by
    rw [axisCube_diam]
    have : ρ ≤ min (1 / ((k : ℝ) + 1)) (1 / ((j : ℝ) + 1)) / √N := hdist.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hN] at this
  have hQ : Q ∈ Bal0 μ Ω := by
    refine ⟨?_, ?_, ?_⟩
    · rw [axisCube_toSet, cube_eq_ball hρ]
      refine (closure_ball_subset_closedBall).trans ((closedBall_subset_ball ?_).trans hball)
      linarith [min_le_left r (min (1 / ((k : ℝ) + 1)) (1 / ((j : ℝ) + 1)) / √N)]
    · rw [axisCube_toSet]; exact hfr
    · rw [axisCube_toSet]
      refine (Measure.mem_support_iff_forall x).1 hxs _ ((isOpen_cube ρ x).mem_nhds ?_)
      rw [cube_eq_ball hρ]
      exact mem_ball_self (by linarith)
  have hF := fam_axisCube x hρ
  have h1 : DlowerRho μ Ω G' (1 / (k + 1)) x ≤ ((ratio μ G' Q : ℝ) : EReal) :=
    iInf₂_le Q ⟨hQ, hF, hdiam.trans (min_le_left _ _)⟩
  have h2 : ((ratio μ G' Q : ℝ) : EReal) ≤ DupperRho μ Ω G' (1 / (j + 1)) x :=
    le_iSup₂ (f := fun Q (_ : Q ∈ {Q | Q ∈ Bal0 μ Ω ∧ Fam x Q ∧ Q.diam ≤ 1 / (j + 1)}) =>
      ((ratio μ G' Q : ℝ) : EReal)) Q ⟨hQ, hF, hdiam.trans (min_le_right _ _)⟩
  have hlo' : d - ε < ratio μ G' Q := EReal.coe_lt_coe_iff.1 (hk.trans_le h1)
  have hup' : ratio μ G' Q < d + ε := EReal.coe_lt_coe_iff.1 (h2.trans_lt hj)
  have hrat : ratio μ G' Q = G (cube ρ x) / (μ (cube ρ x)).toReal := by
    simp only [ratio, hG'_def, Q, axisCube_toSet]
  rw [Real.dist_eq, ← hrat, abs_lt]
  constructor <;> linarith










theorem vitali_envelope_1 [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {G : Set (Sp N) → ℝ} (hG0 : G ∅ = 0)
    (hdom : Dominated μ α Ω G) (hsub : Subadditive μ Ω G) :
    (∀ᵐ x ∂μ.restrict Ω, Dlower μ Ω (fun P => G P.toSet) x = Dupper μ Ω (fun P => G P.toSet) x ∧
      Dlower μ Ω (fun P => G P.toSet) x ≠ ⊥ ∧ Dlower μ Ω (fun P => G P.toSet) x ≠ ⊤) ∧
    IntegrableOn (fun x => (Dlower μ Ω (fun P => G P.toSet) x).toReal) Ω μ ∧
    (∀ Q ∈ Bal0 μ Ω, G Q.toSet ≤ ∫ x in Q.toSet, (Dlower μ Ω (fun P => G P.toSet) x).toReal ∂μ) ∧
    (∀ᵐ x ∂μ.restrict Ω, Tendsto (fun ρ => G (cube ρ x) / (μ (cube ρ x)).toReal)
      (𝓝[{ρ : ℝ | 0 < ρ ∧ μ (frontier (cube ρ x)) = 0}] 0)
      (𝓝 (Dlower μ Ω (fun P => G P.toSet) x).toReal)) ∧
    ∀ O : Set (Sp N), IsOpen O → O ⊆ Ω →
      Vminus μ (fun P => G P.toSet) O ≤
        ((∫ x in O, (Dlower μ Ω (fun P => G P.toSet) x).toReal ∂μ : ℝ) : EReal) := by
  have h0 := vitali_envelope_0 hαμ hΩ (citedMorseVitali_of_isFiniteMeasure μ Ω) hdom.bal0
  refine ⟨?_, h0.2.1, fun Q hQ => le_setIntegral_Dlower hαμ hΩ hG0 hdom hsub hQ, ?_, h0.2.2⟩
  · filter_upwards [ae_restrict_of_ae (ae_Dlower_eq_Dupper hαμ hΩ hG0 hdom hsub), h0.1,
      ae_restrict_mem hΩ.measurableSet] with x hx hfin hxΩ
    exact ⟨(hx hxΩ).1, hfin⟩
  · filter_upwards [ae_restrict_of_ae (ae_tendsto_centred hαμ hΩ hG0 hdom hsub),
      ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact hx hxΩ













end Soboxmeasures


end BenBelgacemBennequin
