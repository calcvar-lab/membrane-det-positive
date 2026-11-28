import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MorseMass

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}



theorem side_le_of_closure_subset_closedBall [NeZero N] {a : Sp N} {Q : OCube N} (hF : Fam a Q)
    {ε : ℝ} (h : closure Q.toSet ⊆ closedBall a ε) : Q.side ≤ 4 * √(N : ℝ) * ε := by
  have hσ : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  set r := Q.side / (4 * √(N : ℝ)) with hr
  have hr0 : 0 ≤ r := by have := Q.side_pos; positivity
  obtain ⟨v, hv⟩ := exists_norm_eq (Sp N) hr0
  have hm : a + v ∈ closedBall a ε := by
    refine h (subset_closure (closedBall_subset_toSet_of_fam hF ?_))
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv]
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv, hr, div_le_iff₀ (by positivity)] at hm
  linarith





theorem exists_morse_disjoint_covering_ae [NeZero N] (μ : Measure (Sp N)) [IsFiniteMeasure μ]
    (A : Set (Sp N)) (K : Sp N → Set (OCube N))
    (hK : ∀ a ∈ A, ∀ ε > 0, ∃ Q ∈ K a, Fam a Q ∧ closure Q.toSet ⊆ closedBall a ε) :
    ∃ t : Set (Sp N × OCube N), t.Countable ∧
      (∀ p ∈ t, p.1 ∈ A ∧ p.2 ∈ K p.1 ∧ Fam p.1 p.2) ∧
      t.PairwiseDisjoint (fun p => closure p.2.toSet) ∧
      μ (A \ ⋃ p ∈ t, closure p.2.toSet) = 0 := by
  classical
  obtain ⟨M, hM⟩ := exists_morse_mass_fraction (N := N)
  set c : ℝ≥0∞ := 1 - (2 * ((M : ℝ≥0∞) + 1))⁻¹ with hcdef
  have hσ : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  -- union of the closures of a finite family
  let Fu : Finset (Sp N × OCube N) → Set (Sp N) := fun P => ⋃ p ∈ P, closure p.2.toSet
  have hFu_closed : ∀ P, IsClosed (Fu P) := fun P =>
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hFu_union : ∀ P P', Fu (P ∪ P') = Fu P ∪ Fu P' := fun P P' => by
    simp only [Fu, Finset.set_biUnion_union]
  -- one step
  have hstep : ∀ P : Finset (Sp N × OCube N), ∃ P' : Finset (Sp N × OCube N),
      (∀ p ∈ P', p.1 ∈ A \ Fu P ∧ (p.2 ∈ K p.1 ∧ Disjoint (closure p.2.toSet) (Fu P)) ∧
        Fam p.1 p.2) ∧
      (∀ p ∈ P', ∀ q ∈ P', p ≠ q → Disjoint (closure p.2.toSet) (closure q.2.toSet)) ∧
      μ ((A \ Fu P) \ Fu P') ≤ c * μ (A \ Fu P) := by
    intro P
    refine hM μ (A \ Fu P) (fun a => {Q | Q ∈ K a ∧ Disjoint (closure Q.toSet) (Fu P)}) ?_
    intro a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hFu_closed P).isOpen_compl a ha.2
    set δ := min (ε / 2) (1 / (4 * √(N : ℝ))) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨Q, hQK, hQF, hQsub⟩ := hK a ha.1 δ hδ0
    refine ⟨Q, ⟨hQK, ?_⟩, hQF, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx hxF
      have hxb : x ∈ ball a ε := by
        have := hQsub hx
        rw [mem_closedBall] at this
        rw [mem_ball]
        linarith [min_le_left (ε / 2) (1 / (4 * √(N : ℝ)))]
      exact hball hxb hxF
    · have h1 := side_le_of_closure_subset_closedBall hQF hQsub
      have h2 : 4 * √(N : ℝ) * δ ≤ 4 * √(N : ℝ) * (1 / (4 * √(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      rw [mul_one_div_cancel (by positivity)] at h2
      linarith
  choose step hstepA hstepD hstepμ using hstep
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : ℕ → Finset (Sp N × OCube N),
      seq 0 = ∅ ∧ ∀ n, seq (n + 1) = seq n ∪ step (seq n) :=
    ⟨fun n => Nat.rec ∅ (fun _ P => P ∪ step P) n, rfl, fun _ => rfl⟩
  have hmono : Monotone seq := monotone_nat_of_le_succ fun n => by
    rw [hseqS]; exact Finset.subset_union_left
  -- invariants
  have hinvA : ∀ n, ∀ p ∈ seq n, p.1 ∈ A ∧ p.2 ∈ K p.1 ∧ Fam p.1 p.2 := by
    intro n
    induction n with
    | zero => simp [hseq0]
    | succ n ih =>
      intro p hp
      rw [hseqS, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact ih p hp
      · obtain ⟨h1, h2, h3⟩ := hstepA _ p hp
        exact ⟨h1.1, h2.1, h3⟩
  have hinvD : ∀ n, ∀ p ∈ seq n, ∀ q ∈ seq n, p ≠ q →
      Disjoint (closure p.2.toSet) (closure q.2.toSet) := by
    intro n
    induction n with
    | zero => simp [hseq0]
    | succ n ih =>
      have hsub : ∀ p ∈ seq n, closure p.2.toSet ⊆ Fu (seq n) := fun p hp =>
        subset_biUnion_of_mem (u := fun p : Sp N × OCube N => closure p.2.toSet) hp
      intro p hp q hq hpq
      rw [hseqS, Finset.mem_union] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact ih p hp q hq hpq
      · exact ((hstepA _ q hq).2.1.2.mono_right (hsub p hp)).symm
      · exact (hstepA _ p hp).2.1.2.mono_right (hsub q hq)
      · exact hstepD _ p hp q hq hpq
  have hinvμ : ∀ n, μ (A \ Fu (seq n)) ≤ c ^ n * μ A := by
    intro n
    induction n with
    | zero => simp [hseq0, Fu]
    | succ n ih =>
      rw [hseqS, hFu_union, ← Set.sdiff_sdiff, pow_succ, mul_comm (c ^ n) c, mul_assoc]
      exact (hstepμ _).trans (by gcongr)
  -- the countable family
  have hcount : (⋃ n, (seq n : Set (Sp N × OCube N))).Countable := by
    refine Set.countable_iUnion fun n => ?_
    exact (seq n).finite_toSet.countable
  refine ⟨⋃ n, (seq n : Set (Sp N × OCube N)), hcount, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.1 hp
    exact hinvA n p hn
  · intro p hp q hq hpq
    obtain ⟨m, hm⟩ := mem_iUnion.1 hp
    obtain ⟨n, hn⟩ := mem_iUnion.1 hq
    exact hinvD (max m n) p (hmono (le_max_left m n) hm) q (hmono (le_max_right m n) hn) hpq
  · have hc : c < 1 := by
      have hq0 : 2 * ((M : ℝ≥0∞) + 1) ≠ ∞ :=
        ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top M,
          ENNReal.one_ne_top⟩)
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_ne_zero.2 hq0)
    have htend : Tendsto (fun n => c ^ n * μ A) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
        (Or.inr (measure_ne_top μ A))
    refine le_antisymm (ge_of_tendsto' htend fun n => ?_) zero_le
    refine (measure_mono ?_).trans (hinvμ n)
    refine Set.sdiff_subset_sdiff_right ?_
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨p, mem_iUnion.2 ⟨n, hp⟩, hxp⟩





theorem morse_vitali_covering [NeZero N] (μ : Measure (Sp N)) [IsFiniteMeasure μ]
    (A : Set (Sp N)) (K : Set (OCube N))
    (hK : ∀ x ∈ A, ∀ η > (0 : ℝ), ∃ Q ∈ K, Fam x Q ∧ Q.diam < η) :
    ∃ F ⊆ K, F.Countable ∧ F.PairwiseDisjoint (fun Q => closure Q.toSet) ∧
      μ (A \ ⋃ Q ∈ F, closure Q.toSet) = 0 := by
  obtain ⟨t, htc, htA, htD, hnull⟩ := exists_morse_disjoint_covering_ae μ A (fun _ => K)
    (fun a ha ε hε => by
      obtain ⟨Q, hQ, hF, hd⟩ := hK a ha ε hε
      exact ⟨Q, hQ, hF, (closure_subset_closedBall_of_fam hF).trans
        (closedBall_subset_closedBall hd.le)⟩)
  refine ⟨Prod.snd '' t, ?_, htc.image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (htA p hp).2.1
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact htD hp hq fun h => hpq (h ▸ rfl)
  · rw [biUnion_image]
    exact hnull

end Soboxmeasures


end BenBelgacemBennequin
