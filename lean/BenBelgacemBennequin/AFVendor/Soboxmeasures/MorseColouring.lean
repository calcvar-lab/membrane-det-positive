import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MorseSelection

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}






theorem exists_morse_colouring [NeZero N] :
    ∃ M : ℕ, ∀ (Qa : Sp N → OCube N) (layer : Sp N → ℕ) (G : Finset (Sp N)),
      (∀ a ∈ G, Fam a (Qa a)) →
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b →
        (b ∉ (Qa a).toSet ∧ (Qa b).side ≤ morseTau N * (Qa a).side) ∨
        (a ∉ (Qa b).toSet ∧ (Qa a).side ≤ morseTau N * (Qa b).side)) →
      (∀ a ∈ G, ∀ b ∈ G, layer b ≤ layer a → (Qa a).side ≤ morseTau N * (Qa b).side) →
      ∃ c : Sp N → Fin (M + 1), ∀ a ∈ G, ∀ b ∈ G, a ≠ b → c a = c b →
        Disjoint (closure (Qa a).toSet) (closure (Qa b).toSet) := by
  classical
  obtain ⟨M, hM⟩ := exists_morse_neighbor_bound (N := N)
  refine ⟨M, fun Qa layer G => ?_⟩
  induction G using Finset.strongInduction with
  | H G ih =>
  intro hF hpair hlayer
  rcases G.eq_empty_or_nonempty with rfl | hG
  · exact ⟨fun _ => 0, by simp⟩
  obtain ⟨a, haG, hamax⟩ := G.exists_max_image layer hG
  set G' := G.erase a with hG'
  have hsub : G' ⊆ G := G.erase_subset a
  obtain ⟨c', hc'⟩ := ih G' (G.erase_ssubset haG) (fun b hb => hF b (hsub hb))
    (fun b hb d hd => hpair b (hsub hb) d (hsub hd))
    (fun b hb d hd => hlayer b (hsub hb) d (hsub hd))
  -- remaining neighbours of `a`
  set F := G'.filter (fun b => (closure (Qa b).toSet ∩ closure (Qa a).toSet).Nonempty) with hFdef
  have hFsub : F ⊆ G' := Finset.filter_subset _ _
  have hFcard : F.card ≤ M := by
    refine hM F a (Qa a) id Qa (hF a haG) (fun b hb => hF b (hsub (hFsub hb))) ?_ ?_ ?_
    · intro b hb
      exact hlayer a haG b (hsub (hFsub hb)) (hamax b (hsub (hFsub hb)))
    · intro b hb
      exact (Finset.mem_filter.1 hb).2
    · intro b hb d hd hbd
      exact hpair b (hsub (hFsub hb)) d (hsub (hFsub hd)) hbd
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := F.image c') (t := (Finset.univ : Finset (Fin (M + 1)))) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans hFcard))
  have hdisj : ∀ b ∈ G', c' b = k →
      Disjoint (closure (Qa a).toSet) (closure (Qa b).toSet) := by
    intro b hb hbk
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty, Set.inter_comm]
    intro hne
    exact hk (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hne⟩, hbk⟩)
  refine ⟨Function.update c' a k, ?_⟩
  intro b hb d hd hbd hc
  by_cases hba : b = a
  · subst hba
    have hdG' : d ∈ G' := Finset.mem_erase.2 ⟨Ne.symm hbd, hd⟩
    rw [Function.update_self, Function.update_of_ne (Ne.symm hbd)] at hc
    exact hdisj d hdG' hc.symm
  · by_cases hda : d = a
    · subst hda
      have hbG' : b ∈ G' := Finset.mem_erase.2 ⟨hbd, hb⟩
      rw [Function.update_self, Function.update_of_ne hbd] at hc
      exact (hdisj b hbG' hc).symm
    · rw [Function.update_of_ne hba, Function.update_of_ne hda] at hc
      exact hc' b (Finset.mem_erase.2 ⟨hba, hb⟩) d (Finset.mem_erase.2 ⟨hda, hd⟩) hbd hc

end Soboxmeasures


end BenBelgacemBennequin
