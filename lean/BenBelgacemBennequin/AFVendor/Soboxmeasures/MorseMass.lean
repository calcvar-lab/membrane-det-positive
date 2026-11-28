import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MorseColouring

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/


















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}






theorem exists_morse_mass_fraction [NeZero N] :
    ∃ M : ℕ, ∀ (μ : Measure (Sp N)) [IsFiniteMeasure μ] (A : Set (Sp N))
      (K : Sp N → Set (OCube N)),
      (∀ a ∈ A, ∃ Q ∈ K a, Fam a Q ∧ Q.side ≤ 1) →
      ∃ P : Finset (Sp N × OCube N),
        (∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ K p.1 ∧ Fam p.1 p.2) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (closure p.2.toSet) (closure q.2.toSet)) ∧
        μ (A \ ⋃ p ∈ P, closure p.2.toSet) ≤ (1 - (2 * ((M : ℝ≥0∞) + 1))⁻¹) * μ A := by
  classical
  obtain ⟨M, hM⟩ := exists_morse_colouring (N := N)
  refine ⟨M, fun μ _ A K hK => ?_⟩
  by_cases hA0 : μ A = 0
  · refine ⟨∅, by simp, by simp, ?_⟩
    exact (measure_mono_null Set.sdiff_subset hA0).trans_le zero_le
  obtain ⟨a₀, ha₀⟩ := nonempty_of_measure_ne_zero hA0
  obtain ⟨Q₀, -⟩ := hK a₀ ha₀
  have : Nonempty (OCube N) := ⟨Q₀⟩
  choose! Qa hQaK hQaF hQaS using hK
  obtain ⟨T, layer, hTA, hTc, hcov, hpair, hlayer⟩ :=
    exists_morse_layer_selection (A := A) Qa hQaF (S := 1) hQaS
  have hTne : T.Nonempty := by
    obtain ⟨a, haT, -⟩ := mem_iUnion₂.1 (hcov ha₀)
    exact ⟨a, haT⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  -- finitely many cubes carry half of the mass of `A`
  set U := Set.accumulate (fun i => (Qa (f i)).toSet) with hUdef
  have hAU : A ⊆ ⋃ n, U n := by
    rw [hUdef, Set.iUnion_accumulate]
    intro x hx
    obtain ⟨a, haT, hxa⟩ := mem_iUnion₂.1 (hcov hx)
    rw [hf] at haT
    obtain ⟨i, rfl⟩ := haT
    exact mem_iUnion.2 ⟨i, hxa⟩
  have htend := tendsto_measure_inter_of_monotone μ A U Set.monotone_accumulate hAU
  have hlt : μ A / 2 < μ A := ENNReal.half_lt_self hA0 (measure_ne_top μ A)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 htend).1 _ hlt).exists
  set G : Finset (Sp N) := (Finset.range (n + 1)).image f with hGdef
  have hGT : ∀ a ∈ G, a ∈ T := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [hf]
    exact mem_range_self i
  have hUG : U n ⊆ ⋃ a ∈ G, closure (Qa a).toSet := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_accumulate.1 hx
    exact mem_iUnion₂.2 ⟨f i, Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi),
      rfl⟩, subset_closure hxi⟩
  -- colouring
  obtain ⟨c, hc⟩ := hM Qa layer G (fun a ha => hQaF a (hTA (hGT a ha)))
    (fun a ha b hb => hpair a (hGT a ha) b (hGT b hb))
    (fun a ha b hb => hlayer a (hGT a ha) b (hGT b hb))
  set C : Fin (M + 1) → Set (Sp N) := fun k =>
    ⋃ a ∈ G.filter (fun a => c a = k), closure (Qa a).toSet with hCdef
  have hGC : (⋃ a ∈ G, closure (Qa a).toSet) ⊆ ⋃ k, C k := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨c a, mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩, hxa⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun k => μ (A ∩ C k)) Finset.univ_nonempty
  have hmass : μ A ≤ 2 * ((M : ℝ≥0∞) + 1) * μ (A ∩ C k) := by
    have h1 : μ A ≤ 2 * μ (A ∩ U n) := by
      calc μ A = μ A / 2 + μ A / 2 := (ENNReal.add_halves _).symm
        _ ≤ μ (A ∩ U n) + μ (A ∩ U n) := add_le_add hn.le hn.le
        _ = 2 * μ (A ∩ U n) := (two_mul _).symm
    have h2 : μ (A ∩ U n) ≤ ((M : ℝ≥0∞) + 1) * μ (A ∩ C k) := by
      calc μ (A ∩ U n) ≤ μ (⋃ j, A ∩ C j) := by
            rw [← inter_iUnion]
            exact measure_mono (inter_subset_inter_right _ (hUG.trans hGC))
        _ ≤ ∑ j, μ (A ∩ C j) := measure_iUnion_fintype_le μ _
        _ ≤ ∑ _j : Fin (M + 1), μ (A ∩ C k) := Finset.sum_le_sum fun j _ => hk j (Finset.mem_univ j)
        _ = ((M : ℝ≥0∞) + 1) * μ (A ∩ C k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    calc μ A ≤ 2 * μ (A ∩ U n) := h1
      _ ≤ 2 * (((M : ℝ≥0∞) + 1) * μ (A ∩ C k)) := by gcongr
      _ = 2 * ((M : ℝ≥0∞) + 1) * μ (A ∩ C k) := (mul_assoc _ _ _).symm
  -- the selected colour
  set P : Finset (Sp N × OCube N) := (G.filter (fun a => c a = k)).image (fun a => (a, Qa a))
    with hPdef
  have hPC : (⋃ p ∈ P, closure p.2.toSet) = C k := by
    rw [hPdef, Finset.set_biUnion_finset_image]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    have haA := hTA (hGT a (Finset.mem_filter.1 ha).1)
    exact ⟨haA, hQaK a haA, hQaF a haA⟩
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
    have hab : a ≠ b := fun h => hpq (by rw [h])
    exact hc a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
      ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  · rw [hPC]
    have hCm : MeasurableSet (C k) :=
      Finset.measurableSet_biUnion _ fun a _ => isClosed_closure.measurableSet
    have hsplit := measure_inter_add_sdiff (μ := μ) A hCm
    set q : ℝ≥0∞ := (2 * ((M : ℝ≥0∞) + 1))⁻¹ with hqdef
    have hq0 : 2 * ((M : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have hqt : 2 * ((M : ℝ≥0∞) + 1) ≠ ∞ := by
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top M,
        ENNReal.one_ne_top⟩)
    have hqA : q * μ A ≤ μ (A ∩ C k) := (ENNReal.inv_mul_le_iff hq0 hqt).2 hmass
    have hqAt : q * μ A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hq0) (measure_ne_top μ A)
    rw [ENNReal.sub_mul (fun _ _ => measure_ne_top μ A), one_mul]
    refine ENNReal.le_sub_of_add_le_left hqAt ?_
    calc q * μ A + μ (A \ C k) ≤ μ (A ∩ C k) + μ (A \ C k) := by gcongr
      _ = μ A := hsplit

end Soboxmeasures


end BenBelgacemBennequin
