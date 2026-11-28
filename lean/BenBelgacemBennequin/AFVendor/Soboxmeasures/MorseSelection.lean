import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MorseCovering

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}

theorem mem_toSet_of_fam {x : Sp N} {Q : OCube N} (hF : Fam x Q) : x ∈ Q.toSet := fun i =>
  lt_of_lt_of_le (hF i) (by linarith [Q.side_pos])

theorem one_lt_morseTau [NeZero N] : 1 < morseTau N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold morseTau
  have : 0 < 1 / (16 * (N : ℝ)) := by positivity
  linarith



theorem exists_maximal_pairwise_subset {α : Type*} (X : Set α) (r : α → α → Prop) :
    ∃ T ⊆ X, T.Pairwise r ∧ ∀ a ∈ X, a ∉ T → ∃ b ∈ T, ¬ (r a b ∧ r b a) := by
  obtain ⟨T, hT⟩ := zorn_subset {T | T ⊆ X ∧ T.Pairwise r} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    exact (pairwise_sUnion hchain.directedOn).2 fun s hs => (hc hs).2)
  refine ⟨T, hT.prop.1, hT.prop.2, fun a ha haT => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert a T ∈ {T | T ⊆ X ∧ T.Pairwise r} := by
    refine ⟨insert_subset ha hT.prop.1, (pairwise_insert).2 ⟨hT.prop.2, ?_⟩⟩
    intro b hb _
    exact hcon b hb
  exact haT (hT.eq_of_subset hins (subset_insert a T) ▸ mem_insert a T)

open Classical in


noncomputable def morseLayer (τ S s : ℝ) : ℕ :=
  if h : ∃ k : ℕ, S / τ ^ (k + 1) < s then Nat.find h else 0

theorem morseLayer_spec {τ S s : ℝ} (hτ : 1 < τ) (hs : 0 < s) :
    S / τ ^ (morseLayer τ S s + 1) < s := by
  have hex : ∃ k : ℕ, S / τ ^ (k + 1) < s := by
    rcases le_or_gt S 0 with hS | hS
    · exact ⟨0, lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hS (by positivity)) hs⟩
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hs hS) (inv_lt_one_of_one_lt₀ hτ)
      refine ⟨n, ?_⟩
      have hτ0 : 0 < τ := by linarith
      calc S / τ ^ (n + 1) ≤ S / τ ^ n :=
            div_le_div_of_nonneg_left hS.le (by positivity)
              (pow_le_pow_right₀ hτ.le (Nat.le_succ n))
        _ = S * τ⁻¹ ^ n := by rw [inv_pow, div_eq_mul_inv]
        _ < S * (s / S) := by gcongr
        _ = s := by field_simp
  unfold morseLayer
  rw [dif_pos hex]
  exact Nat.find_spec hex

theorem le_morseLayer_spec {τ S s : ℝ} (hsS : s ≤ S) :
    s ≤ S / τ ^ morseLayer τ S s := by
  classical
  unfold morseLayer
  split_ifs with hex
  · rcases h : Nat.find hex with _ | k
    · simpa using hsS
    · have := Nat.find_min hex (show k < Nat.find hex by omega)
      rw [not_lt] at this
      exact this
  · simpa using hsS


theorem side_le_of_morseLayer_le {τ S s t : ℝ} (hτ : 1 < τ) (hs : 0 < s) (ht : 0 < t)
    (hsS : s ≤ S) (hle : morseLayer τ S t ≤ morseLayer τ S s) : s ≤ τ * t := by
  have hτ0 : 0 < τ := by linarith
  have h1 := le_morseLayer_spec (τ := τ) hsS
  have h2 := morseLayer_spec (S := S) hτ ht
  have hS : 0 < S := lt_of_lt_of_le hs hsS
  calc s ≤ S / τ ^ morseLayer τ S s := h1
    _ ≤ S / τ ^ morseLayer τ S t := by
        gcongr
        exact hτ.le
    _ = τ * (S / τ ^ (morseLayer τ S t + 1)) := by
        rw [pow_succ]; field_simp
    _ ≤ τ * t := by gcongr


noncomputable def mLayer (Qa : Sp N → OCube N) (S : ℝ) (a : Sp N) : ℕ :=
  morseLayer (morseTau N) S (Qa a).side


def morseRel (Qa : Sp N → OCube N) (a b : Sp N) : Prop :=
  ¬ (a ∈ (Qa b).toSet ∧ b ∈ (Qa a).toSet)


def morseAvail (A : Set (Sp N)) (Qa : Sp N → OCube N) (S : ℝ) (k : ℕ) (U : Set (Sp N)) :
    Set (Sp N) :=
  {a | a ∈ A ∧ mLayer Qa S a = k ∧ ∀ b ∈ U, a ∉ (Qa b).toSet}


noncomputable def morseSel (A : Set (Sp N)) (Qa : Sp N → OCube N) (S : ℝ) (k : ℕ)
    (U : Set (Sp N)) : Set (Sp N) :=
  Classical.choose (exists_maximal_pairwise_subset (morseAvail A Qa S k U) (morseRel Qa))

theorem morseSel_spec (A : Set (Sp N)) (Qa : Sp N → OCube N) (S : ℝ) (k : ℕ)
    (U : Set (Sp N)) :
    morseSel A Qa S k U ⊆ morseAvail A Qa S k U ∧ (morseSel A Qa S k U).Pairwise (morseRel Qa) ∧
      ∀ a ∈ morseAvail A Qa S k U, a ∉ morseSel A Qa S k U →
        ∃ b ∈ morseSel A Qa S k U, ¬ (morseRel Qa a b ∧ morseRel Qa b a) :=
  Classical.choose_spec (exists_maximal_pairwise_subset (morseAvail A Qa S k U) (morseRel Qa))


noncomputable def morseCum (A : Set (Sp N)) (Qa : Sp N → OCube N) (S : ℝ) : ℕ → Set (Sp N)
  | 0 => ∅
  | k + 1 => morseCum A Qa S k ∪ morseSel A Qa S k (morseCum A Qa S k)

theorem mem_morseCum (A : Set (Sp N)) (Qa : Sp N → OCube N) (S : ℝ) (k : ℕ) (a : Sp N) :
    a ∈ morseCum A Qa S k ↔ ∃ j < k, a ∈ morseSel A Qa S j (morseCum A Qa S j) := by
  induction k with
  | zero => simp [morseCum]
  | succ k ih =>
    simp only [morseCum, mem_union, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr h





theorem exists_morse_layer_selection [NeZero N] {A : Set (Sp N)} (Qa : Sp N → OCube N)
    (hF : ∀ a ∈ A, Fam a (Qa a)) {S : ℝ} (hS : ∀ a ∈ A, (Qa a).side ≤ S) :
    ∃ (T : Set (Sp N)) (layer : Sp N → ℕ), T ⊆ A ∧ T.Countable ∧
      A ⊆ ⋃ a ∈ T, (Qa a).toSet ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        (b ∉ (Qa a).toSet ∧ (Qa b).side ≤ morseTau N * (Qa a).side) ∨
        (a ∉ (Qa b).toSet ∧ (Qa a).side ≤ morseTau N * (Qa b).side)) ∧
      (∀ a ∈ T, ∀ b ∈ T, layer b ≤ layer a → (Qa a).side ≤ morseTau N * (Qa b).side) := by
  classical
  have hτ : 1 < morseTau N := one_lt_morseTau
  set cum := morseCum A Qa S with hcumdef
  set sel : ℕ → Set (Sp N) := fun k => morseSel A Qa S k (cum k) with hseldef
  have hspec := fun k => morseSel_spec A Qa S k (cum k)
  have hsel : ∀ k, ∀ a ∈ sel k, a ∈ A ∧ mLayer Qa S a = k ∧ ∀ b ∈ cum k, a ∉ (Qa b).toSet :=
    fun k a ha => (hspec k).1 ha
  have hcum : ∀ j k, j < k → sel j ⊆ cum k := fun j k hjk a ha =>
    (mem_morseCum A Qa S k a).2 ⟨j, hjk, ha⟩
  set T : Set (Sp N) := ⋃ k, sel k with hTdef
  have hTA : T ⊆ A := by
    intro a ha
    obtain ⟨k, hk⟩ := mem_iUnion.1 ha
    exact (hsel k a hk).1
  have hsize : ∀ a ∈ T, ∀ b ∈ T, mLayer Qa S b ≤ mLayer Qa S a →
      (Qa a).side ≤ morseTau N * (Qa b).side := fun a ha b _ hle =>
    side_le_of_morseLayer_le hτ (Qa a).side_pos (Qa b).side_pos (hS a (hTA ha)) hle
  refine ⟨T, mLayer Qa S, hTA, ?_, ?_, ?_, hsize⟩
  · -- countability: each layer is separated
    refine countable_iUnion fun k => ?_
    by_cases hS0 : 0 < S
    · set σ := √(N : ℝ)
      have hσ : 0 < σ := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
      set δ := S / morseTau N ^ (k + 1) / (4 * σ)
      have hδ : 0 < δ := by
        have : 0 < morseTau N := by linarith
        positivity
      have hlow : ∀ a ∈ sel k, δ < (Qa a).side / (4 * σ) := by
        intro a ha
        have h := morseLayer_spec (S := S) hτ (Qa a).side_pos
        change S / morseTau N ^ (mLayer Qa S a + 1) < _ at h
        rw [(hsel k a ha).2.1] at h
        exact div_lt_div_of_pos_right h (by positivity)
      have hsep : ∀ a ∈ sel k, ∀ b ∈ sel k, a ≠ b → δ < dist a b := by
        intro a ha b hb hab
        have hr := (hspec k).2.1 ha hb hab
        by_cases hba : b ∈ (Qa a).toSet
        · have hab' : a ∉ (Qa b).toSet := fun h => hr ⟨h, hba⟩
          exact (hlow b hb).trans (dist_gt_of_not_mem_of_fam (hF b (hTA (mem_iUnion.2 ⟨k, hb⟩)))
            hab')
        · rw [dist_comm]
          exact (hlow a ha).trans (dist_gt_of_not_mem_of_fam (hF a (hTA (mem_iUnion.2 ⟨k, ha⟩)))
            hba)
      refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun a => ball a (δ / 2)) ?_
        (fun _ _ => isOpen_ball) (fun a _ => nonempty_ball.2 (by positivity))
      intro a ha b hb hab
      exact Metric.ball_disjoint_ball (by linarith [hsep a ha b hb hab])
    · convert countable_empty
      refine eq_empty_of_forall_notMem fun a ha => hS0 ?_
      have h := hsel k a ha
      exact lt_of_lt_of_le (Qa a).side_pos (hS a h.1)
  · -- covering
    intro a ha
    set k := mLayer Qa S a
    by_cases hcov : ∃ b ∈ cum k, a ∈ (Qa b).toSet
    · obtain ⟨b, hb, hab⟩ := hcov
      obtain ⟨j, -, hj⟩ := (mem_morseCum A Qa S k b).1 hb
      exact mem_iUnion₂.2 ⟨b, mem_iUnion.2 ⟨j, hj⟩, hab⟩
    · push Not at hcov
      have havail : a ∈ morseAvail A Qa S k (cum k) := ⟨ha, rfl, hcov⟩
      by_cases has : a ∈ sel k
      · exact mem_iUnion₂.2 ⟨a, mem_iUnion.2 ⟨k, has⟩, mem_toSet_of_fam (hF a ha)⟩
      · obtain ⟨b, hb, hnr⟩ := (hspec k).2.2 a havail has
        have hab : a ∈ (Qa b).toSet := by
          by_contra h
          exact hnr ⟨fun h' => h h'.1, fun h' => h h'.2⟩
        exact mem_iUnion₂.2 ⟨b, mem_iUnion.2 ⟨k, hb⟩, hab⟩
  · -- greedy position
    intro a ha b hb hab
    obtain ⟨ka, hka⟩ := mem_iUnion.1 ha
    obtain ⟨kb, hkb⟩ := mem_iUnion.1 hb
    have hla := (hsel ka a hka).2.1
    have hlb := (hsel kb b hkb).2.1
    rcases lt_trichotomy ka kb with h | rfl | h
    · left
      exact ⟨(hsel kb b hkb).2.2 a (hcum ka kb h hka), hsize b hb a ha (by omega)⟩
    · have hr := (hspec ka).2.1 hka hkb hab
      by_cases hba : b ∈ (Qa a).toSet
      · right
        exact ⟨fun h => hr ⟨h, hba⟩, hsize a ha b hb (by omega)⟩
      · left
        exact ⟨hba, hsize b hb a ha (by omega)⟩
    · right
      exact ⟨(hsel ka a hka).2.2 b (hcum kb ka h hkb), hsize a ha b hb (by omega)⟩

end Soboxmeasures


end BenBelgacemBennequin
