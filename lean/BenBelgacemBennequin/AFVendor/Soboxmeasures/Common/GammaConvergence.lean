import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import Mathlib

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/



















open Filter Topology Set
open scoped ENNReal

namespace Soboxmeasures

section Defs

variable {X : Type*} [TopologicalSpace X]











































end Defs

section EMetric

variable {X : Type*} [PseudoEMetricSpace X]

























































































theorem exists_diagonal_nhdsGT (P : ℕ → ℝ → Prop) (hP : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P k ε) :
    ∃ κ : ℝ → ℕ, Tendsto κ (𝓝[>] 0) atTop ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), P (κ ε) ε := by
  classical
  have hδ : ∀ k, ∃ δ : ℝ, 0 < δ ∧ Ioo 0 δ ⊆ {ε | P k ε} := fun k =>
    (mem_nhdsGT_iff_exists_Ioo_subset.1 (hP k)).imp fun δ h => ⟨h.1, h.2⟩
  choose δ hδpos hδsub using hδ
  -- `d k = min (δ 0, …, δ k, 1/(k+1))`
  let d : ℕ → ℝ := fun k =>
    Nat.rec (min (δ 0) 1) (fun k dk => min dk (min (δ (k + 1)) (1 / ((k : ℝ) + 2)))) k
  have d_succ : ∀ k, d (k + 1) = min (d k) (min (δ (k + 1)) (1 / ((k : ℝ) + 2))) :=
    fun _ => rfl
  have d_pos : ∀ k, 0 < d k := by
    intro k
    induction k with
    | zero => exact lt_min (hδpos 0) one_pos
    | succ k ih =>
      rw [d_succ]
      exact lt_min ih (lt_min (hδpos _) (by positivity))
  have d_le_δ : ∀ k, d k ≤ δ k := by
    intro k
    cases k with
    | zero => exact min_le_left _ _
    | succ k => rw [d_succ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have d_le_inv : ∀ k, d k ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero =>
      change min (δ 0) 1 ≤ 1 / (((0 : ℕ) : ℝ) + 1)
      simp
    | succ k =>
      rw [d_succ]
      refine (min_le_right _ _).trans ((min_le_right _ _).trans (le_of_eq ?_))
      push_cast; ring_nf
  have d_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [d_succ]; exact min_le_left _ _
  have hex : ∀ ε : ℝ, 0 < ε → ∃ k, d (k + 1) ≤ ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, (d_le_inv (k + 1)).trans ?_⟩
    refine le_trans ?_ hk.le
    gcongr
    linarith
  let κ : ℝ → ℕ := fun ε => if h : ∃ k, d (k + 1) ≤ ε then Nat.find h else 0
  have hκ_lt : ∀ ε, 0 < ε → ε < d 0 → ε < d (κ ε) := by
    intro ε hε hε0
    have h := hex ε hε
    simp only [κ, dif_pos h]
    rcases hn : Nat.find h with _ | j
    · exact hε0
    · have := Nat.find_min h (show j < Nat.find h by omega)
      exact lt_of_not_ge this
  refine ⟨κ, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro K
    filter_upwards [Ioo_mem_nhdsGT (d_pos K)] with ε hε
    by_contra hlt
    push Not at hlt
    have h := hex ε hε.1
    have hspec := Nat.find_spec h
    have hκ : κ ε = Nat.find h := by simp only [κ, dif_pos h]
    rw [hκ] at hlt
    have : d K ≤ d (Nat.find h + 1) := d_anti (show Nat.find h + 1 ≤ K by omega)
    linarith [hε.2]
  · filter_upwards [Ioo_mem_nhdsGT (d_pos 0)] with ε hε
    exact hδsub _ ⟨hε.1, (hκ_lt ε hε.1 hε.2).trans_le (d_le_δ _)⟩

































































































































end EMetric

end Soboxmeasures


end BenBelgacemBennequin
