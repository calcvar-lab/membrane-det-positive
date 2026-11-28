import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MorseAe

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/














open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}



noncomputable def morseVitaliFamily [NeZero N] (μ : Measure (Sp N)) [IsFiniteMeasure μ] :
    VitaliFamily μ where
  setsAt x := {s | ∃ Q : OCube N, Fam x Q ∧ closure Q.toSet = s}
  measurableSet := by
    rintro x _ ⟨Q, -, rfl⟩
    exact isClosed_closure.measurableSet
  nonempty_interior := by
    rintro x _ ⟨Q, hQ, rfl⟩
    refine ⟨x, interior_mono subset_closure ?_⟩
    rw [Q.isOpen_toSet.interior_eq]
    exact mem_toSet_of_fam hQ
  nontrivial := by
    intro x ε hε
    obtain ⟨Q, hQ, hsub⟩ := exists_fam_closure_subset_closedBall x hε
    exact ⟨closure Q.toSet, ⟨Q, hQ, rfl⟩, hsub⟩
  covering := by
    intro s f hf hfine
    obtain ⟨t, -, htA, htD, hnull⟩ := exists_morse_disjoint_covering_ae μ s
      (fun a => {Q | closure Q.toSet ∈ f a}) (fun a ha ε hε => by
        obtain ⟨u, hu, hsub⟩ := hfine a ha ε hε
        obtain ⟨Q, hQ, rfl⟩ := hf a ha hu
        exact ⟨Q, hu, hQ, hsub⟩)
    refine ⟨(fun p => (p.1, closure p.2.toSet)) '' t, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (htA p hp).1
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      exact htD hp hq fun h => hpq (h ▸ rfl)
    · rintro _ ⟨p, hp, rfl⟩
      exact (htA p hp).2.1
    · rw [biUnion_image]
      exact hnull

theorem mem_morseVitaliFamily_setsAt [NeZero N] (μ : Measure (Sp N)) [IsFiniteMeasure μ]
    {x : Sp N} {Q : OCube N} (hQ : Fam x Q) :
    closure Q.toSet ∈ (morseVitaliFamily μ).setsAt x :=
  ⟨Q, hQ, rfl⟩




theorem morse_ae_tendsto_average [NeZero N] (μ : Measure (Sp N)) [IsFiniteMeasure μ]
    (Ω : Set (Sp N)) (g : Sp N → ℝ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ Q ∈ Bal0 μ Ω, Fam x Q → Q.diam ≤ ρ → |(⨍ y in Q.toSet, g y ∂μ) - g x| ≤ ε := by
  filter_upwards [(morseVitaliFamily μ).ae_tendsto_average hg.locallyIntegrable] with x hx
  intro ε hε
  obtain ⟨ρ, hρ, hball⟩ := (morseVitaliFamily μ).eventually_filterAt_iff.1
    ((Metric.tendsto_nhds.1 hx) ε hε)
  refine ⟨ρ, hρ, fun Q hQ hF hd => ?_⟩
  have h := hball (closure Q.toSet) (mem_morseVitaliFamily_setsAt μ hF)
    ((closure_subset_closedBall_of_fam hF).trans (closedBall_subset_closedBall hd))
  rw [setAverage_congr (closure_ae_eq_of_null_frontier hQ.2.1), Real.dist_eq] at h
  exact h.le




theorem citedMorseVitali_of_isFiniteMeasure [NeZero N] (μ : Measure (Sp N)) [IsFiniteMeasure μ]
    (Ω : Set (Sp N)) : CitedMorseVitali μ Ω :=
  ⟨fun A K _ hK => morse_vitali_covering μ A K hK, morse_ae_tendsto_average μ Ω⟩

end Soboxmeasures


end BenBelgacemBennequin
