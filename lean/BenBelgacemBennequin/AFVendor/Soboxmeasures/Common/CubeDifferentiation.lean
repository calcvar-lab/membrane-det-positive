import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.PoincareW1p0
import Mathlib.Analysis.Real.Cardinality

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/
















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures











































theorem countable_positive_cube_frontier_measure [NeZero N] {μ : Measure (Sp N)}
    [IsFiniteMeasure μ] (x : Sp N) :
    {ρ : ℝ | 0 < ρ ∧ 0 < μ (frontier (cube ρ x))}.Countable := by
  let A : ℝ → Set (Sp N) := fun ρ => if 0 < ρ then frontier (cube ρ x) else ∅
  have hmeas : ∀ ρ, MeasurableSet (A ρ) := by
    intro ρ
    by_cases hρ : 0 < ρ <;> simp [A, hρ, isClosed_frontier.measurableSet]
  have hdisj : Pairwise (Disjoint on A) := by
    intro ρ₁ ρ₂ hne
    by_cases hρ₁ : 0 < ρ₁ <;> by_cases hρ₂ : 0 < ρ₂
    · have hfront₁ : frontier (cube ρ₁ x) = Metric.sphere x (ρ₁ / 2) := by
        rw [cube_eq_ball hρ₁, frontier_ball x (by positivity)]
      have hfront₂ : frontier (cube ρ₂ x) = Metric.sphere x (ρ₂ / 2) := by
        rw [cube_eq_ball hρ₂, frontier_ball x (by positivity)]
      rw [Function.onFun]
      apply Set.disjoint_left.2
      intro y hy₁ hy₂
      have hy₁' : y ∈ Metric.sphere x (ρ₁ / 2) := by simpa [A, hρ₁, hfront₁] using hy₁
      have hy₂' : y ∈ Metric.sphere x (ρ₂ / 2) := by simpa [A, hρ₂, hfront₂] using hy₂
      have hdist₁ := Metric.mem_sphere.mp hy₁'
      have hdist₂ := Metric.mem_sphere.mp hy₂'
      apply hne
      linarith
    · simp [Function.onFun, A, hρ₂]
    · simp [Function.onFun, A, hρ₁]
    · simp [Function.onFun, A, hρ₁, hρ₂]
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := μ) hmeas hdisj
  apply hcount.mono
  intro ρ hρ
  change 0 < ρ ∧ 0 < μ (frontier (cube ρ x)) at hρ
  simpa [A, hρ.1] using hρ.2










































































































































































section Statements

variable (N m : ℕ) [NeZero N] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]

-- Removed orphaned `omit` modifier after pruning unused declarations.










-- Removed orphaned `omit` modifier after pruning unused declarations.


























































-- Removed orphaned `omit` modifier after pruning unused declarations.


































































































end Statements

end Soboxmeasures


end BenBelgacemBennequin
