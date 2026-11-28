import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Subadditive

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/



















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}

section Gluing

variable {ι : Type*} {O : ι → Set (Sp N)} {f : ι → Sp N → Tgt m}

end Gluing

section Copy

variable {ρ : ℝ} (hρ : 0 < ρ) (c : Sp N)

include hρ

end Copy

theorem ball_eq_cube {r : ℝ} (hr : 0 < r) (x : Sp N) : Metric.ball x r = cube (2 * r) x := by
  ext y
  rw [ball_pi x hr]
  simp only [cube, Set.mem_pi, mem_univ, true_implies, Metric.mem_ball, Real.dist_eq, mem_Ioo,
    abs_lt]
  exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end Soboxmeasures



open MeasureTheory Filter Topology Set Function Metric

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}

theorem cube_eq_ball {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) : cube ρ x = ball x (ρ / 2) := by
  rw [ball_eq_cube (by positivity), mul_div_cancel₀ _ two_ne_zero]

section LowDeriv

variable (S : Set (Sp N) → ℝ≥0∞) (Ω : Set (Sp N))


variable {S Ω}


end LowDeriv







end Soboxmeasures


end BenBelgacemBennequin
