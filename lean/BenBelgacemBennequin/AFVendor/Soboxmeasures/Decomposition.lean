import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/






















open MeasureTheory Filter Set
open scoped ENNReal

namespace Soboxmeasures

variable {N l : ℕ}


noncomputable def comp (ν : VectorMeasure (Sp N) (Rl l)) (i : Fin l) : SignedMeasure (Sp N) :=
  ν.mapRange (EuclideanSpace.proj i : Rl l →L[ℝ] ℝ).toLinearMap.toAddMonoidHom
    (EuclideanSpace.proj i : Rl l →L[ℝ] ℝ).continuous





noncomputable def vec (a : Fin l → ℝ) : Rl l := (EuclideanSpace.equiv (Fin l) ℝ).symm a



theorem ext_rl {v w : Rl l} (h : ∀ i, v i = w i) : v = w := by
  ext i; exact h i





theorem vec_eq_sum (a : Fin l → ℝ) : vec a = ∑ i, a i • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  simp [vec, EuclideanSpace.equiv, Pi.single_apply]






theorem enorm_le_sum_rl (v : Rl l) : ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) :=
    (ext_rl fun i => rfl : v = vec fun i => v i).trans (vec_eq_sum _)
  calc ‖v‖ₑ = ‖∑ i, v i • EuclideanSpace.single i (1 : ℝ)‖ₑ := by rw [← hv]
    _ ≤ ∑ i, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ₑ := enorm_sum_le _ _
    _ = ∑ i, ‖v i‖ₑ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : Rl l)‖ₑ = 1 := by
        rw [enorm_eq_nnnorm]; simp
      rw [enorm_smul, h1, mul_one]

























































































































end Soboxmeasures


end BenBelgacemBennequin
