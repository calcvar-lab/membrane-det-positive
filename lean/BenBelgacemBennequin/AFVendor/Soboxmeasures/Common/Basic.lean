import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import Mathlib

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/






















open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace Soboxmeasures


abbrev Sp (N : ℕ) := Fin N → ℝ

abbrev Tgt (m : ℕ) := Fin m → ℝ

abbrev Mat (m N : ℕ) := Sp N →L[ℝ] Tgt m



noncomputable def matCoordLinearEquiv (m N : ℕ) : Mat m N ≃ₗ[ℝ] (Fin m × Fin N → ℝ) := by
  let hmat : Matrix (Fin m) (Fin N) ℝ ≃ₗ[ℝ] (Fin m × Fin N → ℝ) :=
    { toFun := fun A ij => A ij.1 ij.2
      invFun := fun A i j => A (i, j)
      left_inv := by intro A; ext i j; rfl
      right_inv := by intro A; funext ij; cases ij; rfl
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }
  exact
    (LinearMap.toContinuousLinearMap :
        (Sp N →ₗ[ℝ] Tgt m) ≃ₗ[ℝ] Mat m N).symm.trans <|
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin N)) (Pi.basisFun ℝ (Fin m))).trans hmat


noncomputable def matCoordEquiv (m N : ℕ) : Mat m N ≃L[ℝ] (Fin m × Fin N → ℝ) :=
  (matCoordLinearEquiv m N).toContinuousLinearEquiv


theorem matCoordEquiv_apply (A : Mat m N) (i : Fin m) (j : Fin N) :
    matCoordEquiv m N A (i, j) = A (Pi.single j 1) i := by
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin N)) (Pi.basisFun ℝ (Fin m))
      A.toLinearMap i j = A (Pi.single j 1) i
  rw [LinearMap.toMatrix_apply]
  simp








































variable {N m : ℕ}




def cube (ρ : ℝ) (x : Sp N) : Set (Sp N) :=
  Set.pi univ fun i => Ioo (x i - ρ / 2) (x i + ρ / 2)

theorem isOpen_cube (ρ : ℝ) (x : Sp N) : IsOpen (cube ρ x) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo


theorem volume_cube (ρ : ℝ) (x : Sp N) :
    volume (cube ρ x) = ENNReal.ofReal ρ ^ N := by
  simp [cube, Real.volume_pi_Ioo, Finset.prod_const, Finset.card_univ]











def HasWeakGrad (U : Set (Sp N)) (φ : Sp N → Tgt m) (g : Sp N → Mat m N) : Prop :=
  ∀ ψ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∀ v : Sp N, ∫ y, fderiv ℝ ψ y v • φ y = -∫ y, ψ y • g y v






def W1p0 (p : ℝ≥0∞) (U : Set (Sp N)) : Set ((Sp N → Tgt m) × (Sp N → Mat m N)) :=
  {φg | (∀ y ∉ U, φg.1 y = 0) ∧ MemLp φg.1 p volume ∧ MemLp φg.2 p volume ∧
    HasWeakGrad univ φg.1 φg.2}





structure W1p (N m : ℕ) (p : ℝ≥0∞) (Ω : Set (Sp N)) where
  toFun : Sp N → Tgt m
  grad : Sp N → Mat m N
  memLp : MemLp toFun p (volume.restrict Ω)
  memLp_grad : MemLp grad p (volume.restrict Ω)
  weak : HasWeakGrad Ω toFun grad

namespace W1p

variable {p : ℝ≥0∞} {Ω : Set (Sp N)}


end W1p

end Soboxmeasures


end BenBelgacemBennequin
