import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement


namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/





















open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

namespace RelaxationRank

open Homogenization

variable {m N : ℕ}

local notation "|" ξ "|F" => matrixFrobeniusNorm ξ
































def WeakConv (p : ℝ) {Ω : Set (Sp N)} (s : ℕ → W1p N m (ENNReal.ofReal p) Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) : Prop :=
  ∀ ψ : Sp N → ℝ, MemLp ψ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) →
    (∀ i : Fin m, Tendsto (fun n => ∫ x in Ω, (s n).toFun x i * ψ x) atTop
      (𝓝 (∫ x in Ω, u.toFun x i * ψ x))) ∧
    ∀ (i : Fin m) (j : Fin N), Tendsto (fun n => ∫ x in Ω, (s n).grad x (Pi.single j 1) i * ψ x)
      atTop (𝓝 (∫ x in Ω, u.grad x (Pi.single j 1) i * ψ x))

























































































































end RelaxationRank


end BenBelgacemBennequin
