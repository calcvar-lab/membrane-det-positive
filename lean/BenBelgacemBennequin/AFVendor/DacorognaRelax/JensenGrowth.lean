import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.DacorognaRelax.Jensen

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/












open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DacorognaRelax

open Homogenization

variable {m N : ℕ}

theorem Zaff_ne_top_of_growth {p C : ℝ} {W : Mat m N → ℝ≥0∞}
    (hZ : ∀ ξ, Zaff W ξ ≤ ENNReal.ofReal (C * (1 + matrixFrobeniusNorm ξ ^ p))) (ξ : Mat m N) :
    Zaff W ξ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hZ ξ)


theorem Zaff_locallyLipschitz_of_growth {p C : ℝ} {W : Mat m N → ℝ≥0∞}
    (hZ : ∀ ξ, Zaff W ξ ≤ ENNReal.ofReal (C * (1 + matrixFrobeniusNorm ξ ^ p))) :
    LocallyLipschitz (fun ξ => (Zaff W ξ).toReal) := by
  intro ξ
  have hdom : dom (Zaff W) = univ :=
    eq_univ_of_forall fun ζ => lt_top_iff_ne_top.2 (Zaff_ne_top_of_growth hZ ζ)
  have hξ : ξ ∈ interior (dom (Zaff W)) := by rw [hdom, interior_univ]; exact mem_univ ξ
  exact (Zenvelopefacts_i_paper W).2 ξ hξ

theorem Zaff_continuous_of_growth {p C : ℝ} {W : Mat m N → ℝ≥0∞}
    (hZ : ∀ ξ, Zaff W ξ ≤ ENNReal.ofReal (C * (1 + matrixFrobeniusNorm ξ ^ p))) :
    Continuous (Zaff W) := by
  have h : Zaff W = fun ξ => ENNReal.ofReal (Zaff W ξ).toReal :=
    funext fun ξ => (ENNReal.ofReal_toReal (Zaff_ne_top_of_growth hZ ξ)).symm
  rw [h]
  exact ENNReal.continuous_ofReal.comp (Zaff_locallyLipschitz_of_growth hZ).continuous





























































end DacorognaRelax


end BenBelgacemBennequin
