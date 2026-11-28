import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import Homogenization.AffSobolev
import Homogenization.Examples.ProperDomain

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/




















open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DacorognaRelax

open Homogenization

variable {m N : ℕ}


abbrev Ycell (N : ℕ) : Set (Sp N) := cube 1 0



def HypHWith (p c C : ℝ) (W : Mat m N → ℝ≥0∞) : Prop :=
  0 < c ∧ 0 < C ∧ ∀ ξ : Mat m N,
    ENNReal.ofReal (c * matrixFrobeniusNorm ξ ^ p - C) ≤ W ξ ∧
      W ξ ≤ ENNReal.ofReal (C * (1 + matrixFrobeniusNorm ξ ^ p))


def W1inf0 (U : Set (Sp N)) : Set (Sp N → Tgt m) :=
  {φ | (∃ K, LipschitzWith K φ) ∧ ∀ y ∉ U, φ y = 0}


def BddOnBdd (f : Mat m N → ℝ) : Prop :=
  ∀ R : ℝ, ∃ M : ℝ, ∀ ζ : Mat m N, matrixFrobeniusNorm ζ ≤ R → |f ζ| ≤ M



def IsQuasiconvex (f : Mat m N → ℝ) : Prop :=
  Measurable f ∧ BddOnBdd f ∧
    ∀ (ξ : Mat m N) (φ : Sp N → Tgt m), φ ∈ W1inf0 (Ycell N) →
      f ξ ≤ ∫ y in Ycell N, f (ξ + fderiv ℝ φ y)




noncomputable def QW (W : Mat m N → ℝ≥0∞) (ξ : Mat m N) : ℝ≥0∞ :=
  ⨆ (g : Mat m N → ℝ) (_ : IsQuasiconvex g ∧ ∀ ζ, ENNReal.ofReal (g ζ) ≤ W ζ),
    ENNReal.ofReal (g ξ)


noncomputable def Zp (p : ℝ) (W : Mat m N → ℝ≥0∞) (ξ : Mat m N) : ℝ≥0∞ :=
  Ytp (ENNReal.ofReal p) (fun _ => W) (Ycell N) ξ


noncomputable def Zinf (W : Mat m N → ℝ≥0∞) (ξ : Mat m N) : ℝ≥0∞ :=
  ⨅ φ ∈ (W1inf0 (Ycell N) : Set (Sp N → Tgt m)), ∫⁻ y in Ycell N, W (ξ + fderiv ℝ φ y)






theorem le_QW {W : Mat m N → ℝ≥0∞} {g : Mat m N → ℝ} (hg : IsQuasiconvex g)
    (hgW : ∀ ζ, ENNReal.ofReal (g ζ) ≤ W ζ) (ξ : Mat m N) : ENNReal.ofReal (g ξ) ≤ QW W ξ :=
  le_iSup₂_of_le g ⟨hg, hgW⟩ le_rfl

theorem QW_le {W : Mat m N → ℝ≥0∞} {ξ : Mat m N} {a : ℝ≥0∞}
    (h : ∀ g : Mat m N → ℝ, IsQuasiconvex g → (∀ ζ, ENNReal.ofReal (g ζ) ≤ W ζ) →
      ENNReal.ofReal (g ξ) ≤ a) : QW W ξ ≤ a :=
  iSup₂_le fun g hg => h g hg.1 hg.2



end DacorognaRelax


end BenBelgacemBennequin
