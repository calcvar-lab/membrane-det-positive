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


theorem Zaff_le_Zp {p c C : ℝ} (hp : 1 < p) {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W) :
    Zaff W ≤ Zp p W := fun ξ =>
  le_iInf₂ fun _ hφg => (zaff_jensen hp hW ξ hφg).trans
    (lintegral_mono fun _ => Zaff_le W _)


noncomputable def ZaffReal (W : Mat m N → ℝ≥0∞) (ξ : Mat m N) : ℝ := (Zaff W ξ).toReal

theorem ofReal_ZaffReal {p c C : ℝ} {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W)
    (ξ : Mat m N) : ENNReal.ofReal (ZaffReal W ξ) = Zaff W ξ :=
  ENNReal.ofReal_toReal (Zaff_ne_top hW ξ)


theorem ZaffReal_isQuasiconvex {p c C : ℝ} (hp : 1 < p) {W : Mat m N → ℝ≥0∞}
    (hW : HypHWith p c C W) : IsQuasiconvex (ZaffReal W) := by
  have hp0 : 0 ≤ p := by linarith
  have hC : 0 ≤ C := hW.2.1.le
  have hcont := Zaff_continuous hW
  refine ⟨ENNReal.measurable_toReal.comp hcont.measurable, fun R => ?_, fun ξ φ hφ => ?_⟩
  · -- bounded on bounded sets
    refine ⟨C * (1 + max R 0 ^ p), fun ζ hζ => ?_⟩
    rw [ZaffReal, abs_of_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((Zaff_le_growth hW ζ).trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
    gcongr
    · exact frob_nonneg ζ
    · exact hζ.trans (le_max_left _ _)
  · -- Jensen inequality for Lipschitz test functions
    have hφg := incl_lip (ENNReal.ofReal p) hφ
    have hJ := zaff_jensen hp hW ξ hφg
    have hfin : ∫⁻ y in Ycell N, Zaff W (ξ + fderiv ℝ φ y) ≠ ⊤ := by
      have hE := lintegral_frob_rpow_lt_top (by linarith) hφg
      have hY1 : volume (Ycell N) = 1 := by rw [volume_cube]; simp
      refine ne_top_of_le_ne_top ?_ (lintegral_mono fun y =>
        (Zaff_le_growth hW _).trans (growth_le_majorant hp0 hC ξ (fderiv ℝ φ y)))
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_const, hY1, mul_one]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne⟩
    have hint : ∫ y in Ycell N, ZaffReal W (ξ + fderiv ℝ φ y) =
        (∫⁻ y in Ycell N, Zaff W (ξ + fderiv ℝ φ y)).toReal :=
      integral_toReal (hcont.measurable.comp (measurable_const.add
        (measurable_fderiv ℝ φ))).aemeasurable
        (Eventually.of_forall fun y => lt_top_iff_ne_top.2 (Zaff_ne_top hW _))
    rw [hint]
    exact ENNReal.toReal_mono hfin hJ


theorem Zaff_le_QW {p c C : ℝ} (hp : 1 < p) {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W) :
    Zaff W ≤ QW W := fun ξ => by
  rw [← ofReal_ZaffReal hW ξ]
  exact le_QW (ZaffReal_isQuasiconvex hp hW)
    (fun ζ => (ofReal_ZaffReal hW ζ).symm ▸ Zaff_le W ζ) ξ


theorem QW_le_Zaff (W : Mat m N → ℝ≥0∞) : QW W ≤ Zaff W := fun ξ => by
  refine QW_le fun g hg hgW => ?_
  simp only [Zaff, Yt]
  refine le_iInf₂ fun φ hφ => ?_
  have hq := hg.2.2 ξ φ (incl_aff hφ)
  calc ENNReal.ofReal (g ξ) ≤ ENNReal.ofReal (∫ y in Ycell N, g (ξ + fderiv ℝ φ y)) :=
        ENNReal.ofReal_le_ofReal hq
    _ ≤ ∫⁻ y in Ycell N, ENNReal.ofReal (g (ξ + fderiv ℝ φ y)) := by
        by_cases hi : Integrable (fun y => g (ξ + fderiv ℝ φ y)) (volume.restrict (Ycell N))
        · exact ofReal_integral_le_lintegral_ofReal hi
        · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
    _ ≤ ∫⁻ y in cube 1 0, W (ξ + fderiv ℝ φ y) := lintegral_mono fun y => hgW _






theorem th_identification {p c C : ℝ} (hp : 1 < p) {W : Mat m N → ℝ≥0∞}
    (hW : HypHWith p c C W) :
    (∀ ξ, QW W ξ ≠ ⊤) ∧ (∀ ξ, QW W ξ = Zp p W ξ ∧ Zp p W ξ = Zinf W ξ ∧ Zinf W ξ = Zaff W ξ) ∧
      IsQuasiconvex (fun ξ => (QW W ξ).toReal) ∧
      LocallyLipschitz (fun ξ => (QW W ξ).toReal) := by
  have h1 := Zp_le_Zinf p W
  have h2 := Zinf_le_Zaff W
  have h3 := Zaff_le_Zp hp hW
  have h4 := Zaff_le_QW hp hW
  have h5 := QW_le_Zaff W
  have hQ : QW W = Zaff W := le_antisymm h5 h4
  have hZp : Zp p W = Zaff W := le_antisymm (h1.trans h2) h3
  have hZi : Zinf W = Zaff W := le_antisymm h2 (h3.trans h1)
  refine ⟨fun ξ => hQ ▸ Zaff_ne_top hW ξ,
    fun ξ => ⟨by rw [hQ, hZp], by rw [hZp, hZi], by rw [hZi]⟩, ?_, ?_⟩
  · rw [hQ]; exact ZaffReal_isQuasiconvex hp hW
  · rw [hQ]; exact Zaff_locallyLipschitz hW

end DacorognaRelax


end BenBelgacemBennequin
