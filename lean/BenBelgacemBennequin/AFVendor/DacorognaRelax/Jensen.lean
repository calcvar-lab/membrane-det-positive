import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.DacorognaRelax.Inclusions
import Homogenization.ZenvelopefactsPaper
import Homogenization.ApproxConvexZero
import Homogenization.EnvelopesConst

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

















open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DacorognaRelax

open Homogenization

variable {m N : ℕ}




noncomputable def frobCoord : Mat m N →L[ℝ] EuclideanSpace ℝ (Fin m × Fin N) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Fin N => ℝ)).symm.toContinuousLinearMap.comp
    (matCoordEquiv m N).toContinuousLinearMap

theorem frob_nonneg (ξ : Mat m N) : 0 ≤ matrixFrobeniusNorm ξ := norm_nonneg _

theorem frob_add_le (ξ ζ : Mat m N) :
    matrixFrobeniusNorm (ξ + ζ) ≤ matrixFrobeniusNorm ξ + matrixFrobeniusNorm ζ := by
  change ‖frobCoord (ξ + ζ)‖ ≤ ‖frobCoord ξ‖ + ‖frobCoord ζ‖
  rw [map_add]
  exact norm_add_le _ _

theorem continuous_frob : Continuous (matrixFrobeniusNorm (m := m) (N := N)) :=
  continuous_norm.comp frobCoord.continuous

theorem frob_rpow_add_le {p : ℝ} (hp : 0 ≤ p) (ξ ζ : Mat m N) :
    matrixFrobeniusNorm (ξ + ζ) ^ p ≤
      2 ^ p * (matrixFrobeniusNorm ξ ^ p + matrixFrobeniusNorm ζ ^ p) := by
  set a := matrixFrobeniusNorm ξ
  set b := matrixFrobeniusNorm ζ
  have ha : 0 ≤ a := frob_nonneg ξ
  have hb : 0 ≤ b := frob_nonneg ζ
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc matrixFrobeniusNorm (ξ + ζ) ^ p ≤ (a + b) ^ p :=
        Real.rpow_le_rpow (frob_nonneg _) (frob_add_le ξ ζ) hp
    _ ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) hmax hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]



theorem Zaff_le_growth {p c C : ℝ} {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W) (ξ : Mat m N) :
    Zaff W ξ ≤ ENNReal.ofReal (C * (1 + matrixFrobeniusNorm ξ ^ p)) :=
  (Zaff_le W ξ).trans (hW.2.2 ξ).2

theorem Zaff_ne_top {p c C : ℝ} {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W) (ξ : Mat m N) :
    Zaff W ξ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Zaff_le_growth hW ξ)



theorem Zaff_locallyLipschitz {p c C : ℝ} {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W) :
    LocallyLipschitz (fun ξ => (Zaff W ξ).toReal) := by
  intro ξ
  have hdom : dom (Zaff W) = univ :=
    eq_univ_of_forall fun ζ => lt_top_iff_ne_top.2 (Zaff_ne_top hW ζ)
  have hξ : ξ ∈ interior (dom (Zaff W)) := by rw [hdom, interior_univ]; exact mem_univ ξ
  exact (Zenvelopefacts_i_paper W).2 ξ hξ

theorem Zaff_continuous {p c C : ℝ} {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W) :
    Continuous (Zaff W) := by
  have h : Zaff W = fun ξ => ENNReal.ofReal (Zaff W ξ).toReal :=
    funext fun ξ => (ENNReal.ofReal_toReal (Zaff_ne_top hW ξ)).symm
  rw [h]
  exact ENNReal.continuous_ofReal.comp (Zaff_locallyLipschitz hW).continuous




theorem lintegral_frob_rpow_lt_top {p : ℝ} (hp : 0 < p) {φg : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hφg : φg ∈ W1p0 (ENNReal.ofReal p) (Ycell N)) :
    ∫⁻ y in Ycell N, ENNReal.ofReal (matrixFrobeniusNorm (φg.2 y) ^ p) < ⊤ := by
  have hL : MemLp (fun y => frobCoord (φg.2 y)) (ENNReal.ofReal p) volume :=
    frobCoord.comp_memLp' hφg.2.2.1
  have hint := hL.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  calc ∫⁻ y in Ycell N, ENNReal.ofReal (matrixFrobeniusNorm (φg.2 y) ^ p)
      ≤ ∫⁻ y, ENNReal.ofReal (‖frobCoord (φg.2 y)‖ ^ p) := setLIntegral_le_lintegral _ _
    _ < ⊤ := hint.lintegral_lt_top


theorem growth_le_majorant {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (ξ ζ : Mat m N) :
    ENNReal.ofReal (C * (1 + matrixFrobeniusNorm (ξ + ζ) ^ p)) ≤
      ENNReal.ofReal (C * (1 + 2 ^ p * matrixFrobeniusNorm ξ ^ p)) +
        ENNReal.ofReal (C * 2 ^ p) * ENNReal.ofReal (matrixFrobeniusNorm ζ ^ p) := by
  have h1 : 0 ≤ C * (1 + 2 ^ p * matrixFrobeniusNorm ξ ^ p) := by
    have := Real.rpow_nonneg (frob_nonneg ξ) p
    positivity
  have h2 : 0 ≤ C * 2 ^ p := by positivity
  rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add h1 (mul_nonneg h2 (Real.rpow_nonneg
    (frob_nonneg ζ) p))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := frob_rpow_add_le hp ξ ζ
  nlinarith



theorem zaff_jensen {p c C : ℝ} (hp : 1 < p) {W : Mat m N → ℝ≥0∞} (hW : HypHWith p c C W)
    (ξ : Mat m N) {φg : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hφg : φg ∈ W1p0 (ENNReal.ofReal p) (Ycell N)) :
    Zaff W ξ ≤ ∫⁻ y in Ycell N, Zaff W (ξ + φg.2 y) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 ≤ p := by linarith
  have hC : 0 ≤ C := hW.2.1.le
  have hcont := Zaff_continuous hW
  have hY1 : volume (Ycell N) = 1 := by rw [volume_cube]; simp
  set Ψ : Mat m N → ℝ≥0∞ := fun ζ => ENNReal.ofReal (matrixFrobeniusNorm ζ ^ p) with hΨ_def
  have hΨcont : Continuous Ψ :=
    ENNReal.continuous_ofReal.comp (continuous_frob.rpow_const fun _ => Or.inr hp0)
  have hΨc : ConvexENN Ψ := convexENN_of_nonneg_convexOn
    (fun χ => Real.rpow_nonneg (frob_nonneg χ) p) (frobeniusNorm_rpow_convexOn p hp1)
  have h0 : (0 : Mat m N) ∈ interior (dom Ψ) := by
    have : dom Ψ = univ := eq_univ_of_forall fun ζ => ENNReal.ofReal_lt_top
    rw [this, interior_univ]; exact mem_univ _
  have hE := lintegral_frob_rpow_lt_top (by linarith) hφg
  obtain ⟨φ, hφ, hae, htend⟩ :=
    approxConvexZero_cube hp1 one_pos hφg hΨc hΨcont.lowerSemicontinuous h0 hE
  -- Jensen inequality along the approximating sequence
  have hstep : ∀ n, Zaff W ξ ≤ ∫⁻ y in Ycell N, Zaff W (ξ + fderiv ℝ (φ n) y) := by
    intro n
    have := meanZaff W (isOpen_cube 1 0) (isBounded_cube 1 0) ⟨0, mem_cube_self one_pos 0⟩
      (volume_frontier_cube 1 0) (hφ n) ξ
    rwa [hY1, inv_one, one_mul] at this
  -- Fatou lemma with varying majorants
  set A : ℝ≥0∞ := ENNReal.ofReal (C * (1 + 2 ^ p * matrixFrobeniusNorm ξ ^ p)) with hA_def
  set B : ℝ≥0∞ := ENNReal.ofReal (C * 2 ^ p) with hB_def
  have hBtop : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hgm : AEMeasurable φg.2 (volume.restrict (Ycell N)) :=
    hφg.2.2.1.aestronglyMeasurable.aemeasurable.restrict
  have hint : ∀ g : Sp N → Mat m N, ∫⁻ y in Ycell N, (A + B * Ψ (g y)) =
      A + B * ∫⁻ y in Ycell N, Ψ (g y) := by
    intro g
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ hBtop, setLIntegral_const,
      hY1, mul_one]
  have hfatou := lem_fatou (μ := volume.restrict (Ycell N))
    (f := fun n y => Zaff W (ξ + fderiv ℝ (φ n) y)) (h := fun n y => A + B * Ψ (fderiv ℝ (φ n) y))
    (f₀ := fun y => Zaff W (ξ + φg.2 y)) (h₀ := fun y => A + B * Ψ (φg.2 y))
    (fun n => (hcont.measurable.comp (measurable_const.add (measurable_fderiv ℝ _))).aemeasurable)
    (fun n => (measurable_const.add (measurable_const.mul
      (hΨcont.measurable.comp (measurable_fderiv ℝ _)))).aemeasurable)
    ((hcont.comp (continuous_const.add continuous_id)).measurable.comp_aemeasurable hgm)
    (aemeasurable_const.add (aemeasurable_const.mul (hΨcont.measurable.comp_aemeasurable hgm)))
    (fun n => Eventually.of_forall fun y =>
      (Zaff_le_growth hW _).trans (growth_le_majorant hp0 hC ξ _))
    (hae.mono fun y hy => (hcont.tendsto _).comp (tendsto_const_nhds.add hy))
    (hae.mono fun y hy => tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul ((hΨcont.tendsto _).comp hy) (Or.inr hBtop)))
    (by
      simp only [hint]
      exact tendsto_const_nhds.add (ENNReal.Tendsto.const_mul htend (Or.inr hBtop)))
    (by
      rw [hint]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hBtop hE.ne⟩)
  refine le_trans ?_ hfatou
  exact le_limsup_of_frequently_le (Frequently.of_forall hstep) (by isBoundedDefault)










end DacorognaRelax


end BenBelgacemBennequin
