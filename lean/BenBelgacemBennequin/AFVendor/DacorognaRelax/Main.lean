import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.DacorognaRelax.RelaxW1p
import Homogenization.SobolevCompact
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/
























open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace DacorognaRelax

open Homogenization

variable {m N : ℕ}

noncomputable def Ifun (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞)
    (u : Sp N → Tgt m) : ℝ≥0∞ :=
  ⨅ (v : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω) (_ : v.toFun =ᵐ[volume.restrict Ω] u),
    ∫⁻ x in Ω, W (v.grad x)

noncomputable def Ibar (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞)
    (u : Sp N → Tgt m) : ℝ≥0∞ :=
  ⨅ (us : ℕ → Sp N → Tgt m) (_ : ∀ n, MemLp (us n) (ENNReal.ofReal p) (volume.restrict Ω))
    (_ : Tendsto (fun n => eLpNorm (us n - u) (ENNReal.ofReal p) (volume.restrict Ω)) atTop
      (𝓝 0)), liminf (fun n => Ifun p Ω W (us n)) atTop




theorem Ibar_W1p {p : ℝ} {Ω : Set (Sp N)} (W : Mat m N → ℝ≥0∞)
    (v : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω) :
    Ibar p Ω W v.toFun = relaxW1p p Ω W v := by
  apply le_antisymm
  · -- competitors in `W^{1,p}(Ω;ℝᵐ)` are competitors in `Lᵖ(Ω;ℝᵐ)`
    refine le_iInf₂ fun us hus => ?_
    refine iInf_le_of_le (fun n => (us n).toFun) (iInf_le_of_le (fun n => (us n).memLp)
      (iInf_le_of_le hus ?_))
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      iInf_le_of_le (us n) (iInf_le_of_le EventuallyEq.rfl le_rfl))
  · refine le_iInf₂ fun us _ => le_iInf fun hconv => ?_
    set ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1)) with hε_def
    have hε0 : ∀ n, ε n ≠ 0 := fun n => by
      simp only [hε_def, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    -- representatives of almost minimal energy (or `v` itself if `I(uₙ) = ∞`)
    have hrep : ∀ n, ∃ w : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω,
        eLpNorm (w.toFun - v.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm (us n - v.toFun) (ENNReal.ofReal p) (volume.restrict Ω) ∧
        ∫⁻ x in Ω, W (w.grad x) ≤ Ifun p Ω W (us n) + ε n := by
      intro n
      by_cases htop : Ifun p Ω W (us n) = ⊤
      · exact ⟨v, by simp, by rw [htop, top_add]; exact le_top⟩
      · have hlt : Ifun p Ω W (us n) < Ifun p Ω W (us n) + ε n :=
          ENNReal.lt_add_right htop (hε0 n)
        obtain ⟨w, hw⟩ := iInf_lt_iff.1 hlt
        obtain ⟨hwe, hwl⟩ := iInf_lt_iff.1 hw
        exact ⟨w, (eLpNorm_congr_ae (hwe.sub EventuallyEq.rfl)).le, hwl.le⟩
    choose w hw1 hw2 using hrep
    have hwconv : Tendsto (fun n => eLpNorm ((w n).toFun - v.toFun) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
        (fun _ => bot_le) hw1
    have hεt : Tendsto ε atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    calc relaxW1p p Ω W v ≤ liminf (fun n => ∫⁻ x in Ω, W ((w n).grad x)) atTop :=
          iInf_le_of_le w (iInf_le_of_le hwconv le_rfl)
      _ ≤ liminf (fun n => Ifun p Ω W (us n) + ε n) atTop :=
          liminf_le_liminf (Eventually.of_forall hw2)
      _ = liminf (fun n => Ifun p Ω W (us n)) atTop :=
          ENNReal.liminf_add_of_right_tendsto_zero hεt _











theorem th_main_W1p [NeZero N] [NeZero m] {p c C : ℝ} (hp : 1 < p) {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {W : Mat m N → ℝ≥0∞} (hWm : Measurable W)
    (hW : HypHWith p c C W) (v : Soboxmeasures.W1p N m (ENNReal.ofReal p) Ω) :
    Ibar p Ω W v.toFun = ∫⁻ x in Ω, QW W (v.grad x) := by
  rw [Ibar_W1p, relaxW1p_eq_QW hp hΩo hΩb hWm hW]



end DacorognaRelax


end BenBelgacemBennequin
