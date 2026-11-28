import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.RelaxTheorem

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/










open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}



def AdmissibleSequence {p : ℝ≥0∞} {Ω : Set (Sp N)} (O : Set (Sp N))
    (u : W1p N m p Ω) (ν : VectorMeasure (Sp N) (Rl l))
    (us : ℕ → W1p N m p Ω) (νn : ℕ → VectorMeasure (Sp N) (Rl l)) : Prop :=
  (∀ n, SupportedIn (νn n) Ω) ∧
    Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νn n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ)))


noncomputable def relaxedI {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (f : Sp N → Mat m N → Rl l → ℝ≥0∞) (u : W1p N m p Ω)
    (ν : VectorMeasure (Sp N) (Rl l)) (O : Set (Sp N)) : ℝ≥0∞ :=
  ⨅ (us : ℕ → W1p N m p Ω) (νn : ℕ → VectorMeasure (Sp N) (Rl l))
    (_ : AdmissibleSequence O u ν us νn), liminf (fun n => Ieps f (us n) (νn n) O) atTop



theorem Iminus_le_relaxedI {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (f : Sp N → Mat m N → Rl l → ℝ≥0∞) (u : W1p N m p Ω)
    (ν : VectorMeasure (Sp N) (Rl l)) (O : Set (Sp N)) :
    Iminus (fun _ => f) u ν O ≤ relaxedI f u ν O := by
  refine le_iInf fun us => le_iInf fun νn => le_iInf fun hadm => ?_
  obtain ⟨hsupp, hLp, hweak⟩ := hadm
  let κ : ℝ → ℕ := fun ε => ⌊ε⁻¹⌋₊
  have hκ : Tendsto κ (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have hfamily : AdmissibleFamily O u ν (fun ε => us (κ ε)) (fun ε => νn (κ ε)) :=
    ⟨fun ε _ => hsupp _, hLp.comp hκ, fun φ hφ => (hweak φ hφ).comp hκ⟩
  have hle : Iminus (fun _ => f) u ν O ≤
      liminf (fun ε => Ieps f (us (κ ε)) (νn (κ ε)) O) (𝓝[>] 0) := by
    unfold Iminus
    exact iInf_le_of_le (fun ε => us (κ ε))
      (iInf_le_of_le (fun ε => νn (κ ε)) (iInf_le_of_le hfamily le_rfl))
  refine hle.trans ?_
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), ?_⟩
    exact Eventually.of_forall fun n => by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
  have h := hseq.liminf_le_liminf_comp
    (u := fun ε => Ieps f (us (κ ε)) (νn (κ ε)) O)
  have hκseq : ∀ n : ℕ, κ (1 / ((n : ℝ) + 1)) = n + 1 := by
    intro n
    dsimp [κ]
    rw [one_div, inv_inv, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp,
      Nat.floor_natCast]
  have h' : liminf (fun ε => Ieps f (us (κ ε)) (νn (κ ε)) O) (𝓝[>] 0) ≤
      liminf (fun n => Ieps f (us (n + 1)) (νn (n + 1)) O) atTop := by
    simpa only [Function.comp_def, hκseq] using h
  exact h'.trans_eq (liminf_nat_add (fun n => Ieps f (us n) (νn n) O) 1)


theorem relaxedI_le_Iminus [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω (fun _ => f))
    {O : Set (Sp N)} (hOo : IsOpen O) (hOΩ : O ⊆ Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) :
    relaxedI f u ν O ≤ Iminus (fun _ => f) u ν O := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hηR : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨εs, us, νn, gn, Θ, νbar, hεpos, hεs, hsupp, hLp, hweak, hgn, henergy,
    hfin, hΘfin, hνbarfin, hΘ, hνbar, hbd, -, -⟩ :=
    lower_bound_global hΩo hΩb hgrowth hOo hOΩ u hdec hηR
  have hadm : AdmissibleSequence O u ν us νn := ⟨hsupp, hLp, hweak⟩
  have hle : relaxedI f u ν O ≤ liminf (fun n => Ieps f (us n) (νn n) O) atTop :=
    iInf_le_of_le us (iInf_le_of_le νn (iInf_le_of_le hadm le_rfl))
  refine hle.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans ?_)
  simpa using limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall henergy)


theorem Iminus_eq_relaxedI [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω (fun _ => f))
    {O : Set (Sp N)} (hOo : IsOpen O) (hOΩ : O ⊆ Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) :
    Iminus (fun _ => f) u ν O = relaxedI f u ν O :=
  le_antisymm (Iminus_le_relaxedI f u ν O)
    (relaxedI_le_Iminus hΩo hΩb hgrowth hOo hOΩ u hdec)







































end Soboxmeasures


end BenBelgacemBennequin
