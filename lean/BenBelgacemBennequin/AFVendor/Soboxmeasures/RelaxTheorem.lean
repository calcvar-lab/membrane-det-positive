import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.LowerBoundGlobal

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/





























open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}

theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  calc ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal)
      ≤ ENNReal.ofReal (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
        ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)
    _ = _ := ENNReal.ofReal_toReal hf.lintegral_lt_top.ne



theorem ae_eq_of_sandwich {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a f : α → ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} (hh : ∀ n, AEMeasurable (h n) μ)
    (haf : ∀ᵐ x ∂μ, a x ≤ f x) (hfh : ∀ n, ∀ᵐ x ∂μ, f x ≤ h n x) (hafin : ∫⁻ x, a x ∂μ ≠ ⊤)
    (hint : ∀ n : ℕ, ∫⁻ x, h n x ∂μ ≤ ∫⁻ x, a x ∂μ + ENNReal.ofReal (1 / ((n : ℝ) + 1))) :
    f =ᵐ[μ] a := by
  set H : α → ℝ≥0∞ := fun x => ⨅ n, h n x with hH_def
  have hHm : AEMeasurable H μ := AEMeasurable.iInf hh
  have hfH : ∀ᵐ x ∂μ, f x ≤ H x := by
    filter_upwards [ae_all_iff.2 hfh] with x hx using le_iInf hx
  have haH : a ≤ᵐ[μ] H := by
    filter_upwards [haf, hfH] with x h1 h2 using h1.trans h2
  have hHle : ∫⁻ x, H x ∂μ ≤ ∫⁻ x, a x ∂μ := by
    have hT : Tendsto (fun n : ℕ => ∫⁻ x, a x ∂μ + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (∫⁻ x, a x ∂μ + ENNReal.ofReal 0)) := tendsto_const_nhds.add
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [ENNReal.ofReal_zero, add_zero] at hT
    exact ge_of_tendsto' hT fun n =>
      (lintegral_mono fun x => iInf_le (fun k => h k x) n).trans (hint n)
  have hHa := ae_eq_of_ae_le_of_lintegral_le haH hafin hHm hHle
  filter_upwards [haf, hfH, hHa] with x h1 h2 h3
  exact le_antisymm (h2.trans h3.symm.le) h1









































































































end Soboxmeasures


end BenBelgacemBennequin
