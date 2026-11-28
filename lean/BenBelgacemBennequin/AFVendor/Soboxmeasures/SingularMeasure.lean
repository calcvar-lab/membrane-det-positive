import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.PoincareWirtinger
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Splitting

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}


theorem lemme_mesure_singuliere [NeZero N] {p : ℝ} (hp : 1 ≤ p) {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (u : W1p N m (ENNReal.ofReal p) Ω) (σ : Measure (Sp N))
    (hσ : ∀ K, IsCompact K → K ⊆ Ω → σ K < ⊤) (hσs : σ ⟂ₘ volume) :
    ∀ᵐ x ∂(σ.restrict Ω), Tendsto (fun ρ =>
      (∫⁻ z in cube ρ x, ENNReal.ofReal (‖(⨍ y in cube ρ x, u.toFun y) - u.toFun z‖ ^ p)) /
        (ENNReal.ofReal (ρ ^ p) * σ (cube ρ x))) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  -- the finite measure `|∇u|ᵖ 𝓛_N⌊Ω`
  set lam : Measure (Sp N) :=
    (volume.restrict Ω).withDensity fun w => ENNReal.ofReal (‖u.grad w‖ ^ p) with hlam_def
  have hlamfin : IsFiniteMeasure lam := by
    refine ⟨?_⟩
    rw [hlam_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_ofReal_norm_rpow_eq hp0]
    exact ENNReal.rpow_lt_top_of_nonneg hp0.le u.memLp_grad.eLpNorm_lt_top.ne
  have hlamQ : ∀ {ρ : ℝ} {x : Sp N}, cube ρ x ⊆ Ω →
      lam (cube ρ x) = ∫⁻ w in cube ρ x, ENNReal.ofReal (‖u.grad w‖ ^ p) := by
    intro ρ x h
    rw [hlam_def, withDensity_apply _ (isOpen_cube ρ x).measurableSet,
      Measure.restrict_restrict (isOpen_cube ρ x).measurableSet, inter_eq_left.2 h]
  have hlamac : lam ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  refine ae_restrict_of_ball_cover hΩ σ fun c r hr hcr => ?_
  set B := ball c r with hB_def
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  have hBΩ : B ⊆ Ω := ball_subset_closedBall.trans hcr
  have hσB : IsFiniteMeasure (σ.restrict B) := isFiniteMeasure_restrict.2
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (hσ _ (isCompact_closedBall c r) hcr)).ne
  have hsing : lam ⟂ₘ σ.restrict B :=
    hσs.symm.mono_ac hlamac Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [ae_tendsto_rnDeriv_cube (σ.restrict B) lam,
    (Measure.rnDeriv_eq_zero _ _).2 hsing, ae_restrict_mem hBm] with x hx h0 hxB
  rw [h0, Pi.zero_apply] at hx
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 isOpen_ball x hxB
  have hup : Tendsto (fun ρ => ENNReal.ofReal (2 ^ N) *
      (lam (cube ρ x) / σ.restrict B (cube ρ x))) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 ^ N)) hx
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < δ :=
    nhdsWithin_le_nhds (eventually_lt_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hlt] with ρ hρ hρδ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have h2sub : cube (2 * ρ) x ⊆ B := by
    rw [cube_eq_ball (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
    exact (ball_subset_ball hρδ.le).trans hδB
  have hsub : cube ρ x ⊆ B :=
    (SubaddCube.cube_subset_cube (by linarith) x).trans h2sub
  have hPW := lintegral_norm_average_sub_rpow_le hp u.weak u.memLp u.memLp_grad hρ0
    (ρ' := 2 * ρ) (by linarith) x (h2sub.trans hBΩ)
  rw [← hlamQ (hsub.trans hBΩ)] at hPW
  rw [Measure.restrict_apply (isOpen_cube ρ x).measurableSet, inter_eq_left.2 hsub]
  have hc0 : ENNReal.ofReal (ρ ^ p) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  calc _ ≤ ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (ρ ^ p) * lam (cube ρ x) /
        (ENNReal.ofReal (ρ ^ p) * σ (cube ρ x)) := by gcongr
    _ = ENNReal.ofReal (2 ^ N) * (lam (cube ρ x) / σ (cube ρ x)) := by
        rw [mul_assoc, mul_div_assoc, ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]

end Soboxmeasures


end BenBelgacemBennequin
