import BenBelgacemBennequin.RegularMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Closed regular curves obtained by integrating centered unit directions

A continuous nonconstant periodic field of unit vectors produces a C¹
periodic curve with nowhere-zero derivative after subtracting its mean.
This does not yet construct a homotopy between arbitrary plane curves.
-/

namespace BenBelgacemBennequin

open Set MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Primitive of the unit-direction field after subtracting its mean
over one period. -/
noncomputable def centeredPrimitive (q : ℝ → E) (P θ : ℝ) : E :=
  ∫ t in (0 : ℝ)..θ, q t - intervalMean q 0 P

theorem hasDerivAt_centeredPrimitive {q : ℝ → E} (hq : Continuous q) (P θ : ℝ) :
    HasDerivAt (centeredPrimitive q P) (q θ - intervalMean q 0 P) θ := by
  have hc : Continuous (fun t => q t - intervalMean q 0 P) := hq.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt

theorem deriv_centeredPrimitive {q : ℝ → E} (hq : Continuous q) (P θ : ℝ) :
    deriv (centeredPrimitive q P) θ = q θ - intervalMean q 0 P :=
  (hasDerivAt_centeredPrimitive hq P θ).deriv

theorem contDiff_centeredPrimitive {q : ℝ → E} (hq : Continuous q) (P : ℝ) :
    ContDiff ℝ 1 (centeredPrimitive q P) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun θ => (hasDerivAt_centeredPrimitive hq P θ).differentiableAt, ?_⟩
  have heq : deriv (centeredPrimitive q P) = fun θ => q θ - intervalMean q 0 P :=
    funext (deriv_centeredPrimitive hq P)
  rw [heq]
  exact hq.sub continuous_const

omit [CompleteSpace E] in
@[simp] theorem centeredPrimitive_zero (q : ℝ → E) (P : ℝ) : centeredPrimitive q P 0 = 0 := by
  simp [centeredPrimitive]

theorem centeredPrimitive_at_period {q : ℝ → E} (hq : Continuous q) {P : ℝ} (hP : 0 < P) :
    centeredPrimitive q P P = 0 :=
  integral_centered_field hP (hq.intervalIntegrable _ _)

theorem periodic_centeredPrimitive {q : ℝ → E} (hq : Continuous q) {P : ℝ}
    (hP : 0 < P) (hperiod : Function.Periodic q P) :
    Function.Periodic (centeredPrimitive q P) P := by
  have hc : Continuous (fun t => q t - intervalMean q 0 P) := hq.sub continuous_const
  have hp : Function.Periodic (fun t => q t - intervalMean q 0 P) P := by
    intro θ
    change q (θ + P) - intervalMean q 0 P = q θ - intervalMean q 0 P
    rw [hperiod θ]
  intro θ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 θ) (hc.intervalIntegrable θ (θ + P))
  have hshift := hp.intervalIntegral_add_eq θ 0
  simp only [zero_add] at hshift
  have hzero := integral_centered_field hP (hq.intervalIntegrable 0 P)
  change (∫ t in (0 : ℝ)..θ + P, q t - intervalMean q 0 P) =
    ∫ t in (0 : ℝ)..θ, q t - intervalMean q 0 P
  rw [← hsplit, hshift, hzero, add_zero]

theorem deriv_centeredPrimitive_ne_zero {q : ℝ → E} (hq : Continuous q)
    {P : ℝ} (hP : 0 < P) (hnorm : ∀ θ, ‖q θ‖ = 1)
    (hnonconstant : ∃ s ∈ Icc (0 : ℝ) P, ∃ t ∈ Icc (0 : ℝ) P, q s ≠ q t) (θ : ℝ) :
    deriv (centeredPrimitive q P) θ ≠ 0 := by
  rw [deriv_centeredPrimitive hq]
  intro hz
  have heq := sub_eq_zero.mp hz
  have hmean := norm_intervalMean_lt_one hP hq.continuousOn (fun t _ => hnorm t) hnonconstant
  rw [← heq, hnorm θ] at hmean
  exact (lt_irrefl 1) hmean

/-- A continuous nonconstant periodic unit field gives an actual closed
regular C¹ curve. -/
theorem centeredPrimitive_regular_closed {q : ℝ → E} (hq : Continuous q)
    {P : ℝ} (hP : 0 < P) (hperiod : Function.Periodic q P) (hnorm : ∀ θ, ‖q θ‖ = 1)
    (hnonconstant : ∃ s ∈ Icc (0 : ℝ) P, ∃ t ∈ Icc (0 : ℝ) P, q s ≠ q t) :
    ContDiff ℝ 1 (centeredPrimitive q P) ∧
      Function.Periodic (centeredPrimitive q P) P ∧
      (∀ θ, deriv (centeredPrimitive q P) θ ≠ 0) :=
  ⟨contDiff_centeredPrimitive hq P, periodic_centeredPrimitive hq hP hperiod,
    deriv_centeredPrimitive_ne_zero hq hP hnorm hnonconstant⟩

end BenBelgacemBennequin
