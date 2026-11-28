import Mathlib.Topology.Instances.ENNReal.Lemmas

import BenBelgacemBennequin.Scaling
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lp estimates for bounded modifications on shrinking sets

The analytic estimate underlying the Sobolev convergence of the vertex
modifications: an Lp-bounded field supported in a set of vanishing measure
has vanishing Lp seminorm. This file isolates and proves the scalar integral
estimate used for values and gradients.
-/

namespace BenBelgacemBennequin

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A nonnegative measurable function bounded by `C^p` and supported in `s`
has integral at most `C^p` times the measure of `s`. -/
theorem lintegral_rpow_le_const_mul_measure {g : α → ℝ≥0∞} {s : Set α}
    (hs : MeasurableSet s) (hg : ∀ x, x ∉ s → g x = 0)
    {C : ℝ≥0∞} {p : ℝ} (_hC : C ≠ ∞) (_hp : 0 < p)
    (hbound : ∀ x, g x ≤ C ^ (p)) :
    ∫⁻ x, g x ∂μ ≤ C ^ (p) * μ s := by
  calc
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, s.indicator (fun _ => C ^ (p)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx]
        exact hbound x
      · simp [hg x hx]
    _ = C ^ (p) * μ s := by
      rw [lintegral_indicator hs]
      simp


/-- In the Euclidean parameter plane, balls have area πr². -/
theorem volume_ball_E2 (x : E2) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  exact EuclideanSpace.volume_ball_fin_two x r

/-- The area of Euclidean balls in the parameter plane tends to zero with
their radius. -/
theorem tendsto_volume_ball_E2_zero {ι : Type*} {l : Filter ι} (x : E2)
    {r : ι → ℝ} (hr : Filter.Tendsto r l (nhds 0)) :
    Filter.Tendsto (fun i => volume (Metric.ball x (r i))) l (nhds 0) := by
  have hreal : Filter.Tendsto (fun i => ENNReal.ofReal (r i)) l
      (nhds (0 : ℝ≥0∞)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    change Filter.Tendsto (fun i => ENNReal.ofReal (r i)) l
      (nhds (ENNReal.ofReal 0)) at h
    simpa using h
  have hsqMul := ENNReal.Tendsto.mul hreal (Or.inr (by simp : (0 : ℝ≥0∞) ≠ ∞))
    hreal (Or.inr (by simp : (0 : ℝ≥0∞) ≠ ∞))
  have hsquare : Filter.Tendsto (fun i => ENNReal.ofReal (r i) ^ 2) l
      (nhds (0 : ℝ≥0∞)) := by
    convert hsqMul using 1 <;> simp [pow_two]
  have hmul : Filter.Tendsto
      (fun i => ENNReal.ofReal (r i) ^ 2 * ENNReal.ofReal Real.pi) l
      (nhds ((0 : ℝ≥0∞) * ENNReal.ofReal Real.pi)) :=
    ENNReal.Tendsto.mul hsquare
      (Or.inr (ENNReal.ofReal_ne_top (r := Real.pi))) tendsto_const_nhds
      (Or.inr (by simp : (0 : ℝ≥0∞) ≠ ∞))
  have hvol : (fun i => volume (Metric.ball x (r i))) =
      (fun i => ENNReal.ofReal (r i) ^ 2 * ENNReal.ofReal Real.pi) := by
    funext i
    rw [volume_ball_E2]
  rw [hvol]
  simpa only [zero_mul] using hmul

/-- A uniformly bounded difference supported in `s` has an `Lp`
seminorm bounded by its uniform bound times the measure factor. -/
theorem eLpNorm_sub_le_of_dist_bdd_on_support
    {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : p ≠ ∞)
    {s : Set α} (hs : MeasurableSet s) {f g : α → F} {C : ℝ}
    (hC : 0 ≤ C) (hfg : ∀ x, dist (f x) (g x) ≤ C)
    (hsf : Function.support f ⊆ s) (hsg : Function.support g ⊆ s) :
    eLpNorm (f - g) p μ ≤ ENNReal.ofReal C * μ s ^ (1 / p.toReal) := by
  exact eLpNorm_sub_le_of_dist_bdd μ hp hs hC hfg hsf hsg

/-- Positive powers preserve convergence of ENNReal measures to zero. -/
theorem tendsto_measure_rpow_zero {ι : Type*} {l : Filter ι} {s : ι → Set α}
    (hμ : Filter.Tendsto (fun i => μ (s i)) l (nhds (0 : ℝ≥0∞)))
    {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun i => μ (s i) ^ p) l (nhds (0 : ℝ≥0∞)) := by
  have hpow := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hμ
  change Filter.Tendsto (fun i => μ (s i) ^ p) l (nhds ((0 : ℝ≥0∞) ^ p)) at hpow
  simpa only [ENNReal.zero_rpow_of_pos hp] using hpow

/-- Uniformly bounded perturbations whose supports have vanishing measure
converge to zero in every finite `Lp` seminorm with positive exponent. -/
theorem tendsto_eLpNorm_sub_zero_of_vanishing_support
    {ι : Type*} {l : Filter ι} {s : ι → Set α}
    {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hp_pos : 0 < p.toReal) (hμ : Filter.Tendsto (fun i => μ (s i)) l
      (nhds (0 : ℝ≥0∞)))
    {f g : ι → α → F} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i, MeasurableSet (s i))
    (hfg : ∀ i x, dist (f i x) (g i x) ≤ C)
    (hsf : ∀ i, Function.support (f i) ⊆ s i)
    (hsg : ∀ i, Function.support (g i) ⊆ s i) :
    Filter.Tendsto (fun i => eLpNorm (f i - g i) p μ) l (nhds (0 : ℝ≥0∞)) := by
  have hpow := tendsto_measure_rpow_zero hμ (one_div_pos.mpr hp_pos)
  have hbound : Filter.Tendsto
      (fun i => ENNReal.ofReal C * μ (s i) ^ (1 / p.toReal)) l
      (nhds (0 : ℝ≥0∞)) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hpow (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hbound ε hε] with i hi
  exact (eLpNorm_sub_le_of_dist_bdd_on_support hp (hs i) hC
    (fun x => hfg i x) (hsf i) (hsg i)).trans hi

/-- Difference-form concentration: only the support of `f i - g i` is
required to lie in the shrinking set. -/
theorem tendsto_eLpNorm_sub_zero_of_difference_support
    {ι : Type*} {l : Filter ι} {s : ι → Set α}
    {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hp_pos : 0 < p.toReal) (hμ : Filter.Tendsto (fun i => μ (s i)) l
      (nhds (0 : ℝ≥0∞)))
    {f g : ι → α → F} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i, MeasurableSet (s i))
    (hfg : ∀ i x, ‖f i x - g i x‖ ≤ C)
    (hsfg : ∀ i, Function.support (f i - g i) ⊆ s i) :
    Filter.Tendsto (fun i => eLpNorm (f i - g i) p μ) l
      (nhds (0 : ℝ≥0∞)) := by
  have h := tendsto_eLpNorm_sub_zero_of_vanishing_support hp hp_pos hμ hC hs
    (f := f - g) (g := fun _ _ => (0 : F))
    (fun i x => by simpa [dist_eq_norm] using hfg i x) hsfg (fun _ => by simp)
  have hEq : (fun i => eLpNorm (f i - g i - (fun _ => (0 : F))) p μ) =
      (fun i => eLpNorm (f i - g i) p μ) := by
    funext i
    congr 1
    ext x
    simp
  rw [← hEq]
  exact h

/-- Apply the concentration estimate to perturbations supported in shrinking
Euclidean balls, as in a local modification near a vertex. -/
theorem tendsto_eLpNorm_sub_zero_of_vanishing_ball_support
    {ι : Type*} {l : Filter ι} (x : E2) {r : ι → ℝ}
    (hr : Filter.Tendsto r l (nhds 0))
    {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hp_pos : 0 < p.toReal) {f g : ι → E2 → F} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ i y, dist (f i y) (g i y) ≤ C)
    (hsf : ∀ i, Function.support (f i) ⊆ Metric.ball x (r i))
    (hsg : ∀ i, Function.support (g i) ⊆ Metric.ball x (r i)) :
    Filter.Tendsto (fun i => eLpNorm (f i - g i) p volume) l
      (nhds (0 : ℝ≥0∞)) := by
  apply tendsto_eLpNorm_sub_zero_of_vanishing_support hp hp_pos
    (tendsto_volume_ball_E2_zero x hr) hC
    (fun _ => Metric.isOpen_ball.measurableSet) hfg hsf hsg


end BenBelgacemBennequin
