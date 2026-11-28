import BenBelgacemBennequin.ConcentrationLp

/-! Measure bound for the finite union of vertex disks. -/
namespace BenBelgacemBennequin

open MeasureTheory
open scoped ENNReal

/-- The union of finitely many equal-radius vertex disks has area at most the
sum of their individual areas. -/
theorem volume_vertex_disks_le {ι : Type*} [DecidableEq ι]
    (V : Finset ι) (center : ι → E2) (r : ℝ) :
    volume (⋃ i ∈ V, Metric.ball (center i) r) ≤
      ∑ i ∈ V, ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  calc
    volume (⋃ i ∈ V, Metric.ball (center i) r) ≤
        ∑ i ∈ V, volume (Metric.ball (center i) r) :=
      measure_biUnion_finset_le V (fun i => Metric.ball (center i) r)
    _ = ∑ i ∈ V, ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
      simp only [volume_ball_E2]

/-- For a fixed finite vertex set, the total area of shrinking disks tends
to zero. -/
theorem tendsto_volume_vertex_disks_zero {ι β : Type*} [DecidableEq ι]
    {l : Filter β} (V : Finset ι) (center : ι → E2)
    {r : β → ℝ} (hr : Filter.Tendsto r l (nhds 0)) :
    Filter.Tendsto (fun n => volume (⋃ i ∈ V, Metric.ball (center i) (r n)))
      l (nhds (0 : ℝ≥0∞)) := by
  have hsum : Filter.Tendsto
      (fun n => ∑ i ∈ V, volume (Metric.ball (center i) (r n)))
      l (nhds (0 : ℝ≥0∞)) := by
    simpa using tendsto_finsetSum V
      (fun i _ => tendsto_volume_ball_E2_zero (center i) hr)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hsum ε hε] with n hn
  exact (measure_biUnion_finset_le V
    (fun i => Metric.ball (center i) (r n))).trans hn

end BenBelgacemBennequin
