import BenBelgacemBennequin.EdgeWidth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Choosing the edge-band opening below one third of a positive mesh angle. -/
namespace BenBelgacemBennequin

/-- The coefficient `c` for the edge diamonds can be chosen so that their
opening angle is less than one third of the smallest mesh angle. -/
theorem exists_edge_width_coefficient {αmin : ℝ} (hα : 0 < αmin) :
    ∃ c : ℝ, 0 < c ∧ Real.arctan c < αmin / 3 := by
  have hopen : IsOpen {c : ℝ | Real.arctan c < αmin / 3} :=
    isOpen_lt Real.continuous_arctan continuous_const
  have hzero : (0 : ℝ) ∈ {c : ℝ | Real.arctan c < αmin / 3} := by
    simp [Real.arctan_zero]
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  refine ⟨r / 2, by linarith, ?_⟩
  apply hball
  change dist (r / 2) 0 < r
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

end BenBelgacemBennequin
