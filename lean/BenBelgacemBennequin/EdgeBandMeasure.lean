import BenBelgacemBennequin.DiskMeasure
import BenBelgacemBennequin.EdgeWidth

/-! Area estimates for straight coordinate strips containing the smoothed bands. -/
namespace BenBelgacemBennequin

open MeasureTheory Set
open scoped ENNReal

/-- The varying-width band lies inside a fixed strip of half-width `2cε`. -/
theorem edge_band_subset_strip {c ε ℓ : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < ℓ ∧ |x.2| < edgeWidth c ε ℓ x.1} ⊆
      Icc (0 : ℝ) ℓ ×ˢ Icc (-(2 * c * ε)) (2 * c * ε) := by
  intro x hx
  have hw := edgeWidth_le (ℓ := ℓ) (x := x.1) hc hε
  constructor
  · exact ⟨hx.1.le, hx.2.1.le⟩
  · have habs := abs_le.mp (le_of_lt hx.2.2)
    constructor <;> nlinarith [mul_nonneg hc hε.le]

/-- The area of a smoothed coordinate band is at most `4c ε ℓ`. -/
theorem volume_edge_band_le {c ε ℓ : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    volume {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < ℓ ∧
      |x.2| < edgeWidth c ε ℓ x.1} ≤
      ENNReal.ofReal (4 * c * ε * ℓ) := by
  calc
    volume {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < ℓ ∧
        |x.2| < edgeWidth c ε ℓ x.1} ≤
        volume (Icc (0 : ℝ) ℓ ×ˢ Icc (-(2 * c * ε)) (2 * c * ε)) :=
      measure_mono (edge_band_subset_strip hc hε)
    _ = ENNReal.ofReal (4 * c * ε * ℓ) := by
      rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      simp only [sub_zero, sub_neg_eq_add]
      rw [show 2 * c * ε + 2 * c * ε = 4 * c * ε by ring]
      rw [← ENNReal.ofReal_mul' (by positivity : 0 ≤ 4 * c * ε)]
      congr 1
      ring

end BenBelgacemBennequin
