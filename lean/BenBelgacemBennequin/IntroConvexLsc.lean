import BenBelgacemBennequin.IntroConvex
import Homogenization.EnvelopeGrowth

/-!
# Jensen for lower-semicontinuous convex integrands

The cited Homogenization argument also handles boundary points of the effective domain when
the integrand is lower semicontinuous and its effective domain has nonempty interior containing
the origin. We record this useful conditional variant separately from the exact target.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- Jensen's inequality for the full `W1inf0` test class when the integrand is lower
semicontinuous and has the origin in the interior of its effective domain. -/
theorem convex_integral_inequality_of_mem_W1inf0_of_lsc
    {W : Mat m N → ℝ≥0∞} (hW : IsConvexW W) (hWlsc : LowerSemicontinuous W)
    (h0 : (0 : Mat m N) ∈ interior (Homogenization.dom W)) (F : Mat m N)
    {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) :
    W F ≤ ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  have hU : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le,
        fun i => (hy i (mem_univ i)).2.le⟩
  have hfront : volume (frontier (unitCube N)) = 0 := by
    rw [unitCube_eq_cube_one_center N]
    exact volume_frontier_cube 1 _
  have hUo : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center N]
    exact isOpen_cube 1 _
  have hvol : volume (unitCube N) = 1 := by
    rw [unitCube_eq_cube_one_center N, volume_cube]
    simp
  have h := (isConvexW_to_convexENN hW).volume_mul_le_lintegral_W1p0_of_lsc
    hWlsc h0 hUo hU hfront (by rw [hvol]; simp)
    (mem_W1p0_of_mem_W1inf0 hφ) F
  simpa [hvol] using h

/-- A lower-semicontinuous convex integrand whose domain contains a neighborhood of zero is
quasiconvex for the zero-boundary Lipschitz tests of `IntroStatement`. -/
theorem convex_imp_quasiconvex_of_lsc_of_zero_interior :
    ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), Measurable W → IsConvexW W →
      LowerSemicontinuous W →
      (0 : Mat m N) ∈ interior (Homogenization.dom W) → IsQuasiconvex W := by
  intro m N W _hWm hWc hWlsc h0
  intro F φ hφ
  exact convex_integral_inequality_of_mem_W1inf0_of_lsc hWc hWlsc h0 F hφ

end

end BenBelgacemBennequin
