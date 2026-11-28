import BenBelgacemBennequin.IntroConvex

/-!
# Zero average gradient for Lipschitz zero-boundary correctors

The weak-gradient integration-by-parts theorem from Homogenization gives the mean-zero
identity needed in periodic recovery constructions.
-/

open MeasureTheory
open Set
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

/-- A `W1inf0` corrector on the unit cube has zero mean gradient. -/
theorem integral_fderiv_eq_zero_of_mem_W1inf0_unitCube {m N : ℕ}
    {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) :
    ∫ y in unitCube N, fderiv ℝ φ y = 0 := by
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  have hu := mem_W1p0_of_mem_W1inf0 hφ
  have hUo : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center]
    exact isOpen_cube 1 _
  have hUb : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le,
        fun i => (hy i (mem_univ i)).2.le⟩
  have hUf : volume (frontier (unitCube N)) = 0 := by
    rw [unitCube_eq_cube_one_center]
    exact volume_frontier_cube 1 _
  exact Homogenization.W1p0.integral_grad_eq_zero hUo hUb hUf hu

/-- Adding a constant matrix to a zero-boundary gradient does not change its cell average. -/
theorem integral_add_fderiv_eq_const_mul_volume_unitCube {m N : ℕ}
    {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) (F : Mat m N) :
    ∫ y in unitCube N, F + fderiv ℝ φ y = (volume (unitCube N)).toReal • F := by
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  have hu := mem_W1p0_of_mem_W1inf0 hφ
  have hUb : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le,
        fun i => (hy i (mem_univ i)).2.le⟩
  letI : IsFiniteMeasure (volume.restrict (unitCube N)) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have huInt : Integrable (fun y => fderiv ℝ φ y) (volume.restrict (unitCube N)) :=
    (hu.2.2.1.restrict (unitCube N)).integrable (by norm_num)
  rw [integral_add (integrable_const F) huInt,
    integral_fderiv_eq_zero_of_mem_W1inf0_unitCube hφ, add_zero,
    integral_const, measureReal_restrict_apply_univ]
  simp [Measure.real]

end

end BenBelgacemBennequin
