import BenBelgacemBennequin.RankOne

/-!
# Radial and angular frames in the Euclidean parameter plane

The area vector in the frame `(x, J x)` is `‖x‖²` times its value in the
standard frame. This avoids choosing a branch of the polar angle.
-/

namespace BenBelgacemBennequin

open Matrix

theorem plane_vector_expansion (x : E2) :
    x = x 0 • basisVector 0 + x 1 • basisVector 1 := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [basisVector]

theorem linear_apply_plane_expansion (A : E2 →L[ℝ] E3) (x : E2) :
    A x = x 0 • A (basisVector 0) + x 1 • A (basisVector 1) := by
  conv_lhs => rw [plane_vector_expansion x]
  rw [map_add, map_smul, map_smul]

/-- Counterclockwise rotation by a quarter turn, as a linear map. -/
def quarterTurnLinear : E2 →ₗ[ℝ] E2 where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp

/-- Counterclockwise rotation as a continuous linear map. -/
noncomputable def quarterTurn : E2 →L[ℝ] E2 := quarterTurnLinear.toContinuousLinearMap

@[simp] theorem quarterTurn_apply_zero (x : E2) : quarterTurn x 0 = -x 1 := rfl
@[simp] theorem quarterTurn_apply_one (x : E2) : quarterTurn x 1 = x 0 := rfl

theorem norm_sq_plane (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

theorem norm_quarterTurn (x : E2) : ‖quarterTurn x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_plane, norm_sq_plane]
  simp [add_comm]

/-- Exact change of the area vector from the standard basis to a radial
vector and its quarter turn. -/
theorem cross_radial_frame (A : E2 →L[ℝ] E3) (x : E2) :
    cross (A x) (A (quarterTurn x)) = ‖x‖ ^ 2 • areaVector A := by
  rw [linear_apply_plane_expansion A x, linear_apply_plane_expansion A (quarterTurn x)]
  simp only [quarterTurn_apply_zero, quarterTurn_apply_one, cross_add_left,
    cross_add_right, cross_smul_left, cross_smul_right, cross_self,
    smul_zero, zero_add, add_zero]
  rw [cross_swap (A (basisVector 0)) (A (basisVector 1))]
  simp only [smul_neg, smul_smul, areaVector, norm_sq_plane]
  module

/-- Nondegeneracy can be checked in the radial/angular frame at any
nonzero point. -/
theorem areaVector_ne_zero_iff_radial_frame (A : E2 →L[ℝ] E3) {x : E2} (hx : x ≠ 0) :
    areaVector A ≠ 0 ↔ cross (A x) (A (quarterTurn x)) ≠ 0 := by
  rw [cross_radial_frame]
  constructor
  · intro h
    exact smul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)) h
  · intro h
    exact (smul_ne_zero_iff.mp h).2

end BenBelgacemBennequin
