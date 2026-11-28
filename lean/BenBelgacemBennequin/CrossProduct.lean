import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

/-!
# Euclidean cross product for the quantitative smoothing argument

All norms in this module are Euclidean norms. The module does not yet
prove the Ben Belgacem–Bennequin approximation theorem.
-/

namespace BenBelgacemBennequin

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The algebraic cross product transported to Euclidean three-space. -/
def cross (u v : E3) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

@[simp] theorem cross_add_left (u v w : E3) :
    cross (u + v) w = cross u w + cross v w := by
  simp [cross]

@[simp] theorem cross_add_right (u v w : E3) :
    cross u (v + w) = cross u v + cross u w := by
  simp [cross]

@[simp] theorem cross_smul_left (a : ℝ) (u v : E3) :
    cross (a • u) v = a • cross u v := by
  simp [cross]

@[simp] theorem cross_smul_right (a : ℝ) (u v : E3) :
    cross u (a • v) = a • cross u v := by
  simp [cross]

@[simp] theorem cross_self (u : E3) : cross u u = 0 := by
  simp [cross, _root_.cross_self]

@[simp] theorem cross_zero_left (u : E3) : cross 0 u = 0 := by simp [cross]
@[simp] theorem cross_zero_right (u : E3) : cross u 0 = 0 := by simp [cross]

theorem cross_swap (u v : E3) : cross v u = -cross u v := by
  have h := congrArg (WithLp.toLp 2) (_root_.cross_anticomm (WithLp.ofLp u) (WithLp.ofLp v))
  simpa only [WithLp.toLp_neg, cross] using h.symm

/-- Euclidean Gram determinant formula for the cross product. -/
theorem norm_cross_sq (u v : E3) :
    ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (cross u v),
    ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v]
  simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [_root_.cross_dot_cross, dotProduct_comm (WithLp.ofLp u) (WithLp.ofLp v), sq]

/-- Two nonzero orthogonal vectors have a nonzero cross product. -/
theorem cross_ne_zero_of_orthogonal {u v : E3} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinner : inner ℝ u v = 0) : cross u v ≠ 0 := by
  have hp : 0 < ‖cross u v‖ ^ 2 := by
    rw [norm_cross_sq, hinner, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))
  intro hz
  simp [hz] at hp

/-- Euclidean area is at most the product of the two edge lengths. -/
theorem norm_cross_le (u v : E3) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [cross, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sin_le_one _)

/-- Bilinear realization of the Euclidean cross product. -/
def crossLinearMap : E3 →ₗ[ℝ] E3 →ₗ[ℝ] E3 :=
  LinearMap.mk₂ ℝ cross cross_add_left cross_smul_left cross_add_right cross_smul_right

/-- Continuous bilinear realization, with bound one. -/
noncomputable def crossCLM : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  crossLinearMap.mkContinuous₂ 1 (by
    intro u v
    simpa [crossLinearMap] using norm_cross_le u v)

@[simp] theorem crossCLM_apply (u v : E3) : crossCLM u v = cross u v := rfl

theorem continuous_cross : Continuous (fun p : E3 × E3 => cross p.1 p.2) :=
  crossCLM.isBoundedBilinearMap.continuous

/-- A scalar perturbation preserves a quantitative norm lower bound.
This is the estimate used in the logarithmic radial interpolation. -/
theorem norm_add_smul_lower_bound {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E} {m M a : ℝ}
    (hu : m ≤ ‖u‖) (hv : ‖v‖ ≤ M) (ha : |a| * M ≤ m / 2) :
    m / 2 ≤ ‖u + a • v‖ := by
  have hpert : ‖a • v‖ ≤ m / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg a)).trans ha
  have htriangle := norm_le_norm_add_norm_sub (u + a • v) u
  have hdifference : u + a • v - u = a • v := by abel
  rw [hdifference] at htriangle
  linarith

/-- Uniform nondegeneracy of the perturbed radial/angular tangent pair.
This lemma is pointwise: existence of the homotopy and the radial cutoff
is not asserted here. -/
theorem cross_perturbation_lower_bound {u v w : E3} {m M a : ℝ}
    (hu : m ≤ ‖cross u w‖) (hv : ‖cross v w‖ ≤ M)
    (ha : |a| * M ≤ m / 2) :
    m / 2 ≤ ‖cross (u + a • v) w‖ := by
  rw [cross_add_left, cross_smul_left]
  exact norm_add_smul_lower_bound hu hv ha

end BenBelgacemBennequin
