import BenBelgacemBennequin.Scaling

/-!
# Area vectors under rank-one perturbations

A time-dependent deformation evaluated at a variable time has differential
`A + ℓ.smulRight v`. Its area vector has no quadratic error term, because
the cross product of `v` with itself vanishes.
-/

namespace BenBelgacemBennequin

/-- Oriented area vector of a differential in the standard parameter frame. -/
def areaVector (A : E2 →L[ℝ] E3) : E3 :=
  cross (A (basisVector 0)) (A (basisVector 1))

theorem norm_areaVector (A : E2 →L[ℝ] E3) : ‖areaVector A‖ = jacobian2Linear A := rfl

@[simp] theorem norm_basisVector (i : Fin 2) : ‖basisVector i‖ = 1 := by
  change ‖(PiLp.single 2 i (1 : ℝ) : E2)‖ = 1
  simp

/-- The linear error in the area vector for a rank-one perturbation. -/
def areaError (A : E2 →L[ℝ] E3) (ℓ : E2 →L[ℝ] ℝ) (v : E3) : E3 :=
  ℓ (basisVector 1) • cross (A (basisVector 0)) v +
    ℓ (basisVector 0) • cross v (A (basisVector 1))

theorem areaVector_rankOne_update (A : E2 →L[ℝ] E3) (ℓ : E2 →L[ℝ] ℝ) (v : E3) :
    areaVector (A + ℓ.smulRight v) = areaVector A + areaError A ℓ v := by
  simp only [areaVector, areaError, add_apply,
    ContinuousLinearMap.smulRight_apply, cross_add_left, cross_add_right,
    cross_smul_left, cross_smul_right, cross_self, smul_zero, add_zero]
  abel

/-- Operator-norm bound for the area error. -/
theorem norm_areaError_le (A : E2 →L[ℝ] E3) (ℓ : E2 →L[ℝ] ℝ) (v : E3) :
    ‖areaError A ℓ v‖ ≤ 2 * ‖A‖ * ‖ℓ‖ * ‖v‖ := by
  have hℓ (i : Fin 2) : |ℓ (basisVector i)| ≤ ‖ℓ‖ := by
    simpa only [Real.norm_eq_abs, norm_basisVector, mul_one] using ℓ.le_opNorm (basisVector i)
  have hA (i : Fin 2) : ‖A (basisVector i)‖ ≤ ‖A‖ := by
    simpa only [norm_basisVector, mul_one] using A.le_opNorm (basisVector i)
  have hb₀ : ‖ℓ (basisVector 1) • cross (A (basisVector 0)) v‖ ≤ ‖ℓ‖ * (‖A‖ * ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hℓ 1)
      ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right (hA 0) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  have hb₁ : ‖ℓ (basisVector 0) • cross v (A (basisVector 1))‖ ≤ ‖ℓ‖ * (‖v‖ * ‖A‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hℓ 0)
      ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_left (hA 1) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  calc
    ‖areaError A ℓ v‖ ≤
        ‖ℓ (basisVector 1) • cross (A (basisVector 0)) v‖ +
          ‖ℓ (basisVector 0) • cross v (A (basisVector 1))‖ := norm_add_le _ _
    _ ≤ ‖ℓ‖ * (‖A‖ * ‖v‖) + ‖ℓ‖ * (‖v‖ * ‖A‖) := add_le_add hb₀ hb₁
    _ = 2 * ‖A‖ * ‖ℓ‖ * ‖v‖ := by ring

/-- A sufficiently small rank-one perturbation preserves the positive
area bound. No immersion or homotopy existence is assumed as an axiom. -/
theorem jacobian2Linear_rankOne_lower_bound {A : E2 →L[ℝ] E3} {ℓ : E2 →L[ℝ] ℝ}
    {v : E3} {m : ℝ} (hA : m ≤ jacobian2Linear A)
    (hsmall : 2 * ‖A‖ * ‖ℓ‖ * ‖v‖ ≤ m / 2) :
    m / 2 ≤ jacobian2Linear (A + ℓ.smulRight v) := by
  change m / 2 ≤ ‖areaVector (A + ℓ.smulRight v)‖
  rw [areaVector_rankOne_update]
  have herr := (norm_areaError_le A ℓ v).trans hsmall
  have ht := norm_le_norm_add_norm_sub (areaVector A + areaError A ℓ v) (areaVector A)
  have hd : areaVector A + areaError A ℓ v - areaVector A = areaError A ℓ v := by abel
  rw [hd, norm_areaVector] at ht
  linarith

end BenBelgacemBennequin
