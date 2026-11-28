import BenBelgacemBennequin.IntroPWAWeakRecovery
import BenBelgacemBennequin.MembraneStatement
import BenBelgacemBennequin.CrossProduct

/-!
# Plane specialization of Dacorogna's relaxation formula

This bridge records the exact `m = 3`, `N = 2` instance used by the membrane
theorems. Its only lower-semicontinuity input is the corresponding
Acerbi--Fusco statement on plane Lipschitz domains; recovery is proved in
`IntroPWAWeakRecovery`.
-/

namespace BenBelgacemBennequin

open MeasureTheory Filter Topology Homogenization
open scoped ENNReal NNReal

noncomputable section

/-- The coordinates of a joined matrix agree with the coordinates of its plane part in
the first two domain directions. -/
theorem matJoin_coord_plane (ξ : Mat 3 2) (ζ : Tgt 3) (i : Fin 3) (j : Fin 2) :
    Homogenization.matCoordEquiv 3 3 (matJoin ξ ζ) (i, j.castLE (by omega)) =
      Homogenization.matCoordEquiv 3 2 ξ (i, j) := by
  rw [Homogenization.matCoordEquiv_apply, Homogenization.matCoordEquiv_apply]
  let j3 : Fin 3 := j.castLE (by omega)
  let b : Sp 3 := Pi.single j3 1
  have hv : (![b 0, b 1] : Sp 2) = Pi.single j 1 := by
    ext k
    fin_cases k <;> fin_cases j <;> simp [b, j3, Pi.single]
  have hz : b 2 = 0 := by
    fin_cases j <;> simp [b, j3, Pi.single]
  change (matJoin ξ ζ) b i = ξ (Pi.single j 1) i
  simp only [matJoin, add_apply, ContinuousLinearMap.comp_apply]
  change ξ (![b 0, b 1] : Sp 2) i + b 2 * ζ i = ξ (Pi.single j 1) i
  rw [hv, hz]
  simp

/-- The plane Frobenius norm is controlled uniformly by the Frobenius norm of any
completion `(ξ | ζ)`. This is the finite-dimensional norm estimate needed to pass
coercivity to the membrane reduction. -/
theorem exists_matJoin_frobenius_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ ξ : Mat 3 2, ∀ ζ : Tgt 3,
      matrixFrobeniusNorm ξ ≤ D * matrixFrobeniusNorm (matJoin ξ ζ) := by
  obtain ⟨K, hKpos, hK⟩ := exists_operator_norm_le_frobenius (m := 3) (N := 3)
  have hincl : 0 < ‖inclPlane‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    have hval := congrArg (fun f : Sp 2 →L[ℝ] Sp 3 => f ![1, 0]) hzero
    have hne : inclPlane (![1, 0] : Sp 2) ≠ (0 : Sp 3) := by
      simp [inclPlane]
    exact hne hval
  refine ⟨Real.sqrt 6 * K * ‖inclPlane‖, by positivity, fun ξ ζ => ?_⟩
  have hjoin : (matJoin ξ ζ).comp inclPlane = ξ := by
    ext x i
    simp [matJoin, inclPlane]
    have hvec : (![x 0, x 1] : Sp 2) = x := by
      ext k
      fin_cases k <;> rfl
    rw [hvec]
  have hcomp : ‖ξ‖ ≤ ‖matJoin ξ ζ‖ * ‖inclPlane‖ := by
    calc
      ‖ξ‖ = ‖(matJoin ξ ζ).comp inclPlane‖ := by rw [hjoin]
      _ ≤ ‖matJoin ξ ζ‖ * ‖inclPlane‖ := by
        exact ContinuousLinearMap.opNorm_comp_le
          (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
          (matJoin ξ ζ) inclPlane
  calc
    matrixFrobeniusNorm ξ ≤ Real.sqrt 6 * ‖ξ‖ := by
      simpa using matrixFrobeniusNorm_le_sqrt_card_mul_norm 3 2 ξ
    _ ≤ Real.sqrt 6 * (‖matJoin ξ ζ‖ * ‖inclPlane‖) := by gcongr
    _ ≤ Real.sqrt 6 * ((K * matrixFrobeniusNorm (matJoin ξ ζ)) * ‖inclPlane‖) := by
      have hk := hK (matJoin ξ ζ)
      calc
        Real.sqrt 6 * (‖matJoin ξ ζ‖ * ‖inclPlane‖) =
            (Real.sqrt 6 * ‖matJoin ξ ζ‖) * ‖inclPlane‖ := by ring
        _ ≤ (Real.sqrt 6 * (K * matrixFrobeniusNorm (matJoin ξ ζ))) * ‖inclPlane‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk (by positivity)) (norm_nonneg _)
        _ = Real.sqrt 6 * ((K * matrixFrobeniusNorm (matJoin ξ ζ)) * ‖inclPlane‖) := by ring
    _ = (Real.sqrt 6 * K * ‖inclPlane‖) * matrixFrobeniusNorm (matJoin ξ ζ) := by ring

/-- Projection onto the first two spatial coordinates. -/
def membranePlaneProjection : Sp 3 →L[ℝ] Sp 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![x 0, x 1]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }

theorem matJoin_zero_eq_comp (ξ : Mat 3 2) :
    matJoin ξ 0 = ξ.comp membranePlaneProjection := by
  ext x i
  simp [matJoin, membranePlaneProjection]

/-- Restricting a completed matrix to the plane recovers its first two columns,
independently of the transverse column. -/
theorem matJoin_comp_inclPlane (ξ : Mat 3 2) (ζ : Tgt 3) :
    (matJoin ξ ζ).comp inclPlane = ξ := by
  ext x i
  simp [matJoin, inclPlane]
  have hvec : (![x 0, x 1] : Sp 2) = x := by
    ext k
    fin_cases k <;> rfl
  rw [hvec]

/-- Coordinate matrix of a linear map on `Sp 3`; its columns are its images on the
coordinate vectors. -/
private noncomputable def membraneCoordinateMatrix (F : Mat 3 3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => Homogenization.matCoordEquiv 3 3 F (i, j)

private theorem membrane_matDet_eq_coordinateMatrix (F : Mat 3 3) :
    matDet F = (membraneCoordinateMatrix F).det := by
  change LinearMap.det F.toLinearMap = (membraneCoordinateMatrix F).det
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) F.toLinearMap]
  congr 1

/-- The matrix with a zero third column has controlled Frobenius norm. -/
theorem exists_matJoin_zero_frobenius_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ ξ : Mat 3 2,
      matrixFrobeniusNorm (matJoin ξ 0) ≤ D * matrixFrobeniusNorm ξ := by
  obtain ⟨K, hKpos, hK⟩ := exists_operator_norm_le_frobenius (m := 3) (N := 2)
  let D := Real.sqrt 9 * K * (1 + ‖membranePlaneProjection‖)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun ξ => ?_⟩
  have hcomp : ‖matJoin ξ 0‖ ≤ ‖ξ‖ * ‖membranePlaneProjection‖ := by
    rw [matJoin_zero_eq_comp]
    exact ContinuousLinearMap.opNorm_comp_le
      (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
      ξ membranePlaneProjection
  calc
    matrixFrobeniusNorm (matJoin ξ 0) ≤ Real.sqrt 9 * ‖matJoin ξ 0‖ := by
      simpa using matrixFrobeniusNorm_le_sqrt_card_mul_norm 3 3 (matJoin ξ 0)
    _ ≤ Real.sqrt 9 * (‖ξ‖ * ‖membranePlaneProjection‖) := by gcongr
    _ ≤ Real.sqrt 9 * ((K * matrixFrobeniusNorm ξ) * ‖membranePlaneProjection‖) := by
      have hk := hK ξ
      calc
        Real.sqrt 9 * (‖ξ‖ * ‖membranePlaneProjection‖) =
            (Real.sqrt 9 * ‖ξ‖) * ‖membranePlaneProjection‖ := by ring
        _ ≤ (Real.sqrt 9 * (K * matrixFrobeniusNorm ξ)) *
            ‖membranePlaneProjection‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk (by positivity)) (norm_nonneg _)
        _ = Real.sqrt 9 * ((K * matrixFrobeniusNorm ξ) *
            ‖membranePlaneProjection‖) := by ring
    _ ≤ D * matrixFrobeniusNorm ξ := by
      dsimp [D]
      have hnorm := norm_nonneg membranePlaneProjection
      have hx : 0 ≤ matrixFrobeniusNorm ξ := by
        unfold matrixFrobeniusNorm
        positivity
      calc
        Real.sqrt 9 * ((K * matrixFrobeniusNorm ξ) *
            ‖membranePlaneProjection‖) =
            (Real.sqrt 9 * K * matrixFrobeniusNorm ξ) *
              ‖membranePlaneProjection‖ := by ring
        _ ≤ (Real.sqrt 9 * K * matrixFrobeniusNorm ξ) *
            (1 + ‖membranePlaneProjection‖) := by
          gcongr
          linarith
        _ = Real.sqrt 9 * K * (1 + ‖membranePlaneProjection‖) *
            matrixFrobeniusNorm ξ := by ring

/-- An upper `p`-growth bound for `W` passes to the reduced membrane integrand by
choosing zero for the third column in the infimum. -/
theorem W0_hasGrowth {p : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 0 < p) (hWgrowth : HasGrowth p W) : HasGrowth p (W0 W) := by
  obtain ⟨c, hc, hW⟩ := hWgrowth
  obtain ⟨D, hD, hDnorm⟩ := exists_matJoin_zero_frobenius_bound
  refine ⟨c * (1 + D ^ p), mul_pos hc (by positivity), fun ξ => ?_⟩
  have hx := hDnorm ξ
  have hxFrob : 0 ≤ matrixFrobeniusNorm ξ := by
    unfold matrixFrobeniusNorm
    positivity
  have hjFrob : 0 ≤ matrixFrobeniusNorm (matJoin ξ 0) := by
    unfold matrixFrobeniusNorm
    positivity
  have hxpow : matrixFrobeniusNorm (matJoin ξ 0) ^ p ≤
      D ^ p * matrixFrobeniusNorm ξ ^ p := by
    calc
      matrixFrobeniusNorm (matJoin ξ 0) ^ p ≤
          (D * matrixFrobeniusNorm ξ) ^ p :=
        Real.rpow_le_rpow hjFrob hx hp.le
      _ = D ^ p * matrixFrobeniusNorm ξ ^ p :=
        Real.mul_rpow (le_of_lt hD) hxFrob
  have hreal : c * (1 + matrixFrobeniusNorm (matJoin ξ 0) ^ p) ≤
      (c * (1 + D ^ p)) * (1 + matrixFrobeniusNorm ξ ^ p) := by
    have hc0 : 0 ≤ c := le_of_lt hc
    have hDpow : 0 ≤ D ^ p := Real.rpow_nonneg (le_of_lt hD) p
    have hxpow0 : 0 ≤ matrixFrobeniusNorm ξ ^ p :=
      Real.rpow_nonneg hxFrob p
    have hmain : 1 + D ^ p * matrixFrobeniusNorm ξ ^ p ≤
        (1 + D ^ p) * (1 + matrixFrobeniusNorm ξ ^ p) := by nlinarith
    calc
      c * (1 + matrixFrobeniusNorm (matJoin ξ 0) ^ p) ≤
          c * (1 + D ^ p * matrixFrobeniusNorm ξ ^ p) := by gcongr
      _ ≤ c * ((1 + D ^ p) * (1 + matrixFrobeniusNorm ξ ^ p)) := by gcongr
      _ = (c * (1 + D ^ p)) * (1 + matrixFrobeniusNorm ξ ^ p) := by ring
  calc
    W0 W ξ ≤ W (matJoin ξ 0) := iInf_le _ 0
    _ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm (matJoin ξ 0) ^ p)) := hW _
    _ ≤ ENNReal.ofReal ((c * (1 + D ^ p)) *
        (1 + matrixFrobeniusNorm ξ ^ p)) := ENNReal.ofReal_le_ofReal hreal

/-- Rank-one convexity gives the midpoint inequality along every rank-one direction.
The half-scaled form is convenient for the four-state laminate used in §2.2. -/
theorem rankOneConvex_midpoint {m N : ℕ} (W : Mat m N → ℝ≥0∞)
    (hR : IsRankOneConvex W) (F : Mat m N) (a : Tgt m)
    (b : Sp N →L[ℝ] ℝ) :
    W F ≤ ENNReal.ofReal (1 / 2) * W
        (F + (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a b) +
      ENNReal.ofReal (1 / 2) * W
        (F - (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a b) := by
  let R := BenBelgacemBennequin.rankOne a b
  have h := hR (F - (1 / 2 : ℝ) • R) a b (1 / 2)
    (by norm_num) (by norm_num)
  have hleft : F - (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • R = F := by
    module
  have hup : F - (1 / 2 : ℝ) • R + R = F + (1 / 2 : ℝ) • R := by
    module
  rw [hleft, hup] at h
  dsimp [R] at h ⊢
  have hh : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2 : ℝ) := by norm_num
  rw [hh] at h
  exact h

set_option maxHeartbeats 500000
/-- Applying the midpoint inequality successively in two rank-one directions bounds the center
by the average of the four corners. This is the algebraic form of the two-layer laminate in
Theorem `ThExample:m=N+1`. -/
theorem rankOneConvex_four_shift {m N : ℕ} (W : Mat m N → ℝ≥0∞)
    (hR : IsRankOneConvex W) (F : Mat m N)
    (a b : Tgt m) (f g : Sp N →L[ℝ] ℝ) :
    W F ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) *
      (W (F + (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a f +
            (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne b g) +
       W (F + (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a f -
            (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne b g) +
       W (F - (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a f +
            (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne b g) +
       W (F - (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a f -
            (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne b g)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  let R := BenBelgacemBennequin.rankOne a f
  let S := BenBelgacemBennequin.rankOne b g
  have hm := rankOneConvex_midpoint W hR F a f
  have hp := rankOneConvex_midpoint W hR (F + (1 / 2 : ℝ) • R) b g
  have hn := rankOneConvex_midpoint W hR (F - (1 / 2 : ℝ) • R) b g
  calc
    W F ≤ c * W (F + (1 / 2 : ℝ) • R) + c * W (F - (1 / 2 : ℝ) • R) := by
      simpa [c, R] using hm
    _ ≤ c * (c * W (F + (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
          c * W (F + (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S)) +
        c * (c * W (F - (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
          c * W (F - (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S)) := by
      gcongr
    _ = (c * c) *
        (W (F + (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
         W (F + (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S) +
         W (F - (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
         W (F - (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S)) := by
      calc
        c * (c * W (F + (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
            c * W (F + (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S)) +
          c * (c * W (F - (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
            c * W (F - (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S)) =
          (c * c) * W (F + (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
          (c * c) * W (F + (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S) +
          (c * c) * W (F - (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
          (c * c) * W (F - (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S) := by
            simp only [mul_add, mul_assoc]
            abel
        _ = (c * c) * W (F + (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
            (c * c) * W (F + (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S) +
            (c * c) * W (F - (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
            (c * c) * W (F - (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S) := rfl
        _ = (c * c) *
            (W (F + (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
             W (F + (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S) +
             W (F - (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • S) +
             W (F - (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • S)) := by
               simp only [mul_add]

/-- The rank-one matrix is linear in its covector. -/
theorem rankOne_add_covector {m N : ℕ} (a : Tgt m)
    (b c : Sp N →L[ℝ] ℝ) :
    BenBelgacemBennequin.rankOne a (b + c) =
      BenBelgacemBennequin.rankOne a b + BenBelgacemBennequin.rankOne a c := by
  ext x i
  simp [BenBelgacemBennequin.rankOne, ContinuousLinearMap.smulRight_apply]
  ring

/-- The rank-one matrix is additive for differences of covectors. -/
theorem rankOne_sub_covector {m N : ℕ} (a : Tgt m)
    (b c : Sp N →L[ℝ] ℝ) :
    BenBelgacemBennequin.rankOne a (b - c) =
      BenBelgacemBennequin.rankOne a b - BenBelgacemBennequin.rankOne a c := by
  ext x i
  simp [BenBelgacemBennequin.rankOne, ContinuousLinearMap.smulRight_apply]
  ring

/-- Scalar multiplication of a covector scales its rank-one matrix. -/
theorem rankOne_smul_covector {m N : ℕ} (a : Tgt m) (r : ℝ)
    (b : Sp N →L[ℝ] ℝ) :
    BenBelgacemBennequin.rankOne a (r • b) =
      r • BenBelgacemBennequin.rankOne a b := by
  ext x i
  simp [BenBelgacemBennequin.rankOne, ContinuousLinearMap.smulRight_apply]
  ring

/-- The four-corner laminate with directions `a ⊗ (b+c)` and `a ⊗ (b-c)` is the
diamond of the two individual rank-one shifts `± a ⊗ b`, `± a ⊗ c`. This is the
algebraic pattern used in both geometric steps of §2.2. -/
theorem rankOneConvex_diamond_shift {m N : ℕ} (W : Mat m N → ℝ≥0∞)
    (hR : IsRankOneConvex W) (F : Mat m N)
    (a : Tgt m) (b c : Sp N →L[ℝ] ℝ) :
    W F ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) *
      (W (F + BenBelgacemBennequin.rankOne a b) +
       W (F + BenBelgacemBennequin.rankOne a c) +
       W (F - BenBelgacemBennequin.rankOne a c) +
       W (F - BenBelgacemBennequin.rankOne a b)) := by
  have h := rankOneConvex_four_shift W hR F a a (b + c) (b - c)
  have h₁ : F + (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b + c) +
      (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b - c) =
      F + BenBelgacemBennequin.rankOne a b := by
    rw [rankOne_add_covector, rankOne_sub_covector]
    module
  have h₂ : F + (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b + c) -
      (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b - c) =
      F + BenBelgacemBennequin.rankOne a c := by
    rw [rankOne_add_covector, rankOne_sub_covector]
    module
  have h₃ : F - (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b + c) +
      (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b - c) =
      F - BenBelgacemBennequin.rankOne a c := by
    rw [rankOne_add_covector, rankOne_sub_covector]
    module
  have h₄ : F - (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b + c) -
      (1 / 2 : ℝ) • BenBelgacemBennequin.rankOne a (b - c) =
      F - BenBelgacemBennequin.rankOne a b := by
    rw [rankOne_add_covector, rankOne_sub_covector]
    module
  rw [h₁, h₂, h₃, h₄] at h
  exact h

/-- In three-dimensional Euclidean space, two vectors always have a common nonzero
orthogonal direction. This is the geometric choice of perturbation normal used in the
four-state laminate for the `3 × 2` growth estimate. -/
theorem exists_nonzero_orthogonal_to_two (a b : E3) :
    ∃ n : E3, n ≠ 0 ∧ inner ℝ a n = 0 ∧ inner ℝ b n = 0 := by
  let s : Finset E3 := {a, b}
  let K : Submodule ℝ E3 := Submodule.span ℝ (s : Set E3)
  have hK : Module.finrank ℝ K ≤ 2 := by
    change Set.finrank ℝ (s : Set E3) ≤ 2
    calc
      Set.finrank ℝ (s : Set E3) ≤ s.card := finrank_span_finset_le_card s
      _ ≤ 2 := by
        calc
          s.card ≤ 1 + ({b} : Finset E3).card := Finset.card_insert_le _ _
          _ = 2 := by simp
  have hdim : Module.finrank ℝ (Kᗮ) = 3 - Module.finrank ℝ K := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    have hE : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    omega
  have hpos : 0 < Module.finrank ℝ (Kᗮ) := by omega
  obtain ⟨n, hn⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hna : (n : E3) ∈ Kᗮ := n.2
  have han : a ∈ K := by
    apply Submodule.subset_span
    simp [s]
  have hbn : b ∈ K := by
    apply Submodule.subset_span
    simp [s]
  refine ⟨n, ?_, ?_, ?_⟩
  · intro hz
    apply hn
    exact Subtype.ext hz
  · exact (Submodule.mem_orthogonal K (n : E3)).mp hna a han
  · exact (Submodule.mem_orthogonal K (n : E3)).mp hna b hbn

/-- A prescribed nonnegative length can be assigned to a common normal of two vectors. -/
theorem exists_vector_of_norm_orthogonal_to_two (a b : E3) {α : ℝ} (hα : 0 ≤ α) :
    ∃ ν : E3, ‖ν‖ = α ∧ inner ℝ a ν = 0 ∧ inner ℝ b ν = 0 := by
  obtain ⟨n, hn, hna, hnb⟩ := exists_nonzero_orthogonal_to_two a b
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  refine ⟨(α / ‖n‖) • n, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hα hnpos.le)]
    exact div_mul_cancel₀ α (ne_of_gt hnpos)
  · rw [inner_smul_right, hna, mul_zero]
  · rw [inner_smul_right, hnb, mul_zero]

/-- Orthogonal perturbations cannot decrease the norm below the perturbation length. -/
theorem norm_orthogonal_shift_ge {x ν : E3} {α ε : ℝ}
    (hα : 0 ≤ α) (_hbase : α ≤ ‖x‖) (hν : ‖ν‖ = α)
    (horth : inner ℝ x ν = 0) (hε : ε ^ 2 = 1) :
    α ≤ ‖x + ε • ν‖ := by
  have habs : |ε| = 1 := by
    have hs : |ε| ^ 2 = 1 := by simpa only [sq_abs] using hε
    nlinarith [abs_nonneg ε]
  have hnorm : ‖ε • ν‖ = α := by
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul, hν]
  have hinner : inner ℝ x (ε • ν) = 0 := by
    rw [inner_smul_right, horth]
    simp
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (ε • ν) hinner
  have hsqle : α ^ 2 ≤ ‖x + ε • ν‖ ^ 2 := by
    rw [sq, sq, hsq, hnorm]
    nlinarith [sq_nonneg (‖x‖ - α)]
  exact (sq_le_sq₀ hα (norm_nonneg _)).mp hsqle

/-- If a perturbation is orthogonal to a vector, its prescribed length alone gives a
lower bound after the perturbation; no lower bound on the original vector is needed. -/
theorem norm_orthogonal_shift_ge_length {x ν : E3} {α ε : ℝ}
    (hα : 0 ≤ α) (hν : ‖ν‖ = α) (horth : inner ℝ x ν = 0)
    (hε : ε ^ 2 = 1) : α ≤ ‖x + ε • ν‖ := by
  have habs : |ε| = 1 := by
    have hs : |ε| ^ 2 = 1 := by simpa only [sq_abs] using hε
    nlinarith [abs_nonneg ε]
  have hnorm : ‖ε • ν‖ = α := by
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul, hν]
  have hinner : inner ℝ x (ε • ν) = 0 := by
    rw [inner_smul_right, horth]
    simp
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (ε • ν) hinner
  have hsqle : α ^ 2 ≤ ‖x + ε • ν‖ ^ 2 := by
    rw [sq, sq, hsq, hnorm]
    nlinarith [sq_nonneg ‖x‖]
  exact (sq_le_sq₀ hα (norm_nonneg _)).mp hsqle

/-- One common normal keeps both diagonal tests above the prescribed threshold, for either
sign of the perturbation. This is the estimate used to put the four laminate states inside
the intermediate growth region of §2.2. -/
theorem orthogonal_shift_preserves_sum_difference_threshold
    (a b ν : E3) {α ε : ℝ} (hα : 0 ≤ α)
    (hplus : α ≤ ‖a + b‖) (hminus : α ≤ ‖a - b‖)
    (hν : ‖ν‖ = α) (haν : inner ℝ a ν = 0) (hbν : inner ℝ b ν = 0)
    (hε : ε ^ 2 = 1) :
    α ≤ ‖a + b + ε • ν‖ ∧ α ≤ ‖a - b + ε • ν‖ := by
  constructor
  · have horth : inner ℝ (a + b) ν = 0 := by
      rw [inner_add_left, haν, hbν, zero_add]
    exact norm_orthogonal_shift_ge hα hplus hν horth hε
  · have horth : inner ℝ (a - b) ν = 0 := by
      rw [inner_sub_left, haν, hbν, sub_zero]
    exact norm_orthogonal_shift_ge hα hminus hν horth hε

/-- The same norm estimate allows independent signs in the sum and difference tests. -/
theorem orthogonal_shift_preserves_sum_difference_threshold_signs
    (a b ν : E3) {α epsPlus epsMinus : ℝ} (hα : 0 ≤ α)
    (hplus : α ≤ ‖a + b‖) (hminus : α ≤ ‖a - b‖)
    (hν : ‖ν‖ = α) (haν : inner ℝ a ν = 0) (hbν : inner ℝ b ν = 0)
    (hεPlus : epsPlus ^ 2 = 1) (hεMinus : epsMinus ^ 2 = 1) :
    α ≤ ‖a + b + epsPlus • ν‖ ∧ α ≤ ‖a - b + epsMinus • ν‖ := by
  constructor
  · have horth : inner ℝ (a + b) ν = 0 := by
      rw [inner_add_left, haν, hbν, zero_add]
    exact norm_orthogonal_shift_ge hα hplus hν horth hεPlus
  · have horth : inner ℝ (a - b) ν = 0 := by
      rw [inner_sub_left, haν, hbν, sub_zero]
    exact norm_orthogonal_shift_ge hα hminus hν horth hεMinus

/-- A common normal of length `α` creates both intermediate-growth tests even when the
original pair of columns has no such lower bound. This is the geometric input to Step 2
of the membrane example. -/
theorem orthogonal_shift_creates_sum_difference_threshold_signs
    (a b ν : E3) {α epsPlus epsMinus : ℝ} (hα : 0 ≤ α)
    (hν : ‖ν‖ = α) (haν : inner ℝ a ν = 0) (hbν : inner ℝ b ν = 0)
    (hεPlus : epsPlus ^ 2 = 1) (hεMinus : epsMinus ^ 2 = 1) :
    α ≤ ‖a + b + epsPlus • ν‖ ∧ α ≤ ‖a - b + epsMinus • ν‖ := by
  constructor
  · have horth : inner ℝ (a + b) ν = 0 := by
      rw [inner_add_left, haν, hbν, zero_add]
    exact norm_orthogonal_shift_ge_length hα hν horth hεPlus
  · have horth : inner ℝ (a - b) ν = 0 := by
      rw [inner_sub_left, haν, hbν, sub_zero]
    exact norm_orthogonal_shift_ge_length hα hν horth hεMinus

/-- The `j`-th column of a `3 × 2` matrix, transported to Euclidean three-space. -/
def membranePlaneColumn (j : Fin 2) (F : Mat 3 2) : E3 :=
  toTgt3.symm (F (Pi.single j 1))

/-- The determinant of a completed plane matrix is the scalar triple product of its two
plane columns and its transverse column. This is the algebraic bridge from `Hyp1` to a
growth estimate for `W₀` away from rank-deficient plane matrices. -/
theorem matDet_join_eq_inner_cross (ξ : Mat 3 2) (ζ : Tgt 3) :
    matDet (matJoin ξ ζ) =
      inner ℝ (cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ))
        (toTgt3.symm ζ) := by
  have hzero : (![0, 0] : Sp 2) = 0 := by ext i; fin_cases i <;> simp
  rw [membrane_matDet_eq_coordinateMatrix, Matrix.det_fin_three]
  simp [membraneCoordinateMatrix, matJoin, membranePlaneColumn, toTgt3,
    Homogenization.matCoordEquiv_apply, cross, Matrix.vecHead, Matrix.vecTail,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.single, hzero]
  simp [Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail]
  have hv0 : Function.update (0 : Sp 2) 0 (1 : ℝ) = ![1, 0] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hv1 : Function.update (0 : Sp 2) 1 (1 : ℝ) = ![0, 1] := by
    ext i
    fin_cases i <;> simp [Function.update]
  rw [hv0, hv1]
  ring

/-- Appending a unit Euclidean transverse column increases the Frobenius norm by at most a
fixed affine factor. -/
theorem exists_matJoin_frobenius_bound_of_unit_transverse :
    ∃ D : ℝ, 0 < D ∧ ∀ ξ : Mat 3 2, ∀ v : E3, ‖v‖ = 1 →
      matrixFrobeniusNorm (matJoin ξ (toTgt3 v)) ≤
        D * (1 + matrixFrobeniusNorm ξ) := by
  obtain ⟨K, hKpos, hK⟩ := exists_operator_norm_le_frobenius (m := 3) (N := 2)
  let P : Sp 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  let L : ℝ := K * ‖membranePlaneProjection‖ + ‖P‖ * ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖
  let D : ℝ := Real.sqrt 9 * (L + 1)
  have hD : 0 < D := by dsimp [D, L, P]; positivity
  refine ⟨D, hD, fun ξ v hv => ?_⟩
  have hx : 0 ≤ matrixFrobeniusNorm ξ := by
    unfold matrixFrobeniusNorm
    positivity
  have hξ : ‖ξ‖ ≤ K * matrixFrobeniusNorm ξ := hK ξ
  have hζ : ‖toTgt3 v‖ ≤ ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ := by
    calc
      ‖toTgt3 v‖ ≤ ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * ‖v‖ :=
        (toTgt3 : E3 →L[ℝ] Tgt 3).le_opNorm v
      _ = ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ := by rw [hv, mul_one]
  have hfirst : ‖ξ.comp membranePlaneProjection‖ ≤
      ‖ξ‖ * ‖membranePlaneProjection‖ := by
    exact ContinuousLinearMap.opNorm_comp_le
      (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
      ξ membranePlaneProjection
  have hsecond : ‖P.smulRight (toTgt3 v)‖ = ‖P‖ * ‖toTgt3 v‖ := by
    exact ContinuousLinearMap.norm_smulRight_apply P (toTgt3 v)
  have hjoin : ‖matJoin ξ (toTgt3 v)‖ ≤ L * (1 + matrixFrobeniusNorm ξ) := by
    change ‖ξ.comp membranePlaneProjection + P.smulRight (toTgt3 v)‖ ≤ _
    calc
      ‖ξ.comp membranePlaneProjection + P.smulRight (toTgt3 v)‖ ≤
          ‖ξ.comp membranePlaneProjection‖ + ‖P.smulRight (toTgt3 v)‖ := norm_add_le _ _
      _ ≤ (K * matrixFrobeniusNorm ξ) * ‖membranePlaneProjection‖ +
          ‖P‖ * ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ := by
        apply add_le_add
        · calc
            ‖ξ.comp membranePlaneProjection‖ ≤
                ‖ξ‖ * ‖membranePlaneProjection‖ := hfirst
            _ ≤ (K * matrixFrobeniusNorm ξ) * ‖membranePlaneProjection‖ :=
              mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
        · calc
            ‖P.smulRight (toTgt3 v)‖ = ‖P‖ * ‖toTgt3 v‖ := hsecond
            _ ≤ ‖P‖ * ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ :=
              mul_le_mul_of_nonneg_left hζ (norm_nonneg _)
      _ ≤ L * (1 + matrixFrobeniusNorm ξ) := by
        dsimp [L]
        have hL : 0 ≤ K * ‖membranePlaneProjection‖ := by positivity
        have hM : 0 ≤ ‖P‖ * ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ := by positivity
        nlinarith
  have hF : matrixFrobeniusNorm (matJoin ξ (toTgt3 v)) ≤
      Real.sqrt 9 * ‖matJoin ξ (toTgt3 v)‖ := by
    simpa using matrixFrobeniusNorm_le_sqrt_card_mul_norm 3 3 (matJoin ξ (toTgt3 v))
  calc
    matrixFrobeniusNorm (matJoin ξ (toTgt3 v)) ≤
        Real.sqrt 9 * ‖matJoin ξ (toTgt3 v)‖ := hF
    _ ≤ Real.sqrt 9 * (L * (1 + matrixFrobeniusNorm ξ)) := by gcongr
    _ ≤ D * (1 + matrixFrobeniusNorm ξ) := by
      dsimp [D]
      have hfac : 0 ≤ 1 + matrixFrobeniusNorm ξ := by linarith
      have hLnonneg : 0 ≤ L := by dsimp [L, P]; positivity
      have hsqrt : 0 < Real.sqrt (9 : ℝ) := Real.sqrt_pos.2 (by norm_num)
      calc
        Real.sqrt 9 * (L * (1 + matrixFrobeniusNorm ξ)) =
            (Real.sqrt 9 * L) * (1 + matrixFrobeniusNorm ξ) := by ring
        _ ≤ (Real.sqrt 9 * (L + 1)) * (1 + matrixFrobeniusNorm ξ) := by
          apply mul_le_mul_of_nonneg_right _ hfac
          nlinarith
        _ = Real.sqrt 9 * (L + 1) * (1 + matrixFrobeniusNorm ξ) := by ring

/-- Hyp1 gives the reduced membrane integrand a local `p`-growth bound wherever the two
plane columns have a uniformly nonzero cross product. The third column is chosen parallel
to that cross product, so its determinant is precisely the cross-product norm. -/
theorem W0_has_growth_of_cross_lower_bound_of_positive_det
    {p α : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 ≤ p) (hα : 0 < α)
    (hGrowth : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ F,
      δ ≤ matDet F → W F ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm F ^ p))) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : Mat 3 2,
      α ≤ ‖cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)‖ →
      W0 W ξ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm ξ ^ p)) := by
  obtain ⟨D, hDpos, hD⟩ := exists_matJoin_frobenius_bound_of_unit_transverse
  obtain ⟨c, hcpos, hc⟩ := hGrowth α hα
  let A : ℝ := D ^ p * 2 ^ p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨c * (1 + A), mul_pos hcpos (by positivity), fun ξ hcross => ?_⟩
  let w := cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hα hcross
  let n : E3 := ‖w‖⁻¹ • w
  have hn : ‖n‖ = 1 := by
    simp [n, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos),
      abs_of_pos hwpos, hwpos.ne']
  have hinner : inner ℝ w n = ‖w‖ := by
    dsimp [n]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hdet : matDet (matJoin ξ (toTgt3 n)) = ‖w‖ := by
    rw [matDet_join_eq_inner_cross]
    simpa [w] using hinner
  have hdetlower : α ≤ matDet (matJoin ξ (toTgt3 n)) := by
    rw [hdet]
    exact hcross
  have hWcompletion := hc (matJoin ξ (toTgt3 n)) hdetlower
  have hx : 0 ≤ matrixFrobeniusNorm ξ := by
    unfold matrixFrobeniusNorm
    positivity
  have hcomplete : matrixFrobeniusNorm (matJoin ξ (toTgt3 n)) ≤
      D * (1 + matrixFrobeniusNorm ξ) := hD ξ n hn
  have hsumPow : (1 + matrixFrobeniusNorm ξ) ^ p ≤
      2 ^ p * (1 + matrixFrobeniusNorm ξ ^ p) := by
    have hx' : 0 ≤ matrixFrobeniusNorm ξ := hx
    have hbase : 1 + matrixFrobeniusNorm ξ ≤
        2 * max 1 (matrixFrobeniusNorm ξ) := by
      by_cases h : matrixFrobeniusNorm ξ ≤ 1
      · rw [max_eq_left h]
        nlinarith
      · rw [max_eq_right (le_of_not_ge h)]
        nlinarith
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by linarith : 0 ≤ p)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ))
      (by positivity : 0 ≤ max 1 (matrixFrobeniusNorm ξ))] at hpow
    have hmax : (max 1 (matrixFrobeniusNorm ξ)) ^ p ≤
        1 + matrixFrobeniusNorm ξ ^ p := by
      by_cases h : matrixFrobeniusNorm ξ ≤ 1
      · rw [max_eq_left h]
        have hone : (1 : ℝ) ^ p = 1 := by simp
        rw [hone]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hx' p)
      · rw [max_eq_right (le_of_not_ge h)]
        exact le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1)
    exact hpow.trans (mul_le_mul_of_nonneg_left hmax
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p))
  have hpower : matrixFrobeniusNorm (matJoin ξ (toTgt3 n)) ^ p ≤
      A * (1 + matrixFrobeniusNorm ξ ^ p) := by
    have hcompleted0 : 0 ≤ matrixFrobeniusNorm (matJoin ξ (toTgt3 n)) := by
      unfold matrixFrobeniusNorm
      positivity
    calc
      _ ≤ (D * (1 + matrixFrobeniusNorm ξ)) ^ p :=
        Real.rpow_le_rpow hcompleted0 hcomplete (by linarith)
      _ = D ^ p * (1 + matrixFrobeniusNorm ξ) ^ p :=
        Real.mul_rpow (le_of_lt hDpos) (by positivity)
      _ ≤ D ^ p * (2 ^ p * (1 + matrixFrobeniusNorm ξ ^ p)) := by
        exact mul_le_mul_of_nonneg_left hsumPow (Real.rpow_nonneg (le_of_lt hDpos) p)
      _ = A * (1 + matrixFrobeniusNorm ξ ^ p) := by dsimp [A]; ring
  have hreal : c * (1 + matrixFrobeniusNorm (matJoin ξ (toTgt3 n)) ^ p) ≤
      (c * (1 + A)) * (1 + matrixFrobeniusNorm ξ ^ p) := by
    have hc0 : 0 ≤ c := le_of_lt hcpos
    have hxpow : 0 ≤ matrixFrobeniusNorm ξ ^ p := Real.rpow_nonneg hx p
    nlinarith
  calc
    W0 W ξ ≤ W (matJoin ξ (toTgt3 n)) := iInf_le _ (toTgt3 n)
    _ ≤ ENNReal.ofReal
        (c * (1 + matrixFrobeniusNorm (matJoin ξ (toTgt3 n)) ^ p)) := hWcompletion
    _ ≤ ENNReal.ofReal ((c * (1 + A)) * (1 + matrixFrobeniusNorm ξ ^ p)) :=
      ENNReal.ofReal_le_ofReal hreal

/-- Hyp1 is a special case of positive-determinant growth on the positively oriented
completion used in the proof. -/
theorem W0_has_growth_of_cross_lower_bound
    {p α : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 ≤ p) (hα : 0 < α) (hHyp1 : Hyp1 p W) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : Mat 3 2,
      α ≤ ‖cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)‖ →
      W0 W ξ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm ξ ^ p)) := by
  apply W0_has_growth_of_cross_lower_bound_of_positive_det hp hα
  intro δ hδ
  obtain ⟨c, hc, hbound⟩ := hHyp1 δ hδ
  exact ⟨c, hc, fun F hF => hbound F (hF.trans (le_abs_self _))⟩

/-- If a unit normal is orthogonal to both columns, all four simultaneous column shifts
have area at least the smaller of the two diagonal tests. -/
theorem cross_area_of_orthogonal_four_shift
    (u v ν : E3) {α ε η : ℝ}
    (hα : 0 ≤ α) (hplus : α ≤ ‖u + v‖) (hminus : α ≤ ‖u - v‖)
    (hν : ‖ν‖ = 1) (h0 : inner ℝ u ν = 0) (h1 : inner ℝ v ν = 0)
    (hε : ε ^ 2 = 1) (hη : η ^ 2 = 1) :
    α ≤ ‖cross (u + ε • ν) (v + η • ν)‖ := by
  have hεfactor : (ε - 1) * (ε + 1) = 0 := by nlinarith
  have hηfactor : (η - 1) * (η + 1) = 0 := by nlinarith
  have hεsign : ε = 1 ∨ ε = -1 := by
    rcases mul_eq_zero.mp hεfactor with h | h
    · left; linarith
    · right; linarith
  have hηsign : η = 1 ∨ η = -1 := by
    rcases mul_eq_zero.mp hηfactor with h | h
    · left; linarith
    · right; linarith
  let q : E3 := η • u - ε • v
  have hqν : inner ℝ q ν = 0 := by
    rw [show q = η • u - ε • v by rfl, inner_sub_left,
      inner_smul_left, inner_smul_left, h0, h1]
    simp
  have hcorth : inner ℝ (cross u v) (cross q ν) = 0 := by
    rw [cross, cross, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [_root_.cross_dot_cross]
    have h0comm : inner ℝ ν u = 0 := by rw [real_inner_comm, h0]
    have h1comm : inner ℝ ν v = 0 := by rw [real_inner_comm, h1]
    have h0dot : dotProduct (WithLp.ofLp u) (WithLp.ofLp ν) = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using h0comm
    have h1dot : dotProduct (WithLp.ofLp v) (WithLp.ofLp ν) = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using h1comm
    have h0dot' : dotProduct (WithLp.ofLp ν) (WithLp.ofLp u) = 0 := by
      simpa [dotProduct_comm] using h0dot
    have h1dot' : dotProduct (WithLp.ofLp ν) (WithLp.ofLp v) = 0 := by
      simpa [dotProduct_comm] using h1dot
    rw [h0dot', h1dot']
    ring
  have hqcross : cross q ν = η • cross u ν - ε • cross v ν := by
    change cross (η • u - ε • v) ν = _
    rw [sub_eq_add_neg, cross_add_left, cross_smul_left]
    have hneg : cross (-(ε • v)) ν = -(ε • cross v ν) := by
      calc
        cross (-(ε • v)) ν = (-1 : ℝ) • cross (ε • v) ν := by
          rw [← neg_one_smul ℝ (ε • v), cross_smul_left]
        _ = -(ε • cross v ν) := by simp [cross_smul_left]
    rw [hneg]
    abel
  have hcrossExpand : cross (u + ε • ν) (v + η • ν) = cross u v + cross q ν := by
    calc
      cross (u + ε • ν) (v + η • ν) =
          cross u v + η • cross u ν + ε • cross ν v := by
        simp only [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right,
          cross_self, smul_zero, add_zero]
        abel
      _ = cross u v + cross q ν := by
        rw [cross_swap v ν, hqcross]
        module
  have hcrossq : ‖cross q ν‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_cross_sq q ν, hqν, hν]
    ring
  have hnormSq : ‖cross (u + ε • ν) (v + η • ν)‖ ^ 2 =
      ‖cross u v‖ ^ 2 + ‖q‖ ^ 2 := by
    have hsqadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (cross u v) (cross q ν) hcorth
    calc
      ‖cross (u + ε • ν) (v + η • ν)‖ ^ 2 = ‖cross u v + cross q ν‖ ^ 2 := by
        rw [hcrossExpand]
      _ = ‖cross u v‖ ^ 2 + ‖cross q ν‖ ^ 2 := by
        simpa only [sq] using hsqadd
      _ = ‖cross u v‖ ^ 2 + ‖q‖ ^ 2 := by rw [hcrossq]
  have hqbound : α ≤ ‖q‖ := by
    rcases hεsign with he | he <;> rcases hηsign with ht | ht
    · simpa [q, he, ht] using hminus
    · have hqeq : q = -(u + v) := by
        dsimp [q]
        rw [he, ht]
        module
      rw [hqeq, norm_neg]
      exact hplus
    · simpa [q, he, ht] using hplus
    · have hqeq : q = -(u - v) := by
        dsimp [q]
        rw [he, ht]
        module
      rw [hqeq, norm_neg]
      exact hminus
  have hαsq : α ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith
  have hcrossSq : α ^ 2 ≤ ‖cross (u + ε • ν) (v + η • ν)‖ ^ 2 := by
    rw [hnormSq]
    nlinarith [sq_nonneg (‖cross u v‖)]
  have hnormNonneg : 0 ≤ ‖cross (u + ε • ν) (v + η • ν)‖ := norm_nonneg _
  nlinarith

/-- Coordinate covector on the plane domain. -/
def membranePlaneCoordinate (j : Fin 2) : Sp 2 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

@[simp] theorem membranePlaneColumn_add (j : Fin 2) (F G : Mat 3 2) :
    membranePlaneColumn j (F + G) = membranePlaneColumn j F + membranePlaneColumn j G := by
  simp [membranePlaneColumn]

@[simp] theorem membranePlaneColumn_smul (j : Fin 2) (r : ℝ) (F : Mat 3 2) :
    membranePlaneColumn j (r • F) = r • membranePlaneColumn j F := by
  simp [membranePlaneColumn]

@[simp] theorem membranePlaneColumn_sub (j : Fin 2) (F G : Mat 3 2) :
    membranePlaneColumn j (F - G) = membranePlaneColumn j F - membranePlaneColumn j G := by
  simp [membranePlaneColumn]

@[simp] theorem membranePlaneColumn_rankOne_coordinate (i j : Fin 2) (ν : Tgt 3) :
    membranePlaneColumn i
      (BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate j)) =
      if i = j then toTgt3.symm ν else 0 := by
  by_cases hij : i = j
  · subst j
    simp [membranePlaneColumn, membranePlaneCoordinate,
      BenBelgacemBennequin.rankOne, ContinuousLinearMap.smulRight_apply]
  · simp [membranePlaneColumn, membranePlaneCoordinate,
      BenBelgacemBennequin.rankOne, ContinuousLinearMap.smulRight_apply, hij]

@[simp] theorem membranePlaneColumn_first_add_rankOne (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 0
      (F + BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 0)) =
      membranePlaneColumn 0 F + toTgt3.symm ν := by
  rw [membranePlaneColumn_add, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

@[simp] theorem membranePlaneColumn_second_add_first_rankOne
    (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 1
      (F + BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 0)) =
      membranePlaneColumn 1 F := by
  rw [membranePlaneColumn_add, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

@[simp] theorem membranePlaneColumn_first_add_second_rankOne
    (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 0
      (F + BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 1)) =
      membranePlaneColumn 0 F := by
  rw [membranePlaneColumn_add, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

@[simp] theorem membranePlaneColumn_second_add_rankOne (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 1
      (F + BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 1)) =
      membranePlaneColumn 1 F + toTgt3.symm ν := by
  rw [membranePlaneColumn_add, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

@[simp] theorem membranePlaneColumn_first_sub_rankOne (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 0
      (F - BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 0)) =
      membranePlaneColumn 0 F - toTgt3.symm ν := by
  rw [membranePlaneColumn_sub, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

@[simp] theorem membranePlaneColumn_second_sub_first_rankOne
    (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 1
      (F - BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 0)) =
      membranePlaneColumn 1 F := by
  rw [membranePlaneColumn_sub, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

@[simp] theorem membranePlaneColumn_first_sub_second_rankOne
    (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 0
      (F - BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 1)) =
      membranePlaneColumn 0 F := by
  rw [membranePlaneColumn_sub, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

@[simp] theorem membranePlaneColumn_second_sub_rankOne (F : Mat 3 2) (ν : Tgt 3) :
    membranePlaneColumn 1
      (F - BenBelgacemBennequin.rankOne ν (membranePlaneCoordinate 1)) =
      membranePlaneColumn 1 F - toTgt3.symm ν := by
  rw [membranePlaneColumn_sub, membranePlaneColumn_rankOne_coordinate]
  simp [membranePlaneCoordinate]

/-- The two independent column shifts used in the four-state laminate preserve the
intermediate condition `min(|F₁+F₂|, |F₁-F₂|) ≥ α` whenever the perturbation is a
length-`α` normal to both original columns. -/
theorem membrane_four_coordinate_shifts_preserve_threshold
    (F : Mat 3 2) {α : ℝ} (hα : 0 ≤ α)
    (hplus : α ≤ ‖membranePlaneColumn 0 F + membranePlaneColumn 1 F‖)
    (hminus : α ≤ ‖membranePlaneColumn 0 F - membranePlaneColumn 1 F‖)
    (ν : E3) (hν : ‖ν‖ = α)
    (h0ν : inner ℝ (membranePlaneColumn 0 F) ν = 0)
    (h1ν : inner ℝ (membranePlaneColumn 1 F) ν = 0) :
    (α ≤ ‖membranePlaneColumn 0
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0)) +
          membranePlaneColumn 1
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0))‖ ∧
      α ≤ ‖membranePlaneColumn 0
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0)) -
          membranePlaneColumn 1
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0))‖) ∧
    (α ≤ ‖membranePlaneColumn 0
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0)) +
          membranePlaneColumn 1
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0))‖ ∧
      α ≤ ‖membranePlaneColumn 0
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0)) -
          membranePlaneColumn 1
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 0))‖) ∧
    (α ≤ ‖membranePlaneColumn 0
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1)) +
          membranePlaneColumn 1
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1))‖ ∧
      α ≤ ‖membranePlaneColumn 0
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1)) -
          membranePlaneColumn 1
          (F + BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1))‖) ∧
    (α ≤ ‖membranePlaneColumn 0
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1)) +
          membranePlaneColumn 1
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1))‖ ∧
      α ≤ ‖membranePlaneColumn 0
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1)) -
          membranePlaneColumn 1
          (F - BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate 1))‖) := by
  have hgeom (ep em : ℝ) (hep : ep ^ 2 = 1) (hem : em ^ 2 = 1) :=
    orthogonal_shift_preserves_sum_difference_threshold_signs
      (membranePlaneColumn 0 F) (membranePlaneColumn 1 F) ν hα hplus hminus
      hν h0ν h1ν hep hem
  have hpp := hgeom 1 1 (by norm_num) (by norm_num)
  have hmm := hgeom (-1) (-1) (by norm_num) (by norm_num)
  have hpm := hgeom 1 (-1) (by norm_num) (by norm_num)
  have hmp := hgeom (-1) 1 (by norm_num) (by norm_num)
  have h0p := membranePlaneColumn_first_add_rankOne F (toTgt3 ν)
  have h1p := membranePlaneColumn_second_add_first_rankOne F (toTgt3 ν)
  have h0m := membranePlaneColumn_first_sub_rankOne F (toTgt3 ν)
  have h1m := membranePlaneColumn_second_sub_first_rankOne F (toTgt3 ν)
  have h0p' := membranePlaneColumn_first_add_second_rankOne F (toTgt3 ν)
  have h1p' := membranePlaneColumn_second_add_rankOne F (toTgt3 ν)
  have h0m' := membranePlaneColumn_first_sub_second_rankOne F (toTgt3 ν)
  have h1m' := membranePlaneColumn_second_sub_rankOne F (toTgt3 ν)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [h0p, h1p, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hpp
  · rw [h0m, h1m]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hmm
  · rw [h0p', h1p']
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hpm
  · rw [h0m', h1m']
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hmp

/-- A rank-one perturbation of either coordinate column by a common normal creates both
intermediate tests, without assuming them for the original matrix. -/
theorem membrane_coordinate_shift_creates_threshold
    (F : Mat 3 2) {α : ℝ} (hα : 0 ≤ α) (ν : E3) (hν : ‖ν‖ = α)
    (h0ν : inner ℝ (membranePlaneColumn 0 F) ν = 0)
    (h1ν : inner ℝ (membranePlaneColumn 1 F) ν = 0)
    (j : Fin 2) {ε : ℝ} (hε : ε ^ 2 = 1) :
    α ≤ ‖membranePlaneColumn 0
        (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
          (membranePlaneCoordinate j)) +
        membranePlaneColumn 1
        (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
          (membranePlaneCoordinate j))‖ ∧
      α ≤ ‖membranePlaneColumn 0
        (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
          (membranePlaneCoordinate j)) -
        membranePlaneColumn 1
        (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
          (membranePlaneCoordinate j))‖ := by
  have hcol (i : Fin 2) :
      membranePlaneColumn i
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j)) =
        membranePlaneColumn i F + if i = j then ε • ν else 0 := by
    rw [membranePlaneColumn_add, membranePlaneColumn_rankOne_coordinate]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij]
  have hgeomPlus := orthogonal_shift_creates_sum_difference_threshold_signs
    (membranePlaneColumn 0 F) (membranePlaneColumn 1 F) ν hα hν h0ν h1ν hε hε
  have hgeomMinus := orthogonal_shift_creates_sum_difference_threshold_signs
    (membranePlaneColumn 0 F) (membranePlaneColumn 1 F) ν hα hν h0ν h1ν hε
    (by rw [neg_sq]; exact hε)
  fin_cases j
  · have h0 := hcol 0
    have h1 := hcol 1
    simpa [h0, h1, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hgeomPlus
  · have h0 := hcol 0
    have h1 := hcol 1
    simpa [h0, h1, sub_eq_add_neg, add_assoc, add_comm, add_left_comm,
      sub_smul] using hgeomMinus

/-- All four vertices of the coordinate diamond satisfy the intermediate condition.
The signs in this statement are the four signs in the rank-one-convex diamond inequality. -/
theorem membrane_four_coordinate_shifts_create_threshold
    (F : Mat 3 2) {α : ℝ} (hα : 0 ≤ α) (ν : E3) (hν : ‖ν‖ = α)
    (h0ν : inner ℝ (membranePlaneColumn 0 F) ν = 0)
    (h1ν : inner ℝ (membranePlaneColumn 1 F) ν = 0) :
    (∀ j : Fin 2, ∀ ε : ℝ, ε ^ 2 = 1 →
      α ≤ ‖membranePlaneColumn 0
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j)) +
          membranePlaneColumn 1
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j))‖ ∧
        α ≤ ‖membranePlaneColumn 0
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j)) -
          membranePlaneColumn 1
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j))‖) := by
  intro j ε hε
  exact membrane_coordinate_shift_creates_threshold F hα ν hν h0ν h1ν j hε

/-- The rank-one perturbations used in the diamond have a uniform operator-norm bound
depending only on the prescribed normal length. -/
theorem membrane_coordinate_rankOne_norm_bound
    {α ε : ℝ} (hα : 0 ≤ α) (ν : E3) (hν : ‖ν‖ = α)
    (j : Fin 2) (hε : ε ^ 2 = 1) :
    ‖BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
        (membranePlaneCoordinate j)‖ ≤
      (‖membranePlaneCoordinate 0‖ + ‖membranePlaneCoordinate 1‖ + 1) *
        ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α := by
  have habs : |ε| = 1 := by
    have hs : |ε| ^ 2 = 1 := by simpa only [sq_abs] using hε
    nlinarith [abs_nonneg ε]
  have hν' : ‖toTgt3 (ε • ν)‖ ≤ ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α := by
    calc
      ‖toTgt3 (ε • ν)‖ ≤ ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * ‖ε • ν‖ :=
        (toTgt3 : E3 →L[ℝ] Tgt 3).le_opNorm _
      _ = ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α := by
        rw [norm_smul, Real.norm_eq_abs, habs, one_mul, hν]
  have hj : ‖membranePlaneCoordinate j‖ ≤
      ‖membranePlaneCoordinate 0‖ + ‖membranePlaneCoordinate 1‖ + 1 := by
    have h0 := norm_nonneg (membranePlaneCoordinate (0 : Fin 2))
    have h1 := norm_nonneg (membranePlaneCoordinate (1 : Fin 2))
    fin_cases j <;> dsimp [membranePlaneCoordinate] at * <;> nlinarith
  have hcoeff : 0 ≤
      (‖membranePlaneCoordinate 0‖ + ‖membranePlaneCoordinate 1‖ + 1) *
        ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hcoeff
  intro x
  have hb := (membranePlaneCoordinate j).le_opNorm x
  have hb' : |membranePlaneCoordinate j x| ≤
      ‖membranePlaneCoordinate j‖ * ‖x‖ := by
    simpa only [Real.norm_eq_abs] using hb
  simp only [BenBelgacemBennequin.rankOne,
    ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc
    |membranePlaneCoordinate j x| * ‖toTgt3 (ε • ν)‖ ≤
        (‖membranePlaneCoordinate j‖ * ‖x‖) *
          (‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α) := by
      exact mul_le_mul hb' hν' (by positivity) (by positivity)
    _ = ‖membranePlaneCoordinate j‖ *
          (‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α) * ‖x‖ := by ring
    _ ≤ (‖membranePlaneCoordinate 0‖ + ‖membranePlaneCoordinate 1‖ + 1) *
          (‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α) * ‖x‖ := by
      gcongr
    _ = ((‖membranePlaneCoordinate 0‖ + ‖membranePlaneCoordinate 1‖ + 1) *
          ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α) * ‖x‖ := by ring

/-- An elementary `p`-power estimate used to absorb a fixed additive perturbation into
the standard `1 + |F|^p` growth gauge. -/
theorem one_add_rpow_le_two_rpow_mul_one_add_rpow
    {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    (1 + x) ^ p ≤ 2 ^ p * (1 + x ^ p) := by
  have hbase : 1 + x ≤ 2 * max 1 x := by
    by_cases h : x ≤ 1
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h)]
      nlinarith
  have hpow : (1 + x) ^ p ≤ (2 * max 1 x) ^ p :=
    Real.rpow_le_rpow (by positivity : 0 ≤ 1 + x) hbase (by linarith)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity : 0 ≤ max 1 x)] at hpow
  have hmax : (max 1 x) ^ p ≤ 1 + x ^ p := by
    by_cases h : x ≤ 1
    · rw [max_eq_left h]
      simpa using (le_add_of_nonneg_right (Real.rpow_nonneg hx p) :
        1 ≤ (1 : ℝ) + x ^ p)
    · rw [max_eq_right (le_of_not_ge h)]
      exact le_add_of_nonneg_left (by positivity : 0 ≤ (1 : ℝ))
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) p))

/-- The intermediate estimate from the membrane example: `Z F` has `p`-growth on the
region where both diagonal column tests have size at least `α`. -/
def HasMembraneIntermediateGrowth (p α : ℝ) (Z : Mat 3 2 → ℝ≥0∞) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ F : Mat 3 2,
    α ≤ ‖membranePlaneColumn 0 F + membranePlaneColumn 1 F‖ →
    α ≤ ‖membranePlaneColumn 0 F - membranePlaneColumn 1 F‖ →
    Z F ≤ ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p))

/-- Step 1 of §2.2: a local growth estimate for `W₀W` yields the intermediate `p`-growth
estimate for its cell envelope. The proof uses the four-state rank-one laminate. -/
theorem membrane_intermediate_growth_of_local_bound
    {p α : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 ≤ p) (hα : 0 < α)
    (hlocal : ∃ c : ℝ, 0 < c ∧ ∀ ξ : Mat 3 2,
      α ≤ ‖cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)‖ →
      W0 W ξ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm ξ ^ p)))
    (hR : IsRankOneConvex (ZW (W0 W))) :
    HasMembraneIntermediateGrowth p α (ZW (W0 W)) := by
  obtain ⟨γ₀, hγ₀, hlocal⟩ := hlocal
  obtain ⟨K, hKpos, hK⟩ := exists_operator_norm_le_frobenius (m := 3) (N := 2)
  let B : ℝ := ‖membranePlaneCoordinate 0‖ + ‖membranePlaneCoordinate 1‖ + 1
  let C : ℝ := B * ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖
  let M : ℝ := Real.sqrt 6 * (K + 2 * C)
  let γ : ℝ := γ₀ * (1 + M ^ p * 2 ^ p)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ, hγ, fun F hplus hminus => ?_⟩
  let u := membranePlaneColumn 0 F
  let v := membranePlaneColumn 1 F
  obtain ⟨ν₀, hν₀, h0₀, h1₀⟩ := exists_nonzero_orthogonal_to_two u v
  let ν : E3 := ‖ν₀‖⁻¹ • ν₀
  have hν : ‖ν‖ = 1 := by
    simp [ν, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hν₀)),
      abs_of_pos (norm_pos_iff.mpr hν₀), hν₀]
  have h0 : inner ℝ u ν = 0 := by
    simp [ν, inner_smul_right, h0₀]
  have h1 : inner ℝ v ν = 0 := by
    simp [ν, inner_smul_right, h1₀]
  let a : Tgt 3 := toTgt3 ν
  let R₀ := BenBelgacemBennequin.rankOne a (membranePlaneCoordinate 0)
  let R₁ := BenBelgacemBennequin.rankOne a (membranePlaneCoordinate 1)
  have hR₀ : ‖R₀‖ ≤ C := by
    have h := membrane_coordinate_rankOne_norm_bound
      (α := 1) (ε := 1) (by norm_num) ν (by simpa using hν)
      0 (by norm_num)
    simpa [R₀, a, B, C] using h
  have hR₁ : ‖R₁‖ ≤ C := by
    have h := membrane_coordinate_rankOne_norm_bound
      (α := 1) (ε := 1) (by norm_num) ν (by simpa using hν)
      1 (by norm_num)
    simpa [R₁, a, B, C] using h
  have hFrob (s t : ℝ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
      matrixFrobeniusNorm (F + s • R₀ + t • R₁) ≤
        M * (1 + matrixFrobeniusNorm F) := by
    have hx : 0 ≤ matrixFrobeniusNorm F := by
      unfold matrixFrobeniusNorm
      positivity
    have hsabs : |s| = 1 := by
      have hsq : |s| ^ 2 = 1 := by simpa only [sq_abs] using hs
      nlinarith [abs_nonneg s]
    have htabs : |t| = 1 := by
      have hsq : |t| ^ 2 = 1 := by simpa only [sq_abs] using ht
      nlinarith [abs_nonneg t]
    have hshift0 : ‖s • R₀‖ ≤ C := by
      rw [norm_smul, Real.norm_eq_abs, hsabs, one_mul]
      exact hR₀
    have hshift1 : ‖t • R₁‖ ≤ C := by
      rw [norm_smul, Real.norm_eq_abs, htabs, one_mul]
      exact hR₁
    have hop : ‖F + s • R₀ + t • R₁‖ ≤ K * matrixFrobeniusNorm F + 2 * C := by
      calc
        ‖F + s • R₀ + t • R₁‖ ≤ ‖F + s • R₀‖ + ‖t • R₁‖ := norm_add_le _ _
        _ ≤ ‖F‖ + ‖s • R₀‖ + ‖t • R₁‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ K * matrixFrobeniusNorm F + 2 * C := by
          nlinarith [hK F, hshift0, hshift1]
    calc
      matrixFrobeniusNorm (F + s • R₀ + t • R₁) ≤
          Real.sqrt 6 * ‖F + s • R₀ + t • R₁‖ := by
        simpa using matrixFrobeniusNorm_le_sqrt_card_mul_norm 3 2
          (F + s • R₀ + t • R₁)
      _ ≤ Real.sqrt 6 * (K * matrixFrobeniusNorm F + 2 * C) := by gcongr
      _ ≤ M * (1 + matrixFrobeniusNorm F) := by
        dsimp [M]
        have hK0 : 0 ≤ K := le_of_lt hKpos
        nlinarith [mul_nonneg hK0 hx, mul_nonneg hC hx]
  have hpower (s t : ℝ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
      matrixFrobeniusNorm (F + s • R₀ + t • R₁) ^ p ≤
        M ^ p * 2 ^ p * (1 + matrixFrobeniusNorm F ^ p) := by
    have hx : 0 ≤ matrixFrobeniusNorm F := by
      unfold matrixFrobeniusNorm
      positivity
    have hnorm0 : 0 ≤ matrixFrobeniusNorm (F + s • R₀ + t • R₁) := by
      unfold matrixFrobeniusNorm
      positivity
    calc
      _ ≤ (M * (1 + matrixFrobeniusNorm F)) ^ p :=
        Real.rpow_le_rpow hnorm0 (hFrob s t hs ht) (by linarith)
      _ = M ^ p * (1 + matrixFrobeniusNorm F) ^ p :=
        Real.mul_rpow (le_of_lt hM) (by positivity)
      _ ≤ M ^ p * (2 ^ p * (1 + matrixFrobeniusNorm F ^ p)) := by
        exact mul_le_mul_of_nonneg_left
          (one_add_rpow_le_two_rpow_mul_one_add_rpow hp hx)
          (Real.rpow_nonneg (le_of_lt hM) p)
      _ = M ^ p * 2 ^ p * (1 + matrixFrobeniusNorm F ^ p) := by ring
  have hstate (s t : ℝ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
      ZW (W0 W) (F + s • R₀ + t • R₁) ≤
        ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) := by
    have harea := cross_area_of_orthogonal_four_shift u v ν hα.le hplus hminus hν h0 h1 hs ht
    have hcolumns :
        membranePlaneColumn 0 (F + s • R₀ + t • R₁) = u + s • ν ∧
        membranePlaneColumn 1 (F + s • R₀ + t • R₁) = v + t • ν := by
      constructor
      · simp [R₀, R₁, a, u, membranePlaneColumn_add,
          membranePlaneColumn_smul, membranePlaneColumn_rankOne_coordinate]
      · simp [R₀, R₁, a, v, membranePlaneColumn_add,
          membranePlaneColumn_smul, membranePlaneColumn_rankOne_coordinate]
    have harea' : α ≤ ‖cross
        (membranePlaneColumn 0 (F + s • R₀ + t • R₁))
        (membranePlaneColumn 1 (F + s • R₀ + t • R₁))‖ := by
      simpa [hcolumns.1, hcolumns.2] using harea
    have hlocal' := hlocal (F + s • R₀ + t • R₁) harea'
    have hle : ZW (W0 W) (F + s • R₀ + t • R₁) ≤
        W0 W (F + s • R₀ + t • R₁) := ZW_le_of_isQuasiconvex_domain _
    have hreal : γ₀ * (1 + matrixFrobeniusNorm (F + s • R₀ + t • R₁) ^ p) ≤
        γ * (1 + matrixFrobeniusNorm F ^ p) := by
      dsimp [γ, M]
      have hp0 : 0 ≤ p := by linarith
      have hnorm0 : 0 ≤ matrixFrobeniusNorm (F + s • R₀ + t • R₁) := by
        unfold matrixFrobeniusNorm
        positivity
      have hxF : 0 ≤ matrixFrobeniusNorm F := by
        unfold matrixFrobeniusNorm
        positivity
      have hFpow : 0 ≤ matrixFrobeniusNorm F ^ p := Real.rpow_nonneg hxF p
      nlinarith [hpower s t hs ht, hγ₀.le, Real.rpow_nonneg (le_of_lt hM) p,
        Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]
    calc
      ZW (W0 W) (F + s • R₀ + t • R₁) ≤ W0 W (F + s • R₀ + t • R₁) := hle
      _ ≤ ENNReal.ofReal
          (γ₀ * (1 + matrixFrobeniusNorm (F + s • R₀ + t • R₁) ^ p)) := hlocal'
      _ ≤ ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) := ENNReal.ofReal_le_ofReal hreal
  have hdiamond := rankOneConvex_diamond_shift (ZW (W0 W)) hR F a
    (membranePlaneCoordinate 0 + membranePlaneCoordinate 1)
    (membranePlaneCoordinate 0 - membranePlaneCoordinate 1)
  have hterm₀ : F + R₀ + R₁ =
      F + BenBelgacemBennequin.rankOne a
        (membranePlaneCoordinate 0 + membranePlaneCoordinate 1) := by
    dsimp [R₀, R₁]
    rw [rankOne_add_covector]
    module
  have hterm₁ : F + R₀ - R₁ =
      F + BenBelgacemBennequin.rankOne a
        (membranePlaneCoordinate 0 - membranePlaneCoordinate 1) := by
    dsimp [R₀, R₁]
    rw [rankOne_sub_covector]
    module
  have hterm₂ : F - R₀ + R₁ =
      F - BenBelgacemBennequin.rankOne a
        (membranePlaneCoordinate 0 - membranePlaneCoordinate 1) := by
    dsimp [R₀, R₁]
    rw [rankOne_sub_covector]
    module
  have hterm₃ : F - R₀ - R₁ =
      F - BenBelgacemBennequin.rankOne a
        (membranePlaneCoordinate 0 + membranePlaneCoordinate 1) := by
    dsimp [R₀, R₁]
    rw [rankOne_add_covector]
    module
  have hstates :
      ZW (W0 W) (F + R₀ + R₁) ≤ ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) ∧
      ZW (W0 W) (F + R₀ - R₁) ≤ ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) ∧
      ZW (W0 W) (F - R₀ + R₁) ≤ ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) ∧
      ZW (W0 W) (F - R₀ - R₁) ≤ ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hstate 1 1 (by norm_num) (by norm_num)
      simpa using h
    · have h := hstate 1 (-1) (by norm_num) (by norm_num)
      convert h using 1 <;> congr 1 <;> module
    · have h := hstate (-1) 1 (by norm_num) (by norm_num)
      convert h using 1 <;> congr 1 <;> module
    · have h := hstate (-1) (-1) (by norm_num) (by norm_num)
      convert h using 1 <;> congr 1 <;> module
  have hdiamond' : ZW (W0 W) F ≤ ENNReal.ofReal
      (γ * (1 + matrixFrobeniusNorm F ^ p)) := by
    calc
      ZW (W0 W) F ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) *
          (ZW (W0 W) (F + R₀ + R₁) + ZW (W0 W) (F + R₀ - R₁) +
           ZW (W0 W) (F - R₀ + R₁) + ZW (W0 W) (F - R₀ - R₁)) := by
        rw [hterm₀, hterm₁, hterm₂, hterm₃]
        exact hdiamond
      _ ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) *
          (ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) +
           ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) +
           ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) +
           ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p))) := by
        gcongr
        · exact hstates.1
        · exact hstates.2.1
        · exact hstates.2.2.1
        · exact hstates.2.2.2
      _ = ENNReal.ofReal (γ * (1 + matrixFrobeniusNorm F ^ p)) := by
        let y := γ * (1 + matrixFrobeniusNorm F ^ p)
        have hnormF : 0 ≤ matrixFrobeniusNorm F := by
          unfold matrixFrobeniusNorm
          positivity
        have hy : 0 ≤ y := by
          dsimp [y]
          positivity
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) =
            ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num
        have hsum : ENNReal.ofReal y + ENNReal.ofReal y + ENNReal.ofReal y +
            ENNReal.ofReal y = ENNReal.ofReal (4 * y) := by
          have hadd : ENNReal.ofReal y + ENNReal.ofReal y = ENNReal.ofReal (y + y) :=
            (ENNReal.ofReal_add hy hy).symm
          calc
            ENNReal.ofReal y + ENNReal.ofReal y + ENNReal.ofReal y + ENNReal.ofReal y =
                (ENNReal.ofReal y + ENNReal.ofReal y) +
                  (ENNReal.ofReal y + ENNReal.ofReal y) := by ac_rfl
            _ = ENNReal.ofReal (y + y) + (ENNReal.ofReal y + ENNReal.ofReal y) := by
              rw [hadd]
            _ = ENNReal.ofReal (y + y) + ENNReal.ofReal (y + y) := by rw [hadd]
            _ = ENNReal.ofReal ((y + y) + (y + y)) :=
              (ENNReal.ofReal_add (add_nonneg hy hy) (add_nonneg hy hy)).symm
            _ = ENNReal.ofReal (4 * y) := by congr 1 <;> ring
        change ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal y + ENNReal.ofReal y + ENNReal.ofReal y + ENNReal.ofReal y) =
            ENNReal.ofReal y
        calc
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) *
              (ENNReal.ofReal y + ENNReal.ofReal y + ENNReal.ofReal y + ENNReal.ofReal y) =
              ENNReal.ofReal (1 / 4) * ENNReal.ofReal (4 * y) := by rw [hhalf, hsum]
          _ = ENNReal.ofReal y := by
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            congr 1
            ring
  exact hdiamond'

/-- The classical Hyp1 statement supplies the local estimate used in the laminate argument. -/
theorem membrane_intermediate_growth_of_Hyp1
    {p α : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 ≤ p) (hα : 0 < α) (hHyp1 : Hyp1 p W)
    (hR : IsRankOneConvex (ZW (W0 W))) :
    HasMembraneIntermediateGrowth p α (ZW (W0 W)) :=
  membrane_intermediate_growth_of_local_bound hp hα
    (W0_has_growth_of_cross_lower_bound hp hα hHyp1) hR

/-- Step 2 of the `m = N + 1` example: a finite rank-one-convex integrand satisfying
the intermediate estimate has global `p`-growth. A common orthogonal normal moves every
matrix into the intermediate region at each of the four vertices of the coordinate diamond. -/
theorem membrane_hasGrowth_of_intermediate
    {p α : ℝ} {Z : Mat 3 2 → ℝ≥0∞} (hp : 1 < p) (hα : 0 < α)
    (hR : IsRankOneConvex Z) (hIntermediate : HasMembraneIntermediateGrowth p α Z) :
    HasGrowth p Z := by
  obtain ⟨γ, hγ, hγbound⟩ := hIntermediate
  obtain ⟨K, hK, hKbound⟩ := exists_operator_norm_le_frobenius (m := 3) (N := 2)
  let B : ℝ := ‖membranePlaneCoordinate 0‖ + ‖membranePlaneCoordinate 1‖ + 1
  let C : ℝ := B * ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖ * α
  let A : ℝ := Real.sqrt 6 * (K + C)
  let H : ℝ := A ^ p * 2 ^ p
  let G : ℝ := γ * (1 + H)
  have hKpos : 0 < K := hK
  have hp0 : 0 < p := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨G, hG, fun F => ?_⟩
  let a := membranePlaneColumn 0 F
  let b := membranePlaneColumn 1 F
  obtain ⟨ν, hν, hνa, hνb⟩ :=
    exists_vector_of_norm_orthogonal_to_two a b (α := α) hα.le
  have hgeom := membrane_four_coordinate_shifts_create_threshold F hα.le ν hν hνa hνb
  let c₀ := membranePlaneCoordinate 0
  let c₁ := membranePlaneCoordinate 1
  let R₀ := BenBelgacemBennequin.rankOne (toTgt3 ν) c₀
  let R₁ := BenBelgacemBennequin.rankOne (toTgt3 ν) c₁
  have hneg (j : Fin 2) :
      BenBelgacemBennequin.rankOne (-toTgt3 ν) (membranePlaneCoordinate j) =
        -BenBelgacemBennequin.rankOne (toTgt3 ν) (membranePlaneCoordinate j) := by
    ext x i
    simp [BenBelgacemBennequin.rankOne, ContinuousLinearMap.smulRight_apply]
  have hstateBound (j : Fin 2) (ε : ℝ) (hε : ε ^ 2 = 1) :
      Z (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
          (membranePlaneCoordinate j)) ≤ ENNReal.ofReal
        (G * (1 + matrixFrobeniusNorm F ^ p)) := by
    have htests := hgeom j ε hε
    have hmid := hγbound
      (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
        (membranePlaneCoordinate j)) htests.1 htests.2
    have hRnorm := membrane_coordinate_rankOne_norm_bound hα.le ν hν j hε
    have hx : 0 ≤ matrixFrobeniusNorm F := by
      unfold matrixFrobeniusNorm
      positivity
    have hFop : ‖F‖ ≤ K * matrixFrobeniusNorm F := hKbound F
    have hshiftop :
        ‖F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
          (membranePlaneCoordinate j)‖ ≤ K * matrixFrobeniusNorm F + C := by
      calc
        _ ≤ ‖F‖ + ‖BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
              (membranePlaneCoordinate j)‖ := norm_add_le _ _
        _ ≤ K * matrixFrobeniusNorm F + C := by
          gcongr
    have hshiftFrob :
        matrixFrobeniusNorm
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j)) ≤ A * (1 + matrixFrobeniusNorm F) := by
      calc
        _ ≤ Real.sqrt 6 *
              ‖F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
                (membranePlaneCoordinate j)‖ := by
          exact matrixFrobeniusNorm_le_sqrt_card_mul_norm 3 2 _
        _ ≤ Real.sqrt 6 * (K * matrixFrobeniusNorm F + C) :=
          mul_le_mul_of_nonneg_left hshiftop (by positivity)
        _ ≤ Real.sqrt 6 * ((K + C) * (1 + matrixFrobeniusNorm F)) := by
          gcongr
          nlinarith [mul_nonneg hC hx]
        _ = A * (1 + matrixFrobeniusNorm F) := by
          dsimp [A]
          ring
    have hshiftpow :
        matrixFrobeniusNorm
            (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
              (membranePlaneCoordinate j)) ^ p ≤
          H * (1 + matrixFrobeniusNorm F ^ p) := by
      have hshiftNonneg : 0 ≤ matrixFrobeniusNorm
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j)) := by
        unfold matrixFrobeniusNorm
        positivity
      calc
        _ ≤ (A * (1 + matrixFrobeniusNorm F)) ^ p :=
          Real.rpow_le_rpow hshiftNonneg hshiftFrob hp0.le
        _ = A ^ p * (1 + matrixFrobeniusNorm F) ^ p := by
          rw [Real.mul_rpow (le_of_lt hA) (by positivity)]
        _ ≤ A ^ p * (2 ^ p * (1 + matrixFrobeniusNorm F ^ p)) := by
          gcongr
          exact one_add_rpow_le_two_rpow_mul_one_add_rpow hp.le hx
        _ = H * (1 + matrixFrobeniusNorm F ^ p) := by
          simp [H, mul_assoc]
    have hreal : γ * (1 + matrixFrobeniusNorm
          (F + BenBelgacemBennequin.rankOne (toTgt3 (ε • ν))
            (membranePlaneCoordinate j)) ^ p) ≤
        G * (1 + matrixFrobeniusNorm F ^ p) := by
      have hxp : 0 ≤ matrixFrobeniusNorm F ^ p := Real.rpow_nonneg hx p
      calc
        _ ≤ γ * (1 + H * (1 + matrixFrobeniusNorm F ^ p)) := by gcongr
        _ ≤ γ * (1 + H) * (1 + matrixFrobeniusNorm F ^ p) := by
          change γ * (1 + H * (1 + matrixFrobeniusNorm F ^ p)) ≤
            γ * (1 + H) * (1 + matrixFrobeniusNorm F ^ p)
          nlinarith [mul_nonneg hH hxp]
        _ = G * (1 + matrixFrobeniusNorm F ^ p) := by simp [G, mul_assoc]
    exact hmid.trans (ENNReal.ofReal_le_ofReal hreal)
  have h0p := hstateBound 0 1 (by norm_num)
  have h1p := hstateBound 1 1 (by norm_num)
  have h1m := hstateBound 1 (-1) (by norm_num)
  have h0m := hstateBound 0 (-1) (by norm_num)
  have hdiamond := rankOneConvex_diamond_shift Z hR F (toTgt3 ν) c₀ c₁
  have hsum : Z (F + R₀) + Z (F + R₁) + Z (F - R₁) + Z (F - R₀) ≤
      4 * ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
    have h0p' : Z (F + R₀) ≤ ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
      simpa [R₀, c₀] using h0p
    have h1p' : Z (F + R₁) ≤ ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
      simpa [R₁, c₁] using h1p
    have h1m' : Z (F - R₁) ≤ ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
      simpa [R₁, c₁, hneg 1, sub_eq_add_neg] using h1m
    have h0m' : Z (F - R₀) ≤ ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
      simpa [R₀, c₀, hneg 0, sub_eq_add_neg] using h0m
    calc
      Z (F + R₀) + Z (F + R₁) + Z (F - R₁) + Z (F - R₀) ≤
          ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) +
            ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) +
            ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) +
            ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
        exact add_le_add (add_le_add (add_le_add h0p' h1p') h1m') h0m'
      _ = 4 * ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by ring
  have hquarter : (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 4) := by
    calc
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) =
          ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2 : ℝ)) :=
        (ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))).symm
      _ = ENNReal.ofReal (1 / 4) := by congr 1 <;> norm_num
  calc
    Z F ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) *
        (Z (F + R₀) + Z (F + R₁) + Z (F - R₁) + Z (F - R₀)) := by
      simpa [R₀, R₁, c₀, c₁, add_comm, add_left_comm, add_assoc] using hdiamond
    _ ≤ ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
      rw [hquarter]
      calc
        ENNReal.ofReal (1 / 4) *
            (Z (F + R₀) + Z (F + R₁) + Z (F - R₁) + Z (F - R₀)) ≤
          ENNReal.ofReal (1 / 4) *
            (4 * ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p))) := by
          have hc : 0 ≤ ENNReal.ofReal (1 / 4 : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hsum hc
        _ = ENNReal.ofReal (G * (1 + matrixFrobeniusNorm F ^ p)) := by
          let t : ℝ := G * (1 + matrixFrobeniusNorm F ^ p)
          have hfx : 0 ≤ matrixFrobeniusNorm F := by
            unfold matrixFrobeniusNorm
            positivity
          have ht : 0 ≤ t := mul_nonneg hG.le
            (add_nonneg (by norm_num) (Real.rpow_nonneg hfx p))
          change ENNReal.ofReal (1 / 4) * (4 * ENNReal.ofReal t) = ENNReal.ofReal t
          calc
            ENNReal.ofReal (1 / 4) * (4 * ENNReal.ofReal t) =
                ENNReal.ofReal (1 / 4) *
                  (ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal t) := by norm_num
            _ = ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((4 : ℝ) * t) := by
              rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
            _ = ENNReal.ofReal ((1 / 4 : ℝ) * ((4 : ℝ) * t)) := by
              rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 4 : ℝ))]
            _ = ENNReal.ofReal t := by congr 1 <;> ring

set_option maxHeartbeats 200000

/-- The membrane infimum is infinite precisely when every completion has infinite energy. -/
theorem W0_eq_top_iff_all_completions_eq_top {W : Mat 3 3 → ℝ≥0∞}
    (ξ : Mat 3 2) :
    W0 W ξ = ⊤ ↔ ∀ ζ : Tgt 3, W (matJoin ξ ζ) = ⊤ := by
  constructor
  · intro h ζ
    have hle : W0 W ξ ≤ W (matJoin ξ ζ) := iInf_le _ ζ
    rw [h] at hle
    exact top_le_iff.mp hle
  · intro h
    apply le_antisymm le_top
    apply le_iInf
    intro ζ
    rw [h ζ]

/-- Under the determinant constraint `Cst1prime`, `W₀W` is finite exactly when
some choice of the transverse column gives a nonsingular 3×3 matrix. -/
theorem W0_ne_top_iff_exists_nonsingular_completion
    {W : Mat 3 3 → ℝ≥0∞} (hCst : Cst1prime W) (ξ : Mat 3 2) :
    W0 W ξ ≠ ⊤ ↔ ∃ ζ : Tgt 3, matDet (matJoin ξ ζ) ≠ 0 := by
  change ¬ (W0 W ξ = ⊤) ↔ ∃ ζ : Tgt 3, matDet (matJoin ξ ζ) ≠ 0
  rw [W0_eq_top_iff_all_completions_eq_top (W := W) ξ]
  constructor
  · intro hall
    by_contra hnone
    apply hall
    intro ζ
    apply (hCst (matJoin ξ ζ)).2
    by_contra hdet
    exact hnone ⟨ζ, hdet⟩
  · rintro ⟨ζ, hdet⟩ hall
    exact hdet ((hCst (matJoin ξ ζ)).1 (hall ζ))

/-- If the plane map already collapses a nonzero direction, adjoining any transverse
column still leaves a singular three-dimensional map. -/
theorem matDet_join_eq_zero_of_not_injective
    (ξ : Mat 3 2) (ζ : Tgt 3)
    (hξ : ¬ Function.Injective (ξ : Sp 2 → Sp 3)) :
    matDet (matJoin ξ ζ) = 0 := by
  have hnot : ¬ Function.Injective (matJoin ξ ζ : Sp 3 → Sp 3) := by
    intro hj
    apply hξ
    intro x y hxy
    have hxy' : inclPlane x = inclPlane y := by
      apply hj
      calc
        (matJoin ξ ζ) (inclPlane x) = ξ x := by
          have heq := congrArg (fun f : Sp 2 →L[ℝ] Sp 3 => f x)
            (matJoin_comp_inclPlane ξ ζ)
          exact heq
        _ = ξ y := hxy
        _ = (matJoin ξ ζ) (inclPlane y) := by
          have heq := congrArg (fun f : Sp 2 →L[ℝ] Sp 3 => f y)
            (matJoin_comp_inclPlane ξ ζ)
          exact heq.symm
    have hxy'' : x 0 = y 0 ∧ x 1 = y 1 := by
      simpa [inclPlane] using hxy'
    ext i
    fin_cases i
    · exact hxy''.1
    · exact hxy''.2
  change LinearMap.det (matJoin ξ ζ : Sp 3 →ₗ[ℝ] Sp 3) = 0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hker
  have hinj : Function.Injective (matJoin ξ ζ : Sp 3 →ₗ[ℝ] Sp 3) :=
    LinearMap.ker_eq_bot.mp hker
  exact hnot hinj

/-- Under `Cst1prime`, a noninjective plane gradient has infinite membrane density:
every completion has determinant zero, hence infinite original energy. -/
theorem W0_eq_top_of_not_injective
    {W : Mat 3 3 → ℝ≥0∞} (hCst : Cst1prime W) (ξ : Mat 3 2)
    (hξ : ¬ Function.Injective (ξ : Sp 2 → Sp 3)) :
    W0 W ξ = ⊤ := by
  rw [W0_eq_top_iff_all_completions_eq_top]
  intro ζ
  exact (hCst (matJoin ξ ζ)).2 (matDet_join_eq_zero_of_not_injective ξ ζ hξ)

/-- An injective plane map has a transverse vector outside its range, since its range has
dimension two inside the three-dimensional target. -/
theorem exists_vector_not_mem_range_of_injective_plane
    (ξ : Mat 3 2) (hξ : Function.Injective (ξ : Sp 2 → Sp 3)) :
    ∃ ζ : Tgt 3, ζ ∉ LinearMap.range (ξ : Sp 2 →ₗ[ℝ] Sp 3) := by
  have hrank : Module.finrank ℝ (LinearMap.range (ξ : Sp 2 →ₗ[ℝ] Sp 3)) = 2 := by
    rw [LinearMap.finrank_range_of_inj hξ]
    simp
  have hnotTop : LinearMap.range (ξ : Sp 2 →ₗ[ℝ] Sp 3) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hrank
    norm_num at hrank
  by_contra h
  apply hnotTop
  ext ζ
  constructor
  · intro _
    simp
  · intro _
    by_contra hζ
    exact h ⟨ζ, hζ⟩

/-- Explicit action of a joined matrix: the first two coordinates are sent through `ξ`,
and the third coordinate multiplies the transverse column. -/
theorem matJoin_apply_plane_plus_transverse
    (ξ : Mat 3 2) (ζ : Tgt 3) (x : Sp 3) :
    (matJoin ξ ζ) x = ξ (membranePlaneProjection x) + x 2 • ζ := by
  simp [matJoin, membranePlaneProjection]

/-- A plane-injective map together with a vector outside its range gives an injective
three-dimensional completion. -/
theorem matJoin_injective_of_plane_injective_of_not_mem_range
    (ξ : Mat 3 2) (ζ : Tgt 3)
    (hξ : Function.Injective (ξ : Sp 2 → Sp 3))
    (hζ : ζ ∉ LinearMap.range (ξ : Sp 2 →ₗ[ℝ] Sp 3)) :
    Function.Injective (matJoin ξ ζ : Sp 3 → Sp 3) := by
  intro x y hxy
  have hzero : (matJoin ξ ζ) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  rw [matJoin_apply_plane_plus_transverse] at hzero
  by_cases ht : (x - y) 2 = 0
  · have hpzero : ξ (membranePlaneProjection (x - y)) = 0 := by
      simpa [ht] using hzero
    have hp : membranePlaneProjection (x - y) = 0 := by
      apply hξ
      simpa using hpzero
    have hcoords : x - y = 0 := by
      ext i
      fin_cases i
      · have := congrArg (fun z : Sp 2 => z 0) hp
        simpa [membranePlaneProjection] using this
      · have := congrArg (fun z : Sp 2 => z 1) hp
        simpa [membranePlaneProjection] using this
      · simpa using ht
    exact sub_eq_zero.mp hcoords
  · have hξp : ξ (membranePlaneProjection (x - y)) = -((x - y) 2 • ζ) :=
      eq_neg_of_add_eq_zero_left hzero
    let t : ℝ := (x - y) 2
    have ht0 : t ≠ 0 := ht
    have hscalar : (-t⁻¹) * (-t) = 1 := by field_simp
    have hscale : ξ ((-(((x - y) 2)⁻¹)) • membranePlaneProjection (x - y)) = ζ := by
      calc
        ξ ((-(((x - y) 2)⁻¹)) • membranePlaneProjection (x - y)) =
            (-(((x - y) 2)⁻¹)) • ξ (membranePlaneProjection (x - y)) := map_smul ξ _ _
        _ = (-(((x - y) 2)⁻¹)) • (-((x - y) 2 • ζ)) := by rw [hξp]
        _ = -(((-t⁻¹) * t) • ζ) := by
          rw [smul_neg, smul_smul]
        _ = ((-t⁻¹) * (-t)) • ζ := by
          rw [← neg_smul]
          congr 1
          ring
        _ = ζ := by rw [hscalar, one_smul]
    exfalso
    apply hζ
    exact ⟨-(((x - y) 2)⁻¹) • membranePlaneProjection (x - y), hscale⟩

/-- The preceding geometric completion is nonsingular, hence `W₀` is finite at every
injective plane gradient under `Cst1prime`. -/
theorem W0_ne_top_of_injective
    {W : Mat 3 3 → ℝ≥0∞} (hCst : Cst1prime W) (ξ : Mat 3 2)
    (hξ : Function.Injective (ξ : Sp 2 → Sp 3)) :
    W0 W ξ ≠ ⊤ := by
  obtain ⟨ζ, hζ⟩ := exists_vector_not_mem_range_of_injective_plane ξ hξ
  apply (W0_ne_top_iff_exists_nonsingular_completion hCst ξ).2
  refine ⟨ζ, ?_⟩
  intro hdet
  have hjoin : Function.Injective (matJoin ξ ζ : Sp 3 → Sp 3) :=
    matJoin_injective_of_plane_injective_of_not_mem_range ξ ζ hξ hζ
  have hker : LinearMap.ker (matJoin ξ ζ : Sp 3 →ₗ[ℝ] Sp 3) ≠ ⊥ :=
    (LinearMap.det_eq_zero_iff_ker_ne_bot).mp hdet
  exact hker (LinearMap.ker_eq_bot.mpr hjoin)

/-- Under `Cst1prime`, the effective domain of the membrane density consists exactly of
injective (rank-two) plane gradients. -/
theorem W0_ne_top_iff_injective_plane
    {W : Mat 3 3 → ℝ≥0∞} (hCst : Cst1prime W) (ξ : Mat 3 2) :
    W0 W ξ ≠ ⊤ ↔ Function.Injective (ξ : Sp 2 → Sp 3) := by
  constructor
  · intro hfinite
    by_contra hξ
    exact hfinite (W0_eq_top_of_not_injective hCst ξ hξ)
  · exact W0_ne_top_of_injective hCst ξ

/-- Under `Cst1prime`, the finite-valued domain of `W₀W` is open. This is the open-domain
input needed for the lamination argument in the `m=N+1` growth theorem. -/
theorem isOpen_set_W0_ne_top
    {W : Mat 3 3 → ℝ≥0∞} (hCst : Cst1prime W) :
    IsOpen {ξ : Mat 3 2 | W0 W ξ ≠ ⊤} := by
  have hset : {ξ : Mat 3 2 | W0 W ξ ≠ ⊤} =
      ⋃ ζ : Tgt 3, {ξ : Mat 3 2 | matDet (matJoin ξ ζ) ≠ 0} := by
    ext ξ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact W0_ne_top_iff_exists_nonsingular_completion hCst ξ
  rw [hset]
  apply isOpen_iUnion
  intro ζ
  have hcont : Continuous (fun ξ : Mat 3 2 => matDet (matJoin ξ ζ)) := by
    exact ContinuousLinearMap.continuous_det.comp (by fun_prop [matJoin])
  exact isOpen_ne.preimage hcont

/-- A sequentially weakly lower-semicontinuous minorant gives the relaxation lower bound.
This is the lower-bound half of the integral representation argument in §2.1. -/
theorem energy_liminf_lower_bound_of_SWLSC_minorant
    {m : ℕ} {p : ℝ} {Ω : Set (Sp 2)}
    {U W : Mat m 2 → ℝ≥0∞}
    (hLSC : IsSWLSC (ENNReal.ofReal p) Ω U)
    (hminor : ∀ F, U F ≤ W F)
    (u : ℕ → W1p 2 m (ENNReal.ofReal p) Ω)
    (v : W1p 2 m (ENNReal.ofReal p) Ω)
    (hweak : WeakW1pTendsto (ENNReal.ofReal p) Ω u v) :
    energy U v ≤ liminf (fun n => energy W (u n)) atTop := by
  have hbase := hLSC u v hweak
  have hpoint (n : ℕ) : energy U (u n) ≤ energy W (u n) := by
    unfold energy
    apply lintegral_mono
    intro x
    exact hminor ((u n).grad x)
  have hmono : liminf (fun n => energy U (u n)) atTop ≤
      liminf (fun n => energy W (u n)) atTop := by
    rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
    apply iSup_le
    intro k
    apply le_iSup_of_le k
    apply le_iInf
    intro n
    apply le_iInf
    intro hkn
    exact iInf_le_of_le n (iInf_le_of_le hkn (hpoint n))
  exact hbase.trans hmono

/-- Coercivity descends through the membrane infimum over the third column. -/
theorem W0_isCoercive {p : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 0 < p) (hcoer : IsCoercive p W) : IsCoercive p (W0 W) := by
  obtain ⟨C, hC, hCW⟩ := hcoer
  obtain ⟨D, hD, hDnorm⟩ := exists_matJoin_frobenius_bound
  refine ⟨C / D ^ p, div_pos hC (Real.rpow_pos_of_pos hD p), ?_⟩
  intro ξ
  apply le_iInf
  intro ζ
  have hx := hDnorm ξ ζ
  have hxpow : matrixFrobeniusNorm ξ ^ p ≤
      D ^ p * matrixFrobeniusNorm (matJoin ξ ζ) ^ p := by
    calc
      matrixFrobeniusNorm ξ ^ p ≤
          (D * matrixFrobeniusNorm (matJoin ξ ζ)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hx hp.le
      _ = D ^ p * matrixFrobeniusNorm (matJoin ξ ζ) ^ p :=
        Real.mul_rpow (le_of_lt hD) (norm_nonneg _)
  have hDp : 0 < D ^ p := Real.rpow_pos_of_pos hD p
  have hreal : (C / D ^ p) * matrixFrobeniusNorm ξ ^ p ≤
      C * matrixFrobeniusNorm (matJoin ξ ζ) ^ p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hDp]
    have hmul := mul_le_mul_of_nonneg_left hxpow hC.le
    nlinarith
  calc
    ENNReal.ofReal ((C / D ^ p) * matrixFrobeniusNorm ξ ^ p) ≤
        ENNReal.ofReal (C * matrixFrobeniusNorm (matJoin ξ ζ) ^ p) :=
      ENNReal.ofReal_le_ofReal hreal
    _ ≤ W (matJoin ξ ζ) := hCW (matJoin ξ ζ)

/-- Dimension-two specialization of the cited Acerbi--Fusco theorem.  The named
classical theorem remains an explicit input here; this bridge only performs the
specialization in the domain dimension and keeps all target dimensions. -/
theorem acerbiFuscoTheorem2_of_acerbiFusco
    (hAF : acerbiFuscoTheorem) : acerbiFuscoTheorem2 := by
  intro p Ω W hΩ hp hW hWfinite hQ hGrowth
  exact hAF 3 2 p Ω W hΩ hp hW hWfinite hQ hGrowth

/-- Coercive weak recovery in the precise dimensions used for a membrane: no
separate cell-formula hypothesis is needed, since `QW = ZW` is proved for the
finite continuous integrand. -/
theorem dacorognaWeakRecovery_3x2_lipschitz
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hW : Continuous W) (hWfinite : ∀ F, W F ≠ ⊤)
    (hGrowth : HasGrowth p W) (hcoer : IsCoercive p W) :
    ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      ∃ u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω,
        WeakW1pTendsto (ENNReal.ofReal p) Ω u v ∧
        Tendsto (fun n => energy W (u n)) atTop
          (𝓝 (∫⁻ x in Ω, QW W (v.grad x))) := by
  have hZWqc : IsQuasiconvex (ZW W) := by
    rw [← QW_eq_ZW_of_continuous_quasiconvex W
      (continuous_ZW_of_finite hWfinite)
      (isQuasiconvex_ZW_of_aff0_energy_density
        (Aff0EnergyDensityOnUnitCube_of_gradient_compact_approximation
          aff0GradientCompactApproximation_proof) hWfinite)]
    exact QW_isQuasiconvex W
  have hformula : QW W = ZW W :=
    QW_eq_ZW_of_continuous_quasiconvex W (continuous_ZW_of_finite hWfinite) hZWqc
  exact dacorognaWeakRecovery_lipschitz_plane hp hΩ hWfinite
    hGrowth hcoer hformula

/-- The Dacorogna formula for the membrane dimensions, from the plane recovery
sequence and the two-dimensional Acerbi--Fusco theorem. -/
theorem generalThRelax_3x2_of_acerbiFusco2_QW_growth
    (hAF : acerbiFuscoTheorem2) :
    ∀ (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞),
      GoodDomain Ω → 1 < p → Continuous W →
      (∀ F, W F ≠ ⊤) → HasGrowth p (QW W) → IsCoercive p W →
      QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
        relaxedEnergy (ENNReal.ofReal p) Ω W v =
          ∫⁻ x in Ω, QW W (v.grad x) := by
  intro p Ω W hΩ hp hW hWfinite hQgrowth hcoer
  have hZWqc : IsQuasiconvex (ZW W) := by
    rw [← QW_eq_ZW_of_continuous_quasiconvex W
      (continuous_ZW_of_finite hWfinite)
      (isQuasiconvex_ZW_of_aff0_energy_density
        (Aff0EnergyDensityOnUnitCube_of_gradient_compact_approximation
          aff0GradientCompactApproximation_proof) hWfinite)]
    exact QW_isQuasiconvex W
  have hZWcont : Continuous (ZW W) := continuous_ZW_of_finite hWfinite
  have hformula : QW W = ZW W :=
    QW_eq_ZW_of_continuous_quasiconvex W hZWcont hZWqc
  have hQcont : Continuous (QW W) := by rw [hformula]; exact hZWcont
  have hQqc : IsQuasiconvex (QW W) := by rw [hformula]; exact hZWqc
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F htop
    have hle : QW W F ≤ W F := by
      rw [hformula]
      exact ZW_le_of_isQuasiconvex_domain F
    exact hWfinite F (top_le_iff.mp (htop ▸ hle))
  have hQswlsc : IsSWLSC (ENNReal.ofReal p) Ω (QW W) :=
    hAF p Ω (QW W) hΩ hp hQcont hQfinite hQqc hQgrowth
  have hrec := dacorognaWeakRecovery_lipschitz_plane_of_QW_growth hp hΩ
    hQfinite hQgrowth hcoer hformula
  refine ⟨hformula, ?_⟩
  intro v
  apply le_antisymm
  · unfold relaxedEnergy
    obtain ⟨u, huweak, huenergy⟩ := hrec v
    calc
      (⨅ u', ⨅ _ : WeakW1pTendsto (ENNReal.ofReal p) Ω u' v,
        liminf (fun n => energy W (u' n)) atTop) ≤
        ⨅ _ : WeakW1pTendsto (ENNReal.ofReal p) Ω u v,
          liminf (fun n => energy W (u n)) atTop := iInf_le _ u
      _ ≤ liminf (fun n => energy W (u n)) atTop := iInf_le _ huweak
      _ = ∫⁻ x in Ω, QW W ((v).grad x) := huenergy.liminf_eq
  · unfold relaxedEnergy
    apply le_iInf
    intro u
    apply le_iInf
    intro huweak
    exact energy_liminf_lower_bound_of_SWLSC_minorant hQswlsc
      (fun F => by
        rw [hformula]
        exact ZW_le_of_isQuasiconvex_domain F) u v huweak

/-- The form of §2.1 that is useful for the membrane density: the original integrand may take
the value `∞`. It is enough that its cell envelope is finite and has `p`-growth. The
quasiconvexification formula, Acerbi--Fusco lower bound, and coercive recovery sequence then
give the full weak-relaxation representation. -/
theorem generalThRelax_3x2_of_acerbiFusco2_ZW_finite_growth
    (hAF : acerbiFuscoTheorem2) :
    ∀ (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞),
      GoodDomain Ω → 1 < p → (∀ F, ZW W F ≠ ⊤) →
      HasGrowth p (ZW W) → IsCoercive p W →
      QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
        relaxedEnergy (ENNReal.ofReal p) Ω W v =
          ∫⁻ x in Ω, QW W (v.grad x) := by
  intro p Ω W hΩ hp hZfinite hZgrowth hcoer
  have hZWcont : Continuous (ZW W) := continuous_ZW_of_finite_values hZfinite
  have hZWqc : IsQuasiconvex (ZW W) :=
    isQuasiconvex_ZW_of_finite_ZW
      aff0GradientCompactApproximation_proof hZfinite
  have hformula : QW W = ZW W :=
    QW_eq_ZW_of_ZW_finite aff0GradientCompactApproximation_proof hZfinite
  have hQcont : Continuous (QW W) := by rw [hformula]; exact hZWcont
  have hQqc : IsQuasiconvex (QW W) := by rw [hformula]; exact hZWqc
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F
    rw [hformula]
    exact hZfinite F
  have hQgrowth : HasGrowth p (QW W) := by
    obtain ⟨c, hc, hgrowth⟩ := hZgrowth
    exact ⟨c, hc, fun F => by rw [hformula]; exact hgrowth F⟩
  have hQswlsc : IsSWLSC (ENNReal.ofReal p) Ω (QW W) :=
    hAF p Ω (QW W) hΩ hp hQcont hQfinite hQqc hQgrowth
  have hrec := dacorognaWeakRecovery_lipschitz_plane_of_QW_growth
    hp hΩ hQfinite hQgrowth hcoer hformula
  refine ⟨hformula, ?_⟩
  intro v
  apply le_antisymm
  · unfold relaxedEnergy
    obtain ⟨u, huweak, huenergy⟩ := hrec v
    calc
      (⨅ u', ⨅ _ : WeakW1pTendsto (ENNReal.ofReal p) Ω u' v,
        liminf (fun n => energy W (u' n)) atTop) ≤
        ⨅ _ : WeakW1pTendsto (ENNReal.ofReal p) Ω u v,
          liminf (fun n => energy W (u n)) atTop := iInf_le _ u
      _ ≤ liminf (fun n => energy W (u n)) atTop := iInf_le _ huweak
      _ = ∫⁻ x in Ω, QW W (v.grad x) := huenergy.liminf_eq
  · unfold relaxedEnergy
    apply le_iInf
    intro u
    apply le_iInf
    intro huweak
    exact energy_liminf_lower_bound_of_SWLSC_minorant hQswlsc
      (fun F => by
        rw [hformula]
        exact ZW_le_of_isQuasiconvex_domain F) u v huweak

/-- The §2.1 relaxation formula applies to the membrane example once the
intermediate-growth criterion of §2.2 is available. The rank-one convexity
argument upgrades that criterion to global growth, after which the finite-cell
formula and coercive recovery theorem give the relaxed energy. -/
theorem generalThRelax_3x2_of_intermediate_growth
    (hAF : acerbiFuscoTheorem2)
    (p α : ℝ) (Ω : Set (Sp 2)) (V : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p) (hα : 0 < α)
    (hZfinite : ∀ F, ZW V F ≠ ⊤)
    (hcoer : IsCoercive p V)
    (hIntermediate : HasMembraneIntermediateGrowth p α (ZW V)) :
    QW V = ZW V ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω V v =
        ∫⁻ x in Ω, QW V (v.grad x) := by
  have hZWcont : Continuous (ZW V) := continuous_ZW_of_finite_values hZfinite
  have hZWqc : IsQuasiconvex (ZW V) :=
    isQuasiconvex_ZW_of_finite_ZW
      aff0GradientCompactApproximation_proof hZfinite
  have hRankOne : IsRankOneConvex (ZW V) :=
    quasiconvex_finite_imp_rankOneConvex_proof 3 2 (ZW V)
      hZWcont.measurable hZfinite hZWqc
  have hGrowth : HasGrowth p (ZW V) :=
    membrane_hasGrowth_of_intermediate hp hα hRankOne hIntermediate
  exact generalThRelax_3x2_of_acerbiFusco2_ZW_finite_growth
    hAF p Ω V hΩ hp hZfinite hGrowth hcoer

/-- GeneralThRelax specialized to the membrane reduction `W₀W`. The original
three-dimensional density may be infinite on a large set: the hypotheses concern
the finite, coercive cell envelope of `W₀W`, so no finiteness assumption on `W₀W`
is made. The intermediate estimate and finite cell envelope suffice. -/
theorem membrane_generalThRelax_of_intermediate_growth
    (hAF : acerbiFuscoTheorem2)
    {p α : ℝ} (Ω : Set (Sp 2)) (W : Mat 3 3 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p) (hα : 0 < α)
    (hcoer : IsCoercive p W)
    (hZfinite : ∀ F, ZW (W0 W) F ≠ ⊤)
    (hIntermediate : HasMembraneIntermediateGrowth p α (ZW (W0 W))) :
    QW (W0 W) = ZW (W0 W) ∧
      ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
        relaxedEnergy (ENNReal.ofReal p) Ω (W0 W) v =
          ∫⁻ x in Ω, QW (W0 W) (v.grad x) := by
  have hp0 : 0 < p := by linarith
  have hcoer0 : IsCoercive p (W0 W) := W0_isCoercive hp0 hcoer
  exact generalThRelax_3x2_of_intermediate_growth hAF p α Ω (W0 W)
    hΩ hp hα hZfinite hcoer0 hIntermediate

/-- The original Dacorogna hypothesis `HasGrowth p W` implies the relaxed-growth
hypothesis of §2.1 because `QW W ≤ W`. -/
theorem dacorognaFormula_3x2_of_acerbiFusco2
    (hAF : acerbiFuscoTheorem2) :
    ∀ (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞),
      GoodDomain Ω → 1 < p → Continuous W →
      (∀ F, W F ≠ ⊤) → HasGrowth p W → IsCoercive p W →
      QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
        relaxedEnergy (ENNReal.ofReal p) Ω W v =
          ∫⁻ x in Ω, QW W (v.grad x) := by
  intro p Ω W hΩ hp hW hWfinite hGrowth hcoer
  have hQGrowth : HasGrowth p (QW W) := by
    obtain ⟨c, hc, hbound⟩ := hGrowth
    refine ⟨c, hc, fun F => ?_⟩
    exact (QW_le_integrand W F).trans (hbound F)
  exact generalThRelax_3x2_of_acerbiFusco2_QW_growth hAF p Ω W hΩ hp hW
    hWfinite hQGrowth hcoer

/-- The membrane-target instance of the relaxation formula follows directly from the
explicitly named classical Acerbi--Fusco theorem, by first specializing it to plane domains. -/
theorem dacorognaFormula_3x2_of_acerbiFusco
    (hAF : acerbiFuscoTheorem) :
    ∀ (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞),
      GoodDomain Ω → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) →
      HasGrowth p W → IsCoercive p W →
      QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
        relaxedEnergy (ENNReal.ofReal p) Ω W v =
          ∫⁻ x in Ω, QW W (v.grad x) :=
  dacorognaFormula_3x2_of_acerbiFusco2 (acerbiFuscoTheorem2_of_acerbiFusco hAF)

/-- Direct `m = 3, N = 2` Dacorogna theorem. Its recovery half is the coercive
plane-recovery construction above; the lower bound is the specialized
Acerbi--Fusco theorem. -/
theorem dacorognaTheorem2_of_acerbiFuscoTheorem2
    (hAF : acerbiFuscoTheorem2) : dacorognaTheorem2 := by
  intro p Ω W hΩ hp hW hWfinite hGrowth hcoer
  exact dacorognaFormula_3x2_of_acerbiFusco2 hAF p Ω W hΩ hp hW hWfinite
    hGrowth hcoer

/-- The same fixed-dimensional Dacorogna result follows from the cited
classical Acerbi--Fusco theorem after its `3 × 2` specialization. -/
theorem dacorognaTheorem2_of_acerbiFusco
    (hAF : acerbiFuscoTheorem) : dacorognaTheorem2 :=
  dacorognaTheorem2_of_acerbiFuscoTheorem2 (acerbiFuscoTheorem2_of_acerbiFusco hAF)

end

end BenBelgacemBennequin
