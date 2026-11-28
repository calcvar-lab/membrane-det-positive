import BenBelgacemBennequin.IntroScalar

/-!
# The absolute determinant is not convex
-/

open scoped ENNReal NNReal
open Homogenization
open MeasureTheory

namespace BenBelgacemBennequin

noncomputable section

variable {N : ℕ}

/-- The determinant null-Lagrangian identity, stated explicitly for the Lipschitz zero-boundary
test class of `IntroStatement`. This is the classical cited ingredient used to prove the
quasiconvexity of `|det|`; it is a hypothesis here, not an axiom. -/
def DeterminantNullLagrangian (N : ℕ) : Prop :=
  ∀ (F : Mat N N) (φ : Sp N → Tgt N),
    φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt N)) →
      ∫ y in unitCube N, matDet (F + fderiv ℝ φ y) = matDet F

/-- The absolute determinant is quasiconvex under the explicit determinant null-Lagrangian
identity. -/
theorem absDet_quasiconvex_of_determinantNullLagrangian (hL : DeterminantNullLagrangian N) :
    IsQuasiconvex (fun F : Mat N N => ENNReal.ofReal |matDet F|) := by
  intro F φ hφ
  have hNL := hL F φ hφ
  have h := MeasureTheory.enorm_integral_le_lintegral_enorm
    (μ := volume.restrict (unitCube N)) (fun y : Sp N => matDet (F + fderiv ℝ φ y))
  rw [hNL] at h
  simpa only [Real.enorm_eq_ofReal_abs] using h

/-- The continuous linear map represented by the diagonal matrix with diagonal `d`. -/
def detDiagonalMap (d : Fin N → ℝ) : Mat N N :=
  ContinuousLinearMap.pi fun i => d i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i

/-- The determinant of a diagonal map is the product of its diagonal entries. -/
theorem matDet_detDiagonalMap (d : Fin N → ℝ) :
    matDet (detDiagonalMap d) = ∏ i, d i := by
  have hmat : LinearMap.toMatrix' (detDiagonalMap d).toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [detDiagonalMap, LinearMap.toMatrix'_apply, LinearMap.pi_apply]
    · simp [detDiagonalMap, LinearMap.toMatrix'_apply, LinearMap.pi_apply, hij]
  calc
    matDet (detDiagonalMap d) =
        (LinearMap.toMatrix' (detDiagonalMap d).toLinearMap).det :=
          (LinearMap.det_toMatrix' (detDiagonalMap d).toLinearMap).symm
    _ = (Matrix.diagonal d).det := by rw [hmat]
    _ = ∏ i, d i := Matrix.det_diagonal

/-- The absolute determinant is not convex in any square dimension greater than one. -/
theorem absDet_not_convex_of_one_lt (hN : 1 < N) :
    ¬ IsConvexW (fun F : Mat N N => ENNReal.ofReal |matDet F|) := by
  have hNpos : 0 < N := by omega
  have hNne1 : N ≠ 1 := ne_of_gt hN
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let dA : Fin N → ℝ := fun i => if i = 0 then 1 else if i = 1 then 0 else 1
  let dB : Fin N → ℝ := fun i => if i = 0 then 0 else if i = 1 then 1 else 1
  let dM : Fin N → ℝ := fun i => if i = 0 then (1 / 2 : ℝ) else
    if i = 1 then (1 / 2 : ℝ) else 1
  let A := detDiagonalMap dA
  let B := detDiagonalMap dB
  let M := detDiagonalMap dM
  have h01 : (0 : Fin N) ≠ 1 := by
    intro h
    have hx := congrArg Fin.val h
    norm_num at hx
    exact hNne1 hx
  have hdetA : matDet A = 0 := by
    change matDet (detDiagonalMap dA) = 0
    rw [matDet_detDiagonalMap]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin N)) (by simp [dA, h01, hNne1])
  have hdetB : matDet B = 0 := by
    change matDet (detDiagonalMap dB) = 0
    rw [matDet_detDiagonalMap]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin N)) (by simp [dB, hNne1])
  have hmem1 : (1 : Fin N) ∈ Finset.univ.erase (0 : Fin N) := by
    simp only [Finset.mem_erase, Finset.mem_univ]
    exact ⟨h01.symm, trivial⟩
  have hrem : ∏ i ∈ (Finset.univ.erase (0 : Fin N)).erase (1 : Fin N), dM i = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hi
    simp [dM, hi.1, hi.2, hNne1]
  have hprodM : (∏ i, dM i) = (1 / 4 : ℝ) := by
    rw [← Finset.prod_erase_mul Finset.univ dM (Finset.mem_univ (0 : Fin N)),
      ← Finset.prod_erase_mul (Finset.univ.erase (0 : Fin N)) dM hmem1, hrem]
    norm_num [dM]
  have hdetM : matDet M = (1 / 4 : ℝ) := by
    change matDet (detDiagonalMap dM) = (1 / 4 : ℝ)
    rw [matDet_detDiagonalMap, hprodM]
  have hmid : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = M := by
    ext x i
    by_cases hi0 : i = 0
    · subst i
      simp [A, B, M, detDiagonalMap, dA, dB, dM, hNne1]
    · by_cases hi1 : i = 1
      · subst i
        simp [A, B, M, detDiagonalMap, dA, dB, dM, h01, hNne1]
      · simp [A, B, M, detDiagonalMap, dA, dB, dM, hi0, hi1, hNne1]
        ring
  intro hconv
  have h := hconv A B (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hmid' : (1 / 2 : ℝ) • A + (1 - (1 / 2 : ℝ)) • B = M := by norm_num; exact hmid
  rw [hmid'] at h
  change ENNReal.ofReal |matDet M| ≤
    ENNReal.ofReal (1 / 2) * ENNReal.ofReal |matDet A| +
      ENNReal.ofReal (1 - 1 / 2) * ENNReal.ofReal |matDet B| at h
  rw [hdetA, hdetB, hdetM] at h
  norm_num at h

/-- The target theorem on the absolute determinant, with the classical null-Lagrangian identity
for the determinant exposed as an explicit hypothesis. The non-convexity half is unconditional. -/
theorem absDet_quasiconvex_not_convex_of_determinantNullLagrangian
    (hNull : ∀ N : ℕ, 1 < N → DeterminantNullLagrangian (N := N)) :
    absDet_quasiconvex_not_convex := by
  intro N hN
  exact ⟨absDet_quasiconvex_of_determinantNullLagrangian (hNull N hN),
    absDet_not_convex_of_one_lt hN⟩

end

end BenBelgacemBennequin
