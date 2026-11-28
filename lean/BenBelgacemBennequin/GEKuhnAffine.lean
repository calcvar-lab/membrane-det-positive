import BenBelgacemBennequin.GEKuhnClosure

/-! Explicit Euclidean affine coefficients for the Kuhn interpolant on a
closed simplex. -/

namespace BenBelgacemBennequin

open Homogenization
open scoped NNReal

noncomputable section

/-- Linear part of the Kuhn affine formula in Euclidean coordinates. -/
def kuhnCellLinear (h : ℝ) (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2))
    (f : Sp 2 → Tgt 3) : E2 →L[ℝ] E3 :=
  ∑ j : Fin 2,
    ContinuousLinearMap.smulRight
      ((h⁻¹ : ℝ) • ((ContinuousLinearMap.proj (σ j)).comp toSp2.toContinuousLinearMap))
      (toTgt3.symm
        (f (kuhnVertex h k σ (j.1 + 1)) - f (kuhnVertex h k σ j.1)))

/-- Constant part of the Kuhn affine formula, written using fractional
coordinates at the origin to keep the interpolation formula unchanged. -/
def kuhnCellOffset (h : ℝ) (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2))
    (f : Sp 2 → Tgt 3) : E3 :=
  toTgt3.symm (f (kuhnVertex h k σ 0)) +
    ∑ j : Fin 2, kuhnFrac h k 0 (σ j) •
      toTgt3.symm (f (kuhnVertex h k σ (j.1 + 1)) - f (kuhnVertex h k σ j.1))

theorem kuhnCellLinear_apply (h : ℝ) (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2))
    (f : Sp 2 → Tgt 3) (x : E2) :
    kuhnCellLinear h k σ f x =
      ∑ j : Fin 2, (h⁻¹ * toSp2 x (σ j)) •
        toTgt3.symm (f (kuhnVertex h k σ (j.1 + 1)) - f (kuhnVertex h k σ j.1)) := by
  simp only [kuhnCellLinear, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1

/-- On the entire closed Kuhn triangle, the interpolant is an affine map with
the displayed continuous linear and constant parts. -/
theorem pwInterp_eq_clm_affine_on_kuhnTriangleCell {f : Sp 2 → Tgt 3} {h : ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) (x : E2)
    (hx : x ∈ kuhnTriangleCell h k σ) :
    toTgt3.symm (pwInterp h f (toSp2 x)) =
      kuhnCellLinear h k σ f x + kuhnCellOffset h k σ f := by
  rw [pwInterp_eq_formula_on_kuhnTriangleCell hf hh k σ x hx]
  rw [kuhnCellLinear_apply]
  simp only [kuhnCellOffset, map_sum, map_add, map_smul, map_sub]
  have hfrac (j : Fin 2) :
      kuhnFrac h k (toSp2 x) (σ j) =
        h⁻¹ * toSp2 x (σ j) + kuhnFrac h k 0 (σ j) := by
    simp [kuhnFrac, div_eq_mul_inv]
    ring
  have hstep (j : Fin 2) :
      kuhnVertex h k σ (j.1 + 1) = kuhnVertex h k σ (1 + j.1) := by
    congr 1 <;> omega
  have hsum :
      (∑ j : Fin 2, kuhnFrac h k (toSp2 x) (σ j) •
        (toTgt3.symm (f (kuhnVertex h k σ (j.1 + 1))) -
          toTgt3.symm (f (kuhnVertex h k σ j.1)))) =
      (∑ j : Fin 2, (h⁻¹ * toSp2 x (σ j)) •
        (toTgt3.symm (f (kuhnVertex h k σ (j.1 + 1))) -
          toTgt3.symm (f (kuhnVertex h k σ j.1)))) +
      (∑ j : Fin 2, kuhnFrac h k 0 (σ j) •
        (toTgt3.symm (f (kuhnVertex h k σ (j.1 + 1))) -
          toTgt3.symm (f (kuhnVertex h k σ j.1)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfrac j, add_smul]
  rw [hsum]
  simp_rw [hstep]
  abel_nf

/-- The Kuhn interpolant is injective on a closed cell whenever its affine
linear part there is injective. -/
theorem pwInterp_injOn_kuhnTriangleCell {f : Sp 2 → Tgt 3} {h : ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2))
    (hA : Function.Injective (kuhnCellLinear h k σ f)) :
    Set.InjOn (fun x : E2 => toTgt3.symm (pwInterp h f (toSp2 x)))
      (kuhnTriangleCell h k σ) := by
  intro x hx y hy hxy
  have hfx := pwInterp_eq_clm_affine_on_kuhnTriangleCell hf hh k σ x hx
  have hfy := pwInterp_eq_clm_affine_on_kuhnTriangleCell hf hh k σ y hy
  have hsum : kuhnCellLinear h k σ f x + kuhnCellOffset h k σ f =
      kuhnCellLinear h k σ f y + kuhnCellOffset h k σ f := by
    simpa [hfx, hfy] using hxy
  exact hA (add_right_cancel hsum)

end

end BenBelgacemBennequin
