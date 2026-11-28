import BenBelgacemBennequin.MeshEdgeGeometry

/-! Rank two of an affine triangle gives positive Euclidean area. -/
namespace BenBelgacemBennequin

/-- An injective linear map from the plane to three-space has positive
two-dimensional Jacobian. -/
theorem jacobian2Linear_pos_of_injective {A : E2 →L[ℝ] E3}
    (hA : Function.Injective A) : 0 < jacobian2Linear A := by
  have hb : LinearIndependent ℝ (basisVector : Fin 2 → E2) := by
    have he : (basisVector : Fin 2 → E2) =
        ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) := by
      funext i
      simp [basisVector, EuclideanSpace.basisFun_apply]
    rw [he]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  have hker : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hA
  have hcols : LinearIndependent ℝ (fun i : Fin 2 => A (basisVector i)) := by
    simpa [Function.comp_def] using hb.map' A.toLinearMap hker
  have hcoord : LinearIndependent ℝ
      (fun i : Fin 2 => (WithLp.ofLp (A (basisVector i)) : Fin 3 → ℝ)) := by
    simpa [Function.comp_def] using hcols.map'
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective)
  have hcross : cross (A (basisVector 0)) (A (basisVector 1)) ≠ 0 := by
    intro hzero
    have hzero' : crossProduct (WithLp.ofLp (A (basisVector 0)))
        (WithLp.ofLp (A (basisVector 1))) = 0 := by
      apply WithLp.toLp_injective 2
      simpa [cross] using hzero
    have hli : LinearIndependent ℝ
        ![WithLp.ofLp (A (basisVector 0)), WithLp.ofLp (A (basisVector 1))] := by
      convert hcoord using 1
      funext i
      fin_cases i <;> rfl
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli) hzero'
  exact norm_pos_iff.mpr hcross

/-- Local injectivity on the affine cells yields one positive area bound for
every cell of a nonempty finite mesh. -/
theorem AffineFiniteMeshMap.exists_uniform_jacobian {ι : Type*}
    [Fintype ι] [Nonempty ι] (M : AffineFiniteMeshMap ι) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ i, δ₁ ≤ jacobian2Linear (M.linearPart i) :=
  exists_uniform_positive_cell_jacobian M.linearPart
    (fun i => jacobian2Linear_pos_of_injective (M.linearPart_injective i))

end BenBelgacemBennequin
