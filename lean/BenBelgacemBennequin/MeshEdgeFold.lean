import BenBelgacemBennequin.MeshEdgeLocal
import BenBelgacemBennequin.MeshJacobian
import BenBelgacemBennequin.EdgeBand

/-! Positive common normal on an affine mesh edge. -/
namespace BenBelgacemBennequin

open Set
open scoped RealInnerProductSpace

/-- The two cell normals are nonzero because each affine part has rank two. -/
theorem MeshEdgeGeometry.edge_cross_ne_zero
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) :
    cross (M.edgeXi1 e) (M.edgeXi2First e) ≠ 0 ∧
      cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠ 0 := by
  have hfirst : 0 < jacobian2Linear (M.affine.linearPart (M.incident e).1) :=
    jacobian2Linear_pos_of_injective
      (M.affine.linearPart_injective (M.incident e).1)
  have hsecond : 0 < jacobian2Linear (M.affine.linearPart (M.incident e).2) :=
    jacobian2Linear_pos_of_injective
      (M.affine.linearPart_injective (M.incident e).2)
  constructor
  · apply norm_pos_iff.mp
    change 0 < ‖cross
      (M.affine.linearPart (M.incident e).1 (M.tangent e))
      (M.affine.linearPart (M.incident e).1 (M.normal e))‖
    rw [jacobian2Linear_frame _ (M.tangent_unit e) (M.normal_unit e)
      (M.tangent_normal_orthogonal e)]
    exact hfirst
  · apply norm_pos_iff.mp
    change 0 < ‖cross
      (M.affine.linearPart (M.incident e).1 (M.tangent e))
      (M.affine.linearPart (M.incident e).2 (M.normal e))‖
    rw [M.tangent_derivative_agree e,
      jacobian2Linear_frame _ (M.tangent_unit e) (M.normal_unit e)
        (M.tangent_normal_orthogonal e)]
    exact hsecond

/-- Under injectivity of the edge cone on a coordinate ball, the two normal
vectors have a common strictly positive testing direction. -/
theorem MeshEdgeGeometry.edge_fold_normal_pos
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x₁ r : ℝ} (hr : 0 < r)
    (hinj : InjOn (edgeCone (M.edgeXi1 e) (M.edgeXi2First e)
      (M.edgeXi2Second e)) (Metric.ball (x₁, 0) r)) :
    let n := cross (M.edgeXi1 e) (M.edgeXi2First e);
    let p := cross (M.edgeXi1 e) (M.edgeXi2Second e);
    let ν := unitDirection n + unitDirection p;
    ν ≠ 0 ∧ 0 < ⟪n, ν⟫ ∧ 0 < ⟪p, ν⟫ := by
  dsimp
  obtain ⟨hn, hp⟩ := M.edge_cross_ne_zero e
  have hξ : M.edgeXi1 e ≠ 0 := by
    intro hz
    exact hn (by simp [hz])
  exact foldNormal_pos hn hp (no_fold_of_injOn hξ hr hinj)

end BenBelgacemBennequin
