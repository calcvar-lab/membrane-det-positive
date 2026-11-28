import BenBelgacemBennequin.MeshEdgeLocal
import BenBelgacemBennequin.SmoothingLayout

/-! The local affine edge formulas required by a smoothing layout. -/
namespace BenBelgacemBennequin

open Set

/-- If a rhombus about a mesh edge stays inside the two incident triangles,
the map has the exact `edgeCone` formula throughout that rhombus. -/
theorem MeshEdgeGeometry.edge_form_of_rhombus_cover
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (slope : ℝ)
    (hcover : ∀ e x,
      0 < (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 →
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
      |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| <
        slope * min
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1
          (M.edgeLength e -
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1) →
      x ∈ M.affine.mesh.triangles (M.incident e).1 ∪
        M.affine.mesh.triangles (M.incident e).2) :
    ∀ e x,
      0 < (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 →
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
      |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| <
        slope * min
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1
          (M.edgeLength e -
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1) →
      M.affine.map x =
        M.affine.map (M.incidence.position (M.endpoints e).1) +
          edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x) := by
  intro e x h1 h2 h3
  rcases hcover e x h1 h2 h3 with hi | hj
  · exact M.edgeCone_on_first e hi
  · exact M.edgeCone_on_second e hj

/-- The affine map changes along an edge by its length times the common
tangential derivative. -/
theorem MeshEdgeGeometry.edge_end_formula
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) :
    M.affine.map (M.incidence.position (M.endpoints e).1 +
        M.edgeLength e • M.tangent e) =
      M.affine.map (M.incidence.position (M.endpoints e).1) +
        M.edgeLength e • M.edgeXi1 e := by
  let s := M.incidence.position (M.endpoints e).1
  let t := M.incidence.position (M.endpoints e).2
  let i := (M.incident e).1
  have hs : s ∈ M.affine.mesh.triangles i := by
    have h : s ∈ M.affine.mesh.triangles i ∩
        M.affine.mesh.triangles (M.incident e).2 := by
      rw [M.shared_edge e]
      exact left_mem_segment ℝ s t
    exact h.1
  have ht : t ∈ M.affine.mesh.triangles i := by
    have h : t ∈ M.affine.mesh.triangles i ∩
        M.affine.mesh.triangles (M.incident e).2 := by
      rw [M.shared_edge e]
      exact right_mem_segment ℝ s t
    exact h.1
  have hpoint : s + M.edgeLength e • M.tangent e = t := by
    have h := M.edge_vector e
    change t - s = M.edgeLength e • M.tangent e at h
    rw [← h]
    abel
  change M.affine.map (s + M.edgeLength e • M.tangent e) =
    M.affine.map s + M.edgeLength e • M.affine.linearPart i (M.tangent e)
  rw [hpoint, M.affine.affine_on_cell i t ht, M.affine.affine_on_cell i s hs]
  have hlin := congrArg (M.affine.linearPart i) hpoint
  simp only [map_add, map_smul] at hlin
  rw [← hlin]
  abel

end BenBelgacemBennequin
