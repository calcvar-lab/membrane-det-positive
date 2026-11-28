import BenBelgacemBennequin.MeshCombinatorics
import BenBelgacemBennequin.EdgeFrame

/-! Finite triangle, vertex, and interior-edge data for assembling the local smoothings. -/
namespace BenBelgacemBennequin

open Set

/-- Data for a finite affine triangulation with labeled interior edges. Each
edge has two distinct endpoints, two distinct incident triangles, and an
orthonormal tangent/normal frame in the parameter plane. -/
structure MeshEdgeGeometry (ι κ ε : Type*) [Fintype ι] [Fintype κ] [Fintype ε] where
  affine : AffineFiniteMeshMap ι
  incidence : FiniteTriangleIncidence ι κ
  triangle_eq_hull : ∀ i,
    affine.mesh.triangles i =
      convexHull ℝ (incidence.position '' (↑(incidence.cells i) : Set κ))
  endpoints : ε → κ × κ
  endpoints_distinct : ∀ e, (endpoints e).1 ≠ (endpoints e).2
  incident : ε → ι × ι
  incident_distinct : ∀ e, (incident e).1 ≠ (incident e).2
  endpoints_in_first : ∀ e,
    (endpoints e).1 ∈ incidence.cells (incident e).1 ∧
    (endpoints e).2 ∈ incidence.cells (incident e).1
  endpoints_in_second : ∀ e,
    (endpoints e).1 ∈ incidence.cells (incident e).2 ∧
    (endpoints e).2 ∈ incidence.cells (incident e).2
  shared_edge : ∀ e,
    affine.mesh.triangles (incident e).1 ∩ affine.mesh.triangles (incident e).2 =
      segment ℝ (incidence.position (endpoints e).1)
        (incidence.position (endpoints e).2)
  /-- Every pair of triangles sharing exactly two vertex labels has an edge
  label, in one orientation or the other. -/
  edge_complete : ∀ i j, i ≠ j →
    Set.ncard ((↑(incidence.cells i) : Set κ) ∩ ↑(incidence.cells j)) = 2 →
    ∃ e, incident e = (i, j) ∨ incident e = (j, i)
  tangent : ε → E2
  normal : ε → E2
  edgeLength : ε → ℝ
  edgeLength_pos : ∀ e, 0 < edgeLength e
  edge_vector : ∀ e,
    incidence.position (endpoints e).2 - incidence.position (endpoints e).1 =
      edgeLength e • tangent e
  tangent_unit : ∀ e, ‖tangent e‖ = 1
  normal_unit : ∀ e, ‖normal e‖ = 1
  tangent_normal_orthogonal : ∀ e, inner ℝ (tangent e) (normal e) = 0
  frame_reconstruct : ∀ e x,
    x = incidence.position (endpoints e).1 +
      (edgeChart (incidence.position (endpoints e).1) (tangent e) (normal e) x).1 •
        tangent e +
      (edgeChart (incidence.position (endpoints e).1) (tangent e) (normal e) x).2 •
        normal e
  first_triangle_side : ∀ e x, x ∈ affine.mesh.triangles (incident e).1 →
    0 ≤ inner ℝ (x - incidence.position (endpoints e).1) (normal e)
  second_triangle_side : ∀ e x, x ∈ affine.mesh.triangles (incident e).2 →
    inner ℝ (x - incidence.position (endpoints e).1) (normal e) ≤ 0

end BenBelgacemBennequin
