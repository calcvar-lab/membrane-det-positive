import BenBelgacemBennequin.MeshEdgeGeometry
import BenBelgacemBennequin.EdgeFrame
import BenBelgacemBennequin.EdgeModel

/-! Tangential compatibility of the two affine pieces at an interior edge. -/
namespace BenBelgacemBennequin

open Set

/-- The common tangential and the two transverse derivatives at an edge. -/
def MeshEdgeGeometry.edgeXi1 {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) : E3 :=
  M.affine.linearPart (M.incident e).1 (M.tangent e)

def MeshEdgeGeometry.edgeXi2First {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) : E3 :=
  M.affine.linearPart (M.incident e).1 (M.normal e)

def MeshEdgeGeometry.edgeXi2Second {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) : E3 :=
  M.affine.linearPart (M.incident e).2 (M.normal e)

theorem brokenLine_of_nonneg (a b : E3) {t : ℝ} (ht : 0 ≤ t) :
    brokenLine a b t = t • a := by
  simp [brokenLine, max_eq_right ht, max_eq_left (by linarith : -t ≤ 0)]

theorem brokenLine_of_nonpos (a b : E3) {t : ℝ} (ht : t ≤ 0) :
    brokenLine a b t = t • b := by
  simp [brokenLine, max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), neg_smul]

/-- The two affine pieces agree in the tangential direction of their shared
edge. This is the common `ξ¹` used by `edgeCone`. -/
theorem MeshEdgeGeometry.tangent_derivative_agree
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) :
    M.affine.linearPart (M.incident e).1 (M.tangent e) =
      M.affine.linearPart (M.incident e).2 (M.tangent e) := by
  let s := M.incidence.position (M.endpoints e).1
  let t := M.incidence.position (M.endpoints e).2
  let i := (M.incident e).1
  let j := (M.incident e).2
  have hs : s ∈ M.affine.mesh.triangles i ∩ M.affine.mesh.triangles j := by
    rw [M.shared_edge e]
    exact left_mem_segment ℝ s t
  have ht : t ∈ M.affine.mesh.triangles i ∩ M.affine.mesh.triangles j := by
    rw [M.shared_edge e]
    exact right_mem_segment ℝ s t
  have hi : M.affine.linearPart i (t - s) = M.affine.map t - M.affine.map s := by
    rw [M.affine.affine_on_cell i t ht.1, M.affine.affine_on_cell i s hs.1,
      map_sub]
    abel
  have hj : M.affine.linearPart j (t - s) = M.affine.map t - M.affine.map s := by
    rw [M.affine.affine_on_cell j t ht.2, M.affine.affine_on_cell j s hs.2,
      map_sub]
    abel
  have heq : M.affine.linearPart i (t - s) = M.affine.linearPart j (t - s) :=
    hi.trans hj.symm
  rw [M.edge_vector e, map_smul, map_smul] at heq
  have hzero : M.edgeLength e •
      (M.affine.linearPart i (M.tangent e) -
        M.affine.linearPart j (M.tangent e)) = 0 := by
    rw [smul_sub, heq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero_iff_right
    (ne_of_gt (M.edgeLength_pos e))).mp hzero)

/-- On the first incident triangle the affine map is the positive branch of
the edge cone in `edgeChart` coordinates. -/
theorem MeshEdgeGeometry.edgeCone_on_first
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x : E2}
    (hx : x ∈ M.affine.mesh.triangles (M.incident e).1) :
    M.affine.map x = M.affine.map (M.incidence.position (M.endpoints e).1) +
      edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x) := by
  let s := M.incidence.position (M.endpoints e).1
  let t := M.incidence.position (M.endpoints e).2
  let i := (M.incident e).1
  let q := edgeChart s (M.tangent e) (M.normal e) x
  have hs : s ∈ M.affine.mesh.triangles i := by
    have h : s ∈ M.affine.mesh.triangles i ∩
        M.affine.mesh.triangles (M.incident e).2 := by
      rw [M.shared_edge e]
      exact left_mem_segment ℝ s t
    exact h.1
  have hcoord : x - s = q.1 • M.tangent e + q.2 • M.normal e := by
    have h := M.frame_reconstruct e x
    change x = s + q.1 • M.tangent e + q.2 • M.normal e at h
    conv_lhs => rw [h]
    abel
  have hside : 0 ≤ q.2 := M.first_triangle_side e x hx
  have hmap : M.affine.map x = M.affine.map s +
      q.1 • M.edgeXi1 e + q.2 • M.edgeXi2First e := by
    rw [M.affine.affine_on_cell i x hx, M.affine.affine_on_cell i s hs]
    have hlinear : M.affine.linearPart i x = M.affine.linearPart i s +
        q.1 • M.affine.linearPart i (M.tangent e) +
        q.2 • M.affine.linearPart i (M.normal e) := by
      have := congrArg (M.affine.linearPart i) hcoord
      simp only [map_sub, map_add, map_smul] at this
      calc
        M.affine.linearPart i x =
            (M.affine.linearPart i x - M.affine.linearPart i s) +
              M.affine.linearPart i s := by abel
        _ = M.affine.linearPart i s +
              q.1 • M.affine.linearPart i (M.tangent e) +
              q.2 • M.affine.linearPart i (M.normal e) := by rw [this]; abel
    rw [hlinear]
    simp [MeshEdgeGeometry.edgeXi1, MeshEdgeGeometry.edgeXi2First]
    abel
  rw [hmap]
  change M.affine.map s + q.1 • M.edgeXi1 e + q.2 • M.edgeXi2First e =
    M.affine.map s + edgeCone (M.edgeXi1 e) (M.edgeXi2First e)
      (M.edgeXi2Second e) q
  rw [edgeCone, brokenLine_of_nonneg _ _ hside]
  abel

/-- On the second incident triangle the affine map is the negative branch of
the same edge cone. -/
theorem MeshEdgeGeometry.edgeCone_on_second
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x : E2}
    (hx : x ∈ M.affine.mesh.triangles (M.incident e).2) :
    M.affine.map x = M.affine.map (M.incidence.position (M.endpoints e).1) +
      edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x) := by
  let s := M.incidence.position (M.endpoints e).1
  let t := M.incidence.position (M.endpoints e).2
  let j := (M.incident e).2
  let q := edgeChart s (M.tangent e) (M.normal e) x
  have hs : s ∈ M.affine.mesh.triangles j := by
    have h : s ∈ M.affine.mesh.triangles (M.incident e).1 ∩
        M.affine.mesh.triangles j := by
      rw [M.shared_edge e]
      exact left_mem_segment ℝ s t
    exact h.2
  have hcoord : x - s = q.1 • M.tangent e + q.2 • M.normal e := by
    have h := M.frame_reconstruct e x
    change x = s + q.1 • M.tangent e + q.2 • M.normal e at h
    conv_lhs => rw [h]
    abel
  have hside : q.2 ≤ 0 := M.second_triangle_side e x hx
  have hmap : M.affine.map x = M.affine.map s +
      q.1 • M.edgeXi1 e + q.2 • M.edgeXi2Second e := by
    rw [M.affine.affine_on_cell j x hx, M.affine.affine_on_cell j s hs]
    have hlinear : M.affine.linearPart j x = M.affine.linearPart j s +
        q.1 • M.affine.linearPart j (M.tangent e) +
        q.2 • M.affine.linearPart j (M.normal e) := by
      have := congrArg (M.affine.linearPart j) hcoord
      simp only [map_sub, map_add, map_smul] at this
      calc
        M.affine.linearPart j x =
            (M.affine.linearPart j x - M.affine.linearPart j s) +
              M.affine.linearPart j s := by abel
        _ = M.affine.linearPart j s +
              q.1 • M.affine.linearPart j (M.tangent e) +
              q.2 • M.affine.linearPart j (M.normal e) := by rw [this]; abel
    rw [hlinear, ← M.tangent_derivative_agree e]
    simp [MeshEdgeGeometry.edgeXi1, MeshEdgeGeometry.edgeXi2Second]
    abel
  rw [hmap]
  change M.affine.map s + q.1 • M.edgeXi1 e + q.2 • M.edgeXi2Second e =
    M.affine.map s + edgeCone (M.edgeXi1 e) (M.edgeXi2First e)
      (M.edgeXi2Second e) q
  rw [edgeCone, brokenLine_of_nonpos _ _ hside]
  abel

end BenBelgacemBennequin
