import BenBelgacemBennequin.MeshVertexConeAnalytic
import BenBelgacemBennequin.MeshJacobian
import BenBelgacemBennequin.VertexStar

/-! Constructing a vertex star from the actual incident cells and edges of a
finite mesh. Geometric fan conditions are recorded separately; agreement,
rank and joint injectivity follow from the affine mesh map. -/
namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace

/-- Exactly the triangle labels containing a chosen vertex. -/
abbrev MeshEdgeGeometry.IncidentTriangle
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) : Type _ :=
  {i : ι // v ∈ M.incidence.cells i}

/-- Exactly the mesh edge labels having the chosen vertex as an endpoint. -/
abbrev MeshEdgeGeometry.IncidentEdge
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) : Type _ :=
  {e : ε // v = (M.endpoints e).1 ∨ v = (M.endpoints e).2}

noncomputable instance meshIncidentTriangleFintype
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) : Fintype (M.IncidentTriangle v) :=
  Fintype.ofFinite _

noncomputable instance meshIncidentEdgeFintype
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) : Fintype (M.IncidentEdge v) :=
  Fintype.ofFinite _

/-- The tangent points outward from the chosen vertex. -/
noncomputable def MeshEdgeGeometry.vertexEdgeTangent
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (e : M.IncidentEdge v) : E2 :=
  by
    classical
    exact if v = (M.endpoints e.1).1 then M.tangent e.1 else -M.tangent e.1

theorem MeshEdgeGeometry.vertexEdgeTangent_unit
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (e : M.IncidentEdge v) :
    ‖M.vertexEdgeTangent v e‖ = 1 := by
  classical
  unfold vertexEdgeTangent
  split_ifs <;> simp [M.tangent_unit e.1]

theorem MeshEdgeGeometry.vertexEdgeTangent_normal_orthogonal
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (e : M.IncidentEdge v) :
    ⟪M.vertexEdgeTangent v e, M.normal e.1⟫ = 0 := by
  classical
  unfold vertexEdgeTangent
  split_ifs <;> simp [M.tangent_normal_orthogonal e.1]

/-- The triangle on the positive-normal side of an incident edge. -/
def MeshEdgeGeometry.vertexEdgePlus
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (e : M.IncidentEdge v) :
    M.IncidentTriangle v := by
  refine ⟨(M.incident e.1).1, ?_⟩
  rcases e.2 with h | h
  · simpa [h] using (M.endpoints_in_first e.1).1
  · simpa [h] using (M.endpoints_in_first e.1).2

/-- The triangle on the negative-normal side of an incident edge. -/
def MeshEdgeGeometry.vertexEdgeMinus
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (e : M.IncidentEdge v) :
    M.IncidentTriangle v := by
  refine ⟨(M.incident e.1).2, ?_⟩
  rcases e.2 with h | h
  · simpa [h] using (M.endpoints_in_second e.1).1
  · simpa [h] using (M.endpoints_in_second e.1).2

/-- The remaining purely geometric facts about a conforming fan at a mesh
vertex. The cells and edges themselves are fixed by `MeshEdgeGeometry`;
agreement, rank and injectivity of their affine maps are proved separately. -/
structure MeshVertexFanGeometry
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) where
  cone_closed : ∀ j : M.IncidentTriangle v,
    IsClosed (M.vertexTriangleCone v j.1 j.2)
  cone_cover : ∀ x : E2, ∃ j : M.IncidentTriangle v,
    x ∈ M.vertexTriangleCone v j.1 j.2
  distinct_directions : ∀ e e' : M.IncidentEdge v, e ≠ e' →
    M.vertexEdgeTangent v e ≠ M.vertexEdgeTangent v e'
  boundary_rays : ∀ j : M.IncidentTriangle v, ∀ x,
    x ∈ frontier (M.vertexTriangleCone v j.1 j.2) → x ≠ 0 →
    ∃ e : M.IncidentEdge v,
      0 < ⟪x, M.vertexEdgeTangent v e⟫ ∧ ⟪x, M.normal e.1⟫ = 0
  side_slope : ℝ
  side_slope_pos : 0 < side_slope
  plus_sector : ∀ e : M.IncidentEdge v, ∀ x,
    0 < ⟪x, M.vertexEdgeTangent v e⟫ →
    0 ≤ ⟪x, M.normal e.1⟫ →
    ⟪x, M.normal e.1⟫ ≤ side_slope * ⟪x, M.vertexEdgeTangent v e⟫ →
    x ∈ M.vertexTriangleCone v (M.vertexEdgePlus v e).1 (M.vertexEdgePlus v e).2
  minus_sector : ∀ e : M.IncidentEdge v, ∀ x,
    0 < ⟪x, M.vertexEdgeTangent v e⟫ →
    ⟪x, M.normal e.1⟫ ≤ 0 →
    -(side_slope * ⟪x, M.vertexEdgeTangent v e⟫) ≤ ⟪x, M.normal e.1⟫ →
    x ∈ M.vertexTriangleCone v (M.vertexEdgeMinus v e).1 (M.vertexEdgeMinus v e).2

/-- Construct `VertexStar` from the actual incident triangle cones and
incident edge labels of the affine mesh. Only geometric fan conditions and
local injectivity at the vertex are supplied; the analytic fields follow
from the mesh map. -/
noncomputable def MeshEdgeGeometry.vertexStar
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ)
    (G : MeshVertexFanGeometry M v) {R : ℝ} (hR : 0 < R)
    (hinj : InjOn M.affine.map (ball (M.incidence.position v) R)) :
    VertexStar (M.IncidentTriangle v) (M.IncidentEdge v) where
  cone := fun j => M.vertexTriangleCone v j.1 j.2
  L := fun j => M.affine.linearPart j.1
  cone_closed := G.cone_closed
  cone_smul := fun j x hx a ha =>
    M.smul_mem_vertexTriangleCone v j.1 j.2 hx ha.le
  cover := G.cone_cover
  agree := fun i j x hi hj =>
    M.vertex_linearPart_agree v i.1 j.1 i.2 j.2 hi hj
  rank := fun j => jacobian2Linear_pos_of_injective
    (M.affine.linearPart_injective j.1)
  inj := fun i j x y hi hj hxy =>
    M.vertex_linearParts_jointly_injective v hR hinj
      i.1 j.1 i.2 j.2 hi hj hxy
  t := M.vertexEdgeTangent v
  n := fun e => M.normal e.1
  t_unit := M.vertexEdgeTangent_unit v
  n_unit := fun e => M.normal_unit e.1
  tn_orth := M.vertexEdgeTangent_normal_orthogonal v
  distinct_dirs := G.distinct_directions
  edge_rays := G.boundary_rays
  plus := M.vertexEdgePlus v
  minus := M.vertexEdgeMinus v
  side_slope := G.side_slope
  side_slope_pos := G.side_slope_pos
  plus_side := G.plus_sector
  minus_side := G.minus_sector

/-- Local injectivity on any open neighborhood of the chosen vertex supplies
the ball required by `vertexStar`. -/
theorem MeshEdgeGeometry.exists_vertexStar_of_local_injective
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ)
    (G : MeshVertexFanGeometry M v)
    {U : Set E2} (hU : IsOpen U)
    (hv : M.incidence.position v ∈ U)
    (hinj : InjOn M.affine.map U) :
    ∃ W : VertexStar (M.IncidentTriangle v) (M.IncidentEdge v),
      W.cone = (fun j => M.vertexTriangleCone v j.1 j.2) ∧
      W.L = (fun j => M.affine.linearPart j.1) := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU _ hv
  refine ⟨M.vertexStar v G hR (hinj.mono hball), rfl, rfl⟩

end BenBelgacemBennequin
