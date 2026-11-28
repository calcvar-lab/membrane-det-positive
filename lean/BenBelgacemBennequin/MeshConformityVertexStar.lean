import BenBelgacemBennequin.MeshVertexFan
import BenBelgacemBennequin.MeshGlobalWidth

/-! A conforming mesh supplies the vertex-star input at every interior
vertex, and the existing local-injectivity bridge then produces `VertexStar`.
-/
namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace

/-- A labeled mesh vertex surrounded by the union of the mesh triangles. -/
def MeshEdgeGeometry.InteriorVertex
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) :=
  {v : κ // ∃ i, v ∈ M.incidence.cells i ∧
    M.incidence.position v ∈ interior (⋃ i, M.affine.mesh.triangles i)}

/-- Reorient each incident edge frame from the chosen vertex: at the second
endpoint both tangent and normal reverse, and the two sides exchange. -/
noncomputable def MeshEdgeGeometry.orientVertexStarAt
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ)
    (W : VertexStar (M.IncidentTriangle v) (M.IncidentEdge v)) :
    VertexStar (M.IncidentTriangle v) (M.IncidentEdge v) := by
  classical
  refine {
    cone := W.cone
    L := W.L
    cone_closed := W.cone_closed
    cone_smul := W.cone_smul
    cover := W.cover
    agree := W.agree
    rank := W.rank
    inj := W.inj
    t := W.t
    n := fun e => if v = (M.endpoints e.1).1 then W.n e else -W.n e
    t_unit := W.t_unit
    n_unit := ?_
    tn_orth := ?_
    distinct_dirs := W.distinct_dirs
    edge_rays := ?_
    plus := fun e => if v = (M.endpoints e.1).1 then W.plus e else W.minus e
    minus := fun e => if v = (M.endpoints e.1).1 then W.minus e else W.plus e
    side_slope := W.side_slope
    side_slope_pos := W.side_slope_pos
    plus_side := ?_
    minus_side := ?_ }
  · intro e
    by_cases h : v = (M.endpoints e.1).1 <;> simp [h, W.n_unit]
  · intro e
    by_cases h : v = (M.endpoints e.1).1 <;> simp [h, W.tn_orth]
  · intro i x hx hne
    obtain ⟨e, htx, hnx⟩ := W.edge_rays i x hx hne
    refine ⟨e, htx, ?_⟩
    by_cases h : v = (M.endpoints e.1).1 <;> simp [h, hnx]
  · intro e x htx hn0 hnτ
    by_cases h : v = (M.endpoints e.1).1
    · have hn0' : 0 ≤ ⟪x, W.n e⟫ := by simpa [h] using hn0
      have hnτ' : ⟪x, W.n e⟫ ≤ W.side_slope * ⟪x, W.t e⟫ := by
        simpa [h] using hnτ
      simpa [h] using W.plus_side e x htx hn0' hnτ'
    · have hsecond : v = (M.endpoints e.1).2 := e.2.resolve_left h
      have hn0'' : 0 ≤ -⟪x, W.n e⟫ := by simpa [h] using hn0
      have hn0' : ⟪x, W.n e⟫ ≤ 0 := by linarith
      have hnτ'' : -⟪x, W.n e⟫ ≤ W.side_slope * ⟪x, W.t e⟫ := by
        simpa [h] using hnτ
      have hnτ' : -(W.side_slope * ⟪x, W.t e⟫) ≤ ⟪x, W.n e⟫ := by
        linarith
      simpa [h] using W.minus_side e x htx hn0' hnτ'
  · intro e x htx hn0 hnτ
    by_cases h : v = (M.endpoints e.1).1
    · have hn0' : ⟪x, W.n e⟫ ≤ 0 := by simpa [h] using hn0
      have hnτ' : -(W.side_slope * ⟪x, W.t e⟫) ≤ ⟪x, W.n e⟫ := by
        simpa [h] using hnτ
      simpa [h] using W.minus_side e x htx hn0' hnτ'
    · have hn0' : -⟪x, W.n e⟫ ≤ 0 := by simpa [h] using hn0
      have hpos : 0 ≤ ⟪x, W.n e⟫ := by linarith
      have hnτ' : -(W.side_slope * ⟪x, W.t e⟫) ≤ -⟪x, W.n e⟫ := by
        simpa [h] using hnτ
      have hupper : ⟪x, W.n e⟫ ≤ W.side_slope * ⟪x, W.t e⟫ := by
        linarith
      simpa [h] using W.plus_side e x htx hpos hupper

theorem MeshEdgeGeometry.exists_vertexStar_of_interior_conforming
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (v : κ)
    {i₀ : ι} (hv₀ : v ∈ M.incidence.cells i₀)
    (hinterior : M.incidence.position v ∈
      interior (⋃ i, M.affine.mesh.triangles i))
    {U : Set E2} (hU : IsOpen U)
    (hvU : M.incidence.position v ∈ U) (hinj : InjOn M.affine.map U) :
    ∃ W : VertexStar (M.IncidentTriangle v) (M.IncidentEdge v),
      W.cone = (fun j => M.vertexTriangleCone v j.1 j.2) ∧
      W.L = (fun j => M.affine.linearPart j.1) := by
  obtain ⟨r, hr, hballInterior⟩ := Metric.isOpen_iff.mp isOpen_interior _ hinterior
  have hball : ball (M.incidence.position v) r ⊆
      ⋃ i, M.affine.mesh.triangles i := fun x hx => interior_subset (hballInterior hx)
  obtain ⟨W, hcone, hL⟩ := M.exists_vertexStar_of_local_injective v
    (C.fanGeometry hv₀ hr hball) hU hvU hinj
  refine ⟨M.orientVertexStarAt v W, ?_, ?_⟩
  · exact hcone
  · exact hL

/-- The conformity fan and a uniform local-injectivity radius give a
`VertexStar` at every interior labeled vertex. -/
noncomputable def MeshEdgeGeometry.interiorVertexStars
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r)) :
    ∀ v : M.InteriorVertex,
      VertexStar (M.IncidentTriangle v.1) (M.IncidentEdge v.1) := by
  classical
  intro v
  let i₀ : ι := Classical.choose v.2
  have hv₀ : v.1 ∈ M.incidence.cells i₀ := (Classical.choose_spec v.2).1
  have hinterior : M.incidence.position v.1 ∈
      interior (⋃ i, M.affine.mesh.triangles i) := (Classical.choose_spec v.2).2
  let hopen := Metric.isOpen_iff.mp isOpen_interior (M.incidence.position v.1) hinterior
  let ρ : ℝ := Classical.choose hopen
  have hρ : 0 < ρ := (Classical.choose_spec hopen).1
  have hballInterior : ball (M.incidence.position v.1) ρ ⊆
      interior (⋃ i, M.affine.mesh.triangles i) := (Classical.choose_spec hopen).2
  have hball : ball (M.incidence.position v.1) ρ ⊆
      ⋃ i, M.affine.mesh.triangles i := fun x hx => interior_subset (hballInterior hx)
  let G := C.fanGeometry hv₀ hρ hball
  exact M.orientVertexStarAt v.1 (M.vertexStar v.1 G hr (hinj v.1))

/-- The same finite family gives the `VertexConeData` required by
`SmoothingLayout`, after choosing each star's admissible sector slope. -/
noncomputable def MeshEdgeGeometry.interiorVertexConeData
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r)) :
    ∀ v : M.InteriorVertex, VertexConeData (M.IncidentEdge v.1) := by
  intro v
  let W := M.interiorVertexStars C hr hinj v
  let τ := Classical.choose W.exists_slope
  have hslope := Classical.choose_spec W.exists_slope
  have hτ : 0 < τ := hslope.1
  have hτs : τ ≤ W.side_slope := hslope.2.1
  have hτd : ∀ e e', e ≠ e' → 4 * τ ≤ ‖W.t e - W.t e'‖ := hslope.2.2
  exact W.toVertexConeData τ hτ hτs hτd

/-- Combining the conformity-built vertex cones with edge-side coverage
chooses one smoothing width for every edge and every interior vertex. -/
theorem MeshEdgeGeometry.exists_global_smoothing_parameters_of_conformity
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (hcover : ∀ e : ε, ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ < M.edgeLength e ∧
      ∃ ρ > 0, ∀ y ∈ Metric.ball (x₁, 0) ρ,
        M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
          M.affine.mesh.triangles (M.incident e).2)
    {αmin : ℝ} (hα : 0 < αmin) :
    ∃ μ c : ℝ, 0 < μ ∧ 0 < c ∧ Real.arctan c < αmin / 3 ∧
      (∀ e : ε,
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
        c * M.edgeBandK e ≤ μ / 2) ∧
      ∀ v : M.InteriorVertex, c < (M.interiorVertexConeData C hr hinj v).τ ∧
        ∃ δ C₀ : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ ∀ R : ℝ, 0 < R →
          ∃ F : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
            (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
            (∀ x, R ≤ ‖x‖ → F x =
              (M.interiorVertexConeData C hr hinj v).smoothed c x) ∧
            (∀ x, δ ≤ jacobian2 F x) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C₀) := by
  letI : Fintype M.InteriorVertex :=
    Fintype.ofInjective (fun v : M.InteriorVertex => v.1) Subtype.val_injective
  obtain ⟨μ, cE, hμ, hcE, hE⟩ := M.exists_uniform_edge_band_parameters hcover
  let V := M.interiorVertexConeData C hr hinj
  obtain ⟨cV, hcV, hV⟩ := exists_uniform_vertex_smoothing_width V
  obtain ⟨cA, hcA, hA⟩ := exists_edge_width_coefficient hα
  let c := min (min cV cE) cA
  have hc : 0 < c := lt_min (lt_min hcV hcE) hcA
  refine ⟨μ, c, hμ, hc, ?_, ?_, ?_⟩
  · exact (Real.arctan_mono (min_le_right _ _)).trans_lt hA
  · intro e
    obtain ⟨h₁, h₂, h₃⟩ := hE e
    exact ⟨h₁, h₂, h₃ c hc ((min_le_left _ _).trans (min_le_right _ _))⟩
  · intro v
    exact hV v c hc ((min_le_left _ _).trans (min_le_left _ _))

end BenBelgacemBennequin
