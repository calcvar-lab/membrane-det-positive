import BenBelgacemBennequin.MeshConformingParameters
import BenBelgacemBennequin.MeshEdgeRhombusCoverage
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Geometric pre-layout data extracted from a finite conforming mesh.

This module makes the finite-choice steps explicit: one radius separates all
interior vertex disks and stays short compared with every labeled edge, while
conformity supplies the edge no-fold side conditions and the common vertex
cones. -/
namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace ENNReal

noncomputable section

/-- Disjoint compact and closed subsets of the parameter plane have a
uniform positive separation. -/
theorem exists_uniform_separation_of_compact_closed_disjoint
    {A B : Set E2} (hA : IsCompact A) (hB : IsClosed B)
    (hdisj : Disjoint A B) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y := by
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist hA hB hdisj
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  have h := hdist x hx y hy
  have h' : (r : ℝ≥0∞) < ENNReal.ofReal (dist x y) := by
    simpa [edist_dist] using h
  rw [ENNReal.coe_lt_ofReal] at h'
  exact h'.le

/-- Two disjoint closed segments in the Euclidean parameter plane admit a
uniform positive pointwise distance bound. -/
theorem exists_uniform_segment_separation {u v w z : E2}
    (hdisj : Disjoint (segment ℝ u v) (segment ℝ w z)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ segment ℝ u v, ∀ y ∈ segment ℝ w z,
      d ≤ dist x y := by
  have hfin : ({w, z} : Set E2).Finite := by simp
  have hcompact : IsCompact (segment ℝ u v) := by
    have hfin' : ({u, v} : Set E2).Finite := by simp
    rw [← convexHull_pair]
    exact hfin'.isCompact_convexHull ℝ
  have hclosed : IsClosed (segment ℝ w z) := by
    rw [← convexHull_pair]
    exact hfin.isCompact_convexHull ℝ |>.isClosed
  exact exists_uniform_separation_of_compact_closed_disjoint hcompact hclosed hdisj

/-- A single positive radius gives disjoint doubled disks at distinct interior
vertices and is small compared with every labeled interior edge. -/
theorem MeshEdgeGeometry.exists_mesh_vertex_separation_scale
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      (∀ v v' : M.InteriorVertex, v ≠ v' →
        Disjoint (ball (M.incidence.position v.1) (2 * ρ₀))
          (ball (M.incidence.position v'.1) (2 * ρ₀))) ∧
      ∀ e : ε, 4 * ρ₀ < M.edgeLength e := by
  classical
  letI : Fintype M.InteriorVertex :=
    Fintype.ofInjective (fun v : M.InteriorVertex => v.1) Subtype.val_injective
  let q : (M.InteriorVertex × M.InteriorVertex) ⊕ ε → ℝ := fun z =>
    match z with
    | Sum.inl (v, v') => if v = v' then 1 else
        dist (M.incidence.position v.1) (M.incidence.position v'.1)
    | Sum.inr e => M.edgeLength e
  have hq : ∀ z, 0 < q z := by
    intro z
    cases z with
    | inl vv =>
      rcases vv with ⟨v, v'⟩
      dsimp [q]
      split_ifs with h
      · norm_num
      · apply dist_pos.mpr
        intro heq
        apply h
        apply Subtype.ext
        exact C.position_injective heq
    | inr e => exact M.edgeLength_pos e
  obtain ⟨d, hd, hdle⟩ := exists_pos_le_all q hq
  refine ⟨d / 8, by positivity, ?_, ?_⟩
  · intro v v' hvv'
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hdist₁ : dist (M.incidence.position v.1) x < 2 * (d / 8) := by
      simpa [Metric.mem_ball, dist_comm] using hx
    have hdist₂ : dist x (M.incidence.position v'.1) < 2 * (d / 8) :=
      Metric.mem_ball.mp hx'
    have htriangle := dist_triangle (M.incidence.position v.1) x
      (M.incidence.position v'.1)
    have hlower : d ≤ dist (M.incidence.position v.1)
        (M.incidence.position v'.1) := by
      have h := hdle (Sum.inl (v, v'))
      simpa [q, hvv'] using h
    linarith
  · intro e
    have h := hdle (Sum.inr e)
    dsimp [q] at h
    linarith

/-- The two incident affine branches satisfy all side nondegeneracy and
no-fold conditions used by the edge smoothing estimates. -/
theorem MeshEdgeGeometry.edge_side_hypotheses_of_conformity
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) :
    (∀ e, cross (M.edgeXi1 e) (M.edgeXi2First e) ≠ 0) ∧
    (∀ e, cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠ 0) ∧
    (∀ e (κ' : ℝ), 0 < κ' →
      cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠
        -(κ' • cross (M.edgeXi1 e) (M.edgeXi2First e))) := by
  refine ⟨fun e => (M.edge_cross_ne_zero e).1,
    fun e => (M.edge_cross_ne_zero e).2, ?_⟩
  intro e κ' hκ' heq
  obtain ⟨r, hr, hν⟩ := M.exists_edge_fold_normal_pos_of_local_cover e
    (by linarith [M.edgeLength_pos e])
    (by linarith [M.edgeLength_pos e])
    (M.exists_local_two_triangle_edge_cover C e)
  dsimp at hν
  obtain ⟨hνne, hpos₁, hpos₂⟩ := hν
  have heq' := congrArg (fun z : E3 => ⟪z, M.edgeCommonNormal e⟫) heq
  have hcontra :
      ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ =
        -κ' * ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ := by
    simpa [MeshEdgeGeometry.edgeCommonNormal, inner_smul_left, inner_neg_left] using heq'
  have hposleft : 0 < ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e),
      M.edgeCommonNormal e⟫ := by
    simpa [MeshEdgeGeometry.edgeCommonNormal] using hpos₂
  have hposright : 0 < ⟪cross (M.edgeXi1 e) (M.edgeXi2First e),
      M.edgeCommonNormal e⟫ := by
    simpa [MeshEdgeGeometry.edgeCommonNormal] using hpos₁
  have hprod := mul_pos hκ' hposright
  nlinarith

/-- The choices already determined by conformity: separated vertex disks,
the vertex cones, a common band coefficient, and the side hypotheses. -/
theorem MeshEdgeGeometry.exists_conforming_smoothing_predata
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    {αmin : ℝ} (hα : 0 < αmin) :
    ∃ ρ₀ μ c : ℝ, 0 < ρ₀ ∧ 0 < μ ∧ 0 < c ∧
      (∀ v v' : M.InteriorVertex, v ≠ v' →
        Disjoint (ball (M.incidence.position v.1) (2 * ρ₀))
          (ball (M.incidence.position v'.1) (2 * ρ₀))) ∧
      (∀ e, 4 * ρ₀ < M.edgeLength e) ∧
      Real.arctan c < αmin / 3 ∧
      (∀ e : ε,
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
        c * M.edgeBandK e ≤ μ / 2) ∧
      (∀ v : M.InteriorVertex,
        c < (M.interiorVertexConeData C hr hinj v).τ) ∧
      (∀ e, cross (M.edgeXi1 e) (M.edgeXi2First e) ≠ 0) ∧
      (∀ e, cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠ 0) ∧
      (∀ e (κ' : ℝ), 0 < κ' →
        cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠
          -(κ' • cross (M.edgeXi1 e) (M.edgeXi2First e))) := by
  obtain ⟨ρ₀, hρ₀, hballs, hρℓ⟩ := M.exists_mesh_vertex_separation_scale C
  obtain ⟨μ, c, hμ, hc, hangle, hedge, hvertex⟩ :=
    M.exists_conforming_mesh_smoothing_parameters C hr hinj hα
  obtain ⟨hnp, hnm, hnf⟩ := M.edge_side_hypotheses_of_conformity C
  exact ⟨ρ₀, μ, c, hρ₀, hμ, hc, hballs, hρℓ, hangle,
    hedge, fun v => (hvertex v).1, hnp, hnm, hnf⟩

/-- One common slope can simultaneously satisfy the vertex-cone constraints,
the edge Jacobian estimates, and the exact affine formula on every rhombus. -/
theorem MeshEdgeGeometry.exists_conforming_smoothing_predata_with_edge_form
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    {αmin : ℝ} (hα : 0 < αmin) :
    ∃ ρ₀ μ c : ℝ, 0 < ρ₀ ∧ 0 < μ ∧ 0 < c ∧
      (∀ v v' : M.InteriorVertex, v ≠ v' →
        Disjoint (ball (M.incidence.position v.1) (2 * ρ₀))
          (ball (M.incidence.position v'.1) (2 * ρ₀))) ∧
      (∀ e, 4 * ρ₀ < M.edgeLength e) ∧
      Real.arctan c < αmin / 3 ∧
      (∀ e : ε,
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
        c * M.edgeBandK e ≤ μ / 2) ∧
      (∀ v : M.InteriorVertex,
        c < (M.interiorVertexConeData C hr hinj v).τ ∧
        ∃ δ C₀ : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ ∀ R : ℝ, 0 < R →
          ∃ F : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
            (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
            (∀ x, R ≤ ‖x‖ → F x =
              (M.interiorVertexConeData C hr hinj v).smoothed c x) ∧
            (∀ x, δ ≤ jacobian2 F x) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C₀)) ∧
      (∀ e x,
        0 < (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 →
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
        |(edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).2| <
          c * min (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1
            (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1) →
        M.affine.map x = M.affine.map (M.incidence.position (M.endpoints e).1) +
          edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x)) ∧
      (∀ e, cross (M.edgeXi1 e) (M.edgeXi2First e) ≠ 0) ∧
      (∀ e, cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠ 0) ∧
      (∀ e (κ' : ℝ), 0 < κ' →
        cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠
          -(κ' • cross (M.edgeXi1 e) (M.edgeXi2First e))) := by
  obtain ⟨ρ₀, hρ₀, hballs, hρℓ⟩ := M.exists_mesh_vertex_separation_scale C
  have hcover : ∀ e : ε, ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ < M.edgeLength e ∧
      ∃ ρ > 0, ∀ y ∈ Metric.ball (x₁, 0) ρ,
        M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
          M.affine.mesh.triangles (M.incident e).2 := by
    intro e
    obtain ⟨ρ, hρ, hlocal⟩ := M.exists_local_two_triangle_edge_cover C e
    refine ⟨M.edgeLength e / 2, by have := M.edgeLength_pos e; linarith,
      by have := M.edgeLength_pos e; linarith, ρ, hρ, ?_⟩
    intro y hy
    exact hlocal y (by
      have h := Metric.mem_ball.mp hy
      simpa [Prod.dist_eq, Real.dist_eq] using h)
  obtain ⟨μ, cE, hμ, hcE, hedgeE⟩ := M.exists_uniform_edge_band_parameters hcover
  letI : Fintype M.InteriorVertex :=
    Fintype.ofInjective (fun v : M.InteriorVertex => v.1) Subtype.val_injective
  let V := M.interiorVertexConeData C hr hinj
  obtain ⟨cV, hcV, hvertexV⟩ := exists_uniform_vertex_smoothing_width V
  obtain ⟨cA, hcA, hangleA⟩ := exists_edge_width_coefficient hα
  obtain ⟨c₁, hc₁, hform₁⟩ := M.exists_uniform_edge_form C
  let c := min (min (min cV cE) cA) c₁
  have hc : 0 < c := lt_min (lt_min (lt_min hcV hcE) hcA) hc₁
  have hcleV : c ≤ cV := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcleE : c ≤ cE := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcleA : c ≤ cA := (min_le_left _ _).trans (min_le_right _ _)
  have hcle₁ : c ≤ c₁ := min_le_right _ _
  have hangle' : Real.arctan c < αmin / 3 := by
    exact (Real.arctan_mono hcleA).trans_lt hangleA
  have hedge' : ∀ e : ε,
      μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
      μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
      c * M.edgeBandK e ≤ μ / 2 := by
    intro e
    obtain ⟨hμa, hμb, hK⟩ := hedgeE e
    refine ⟨hμa, hμb, ?_⟩
    exact hK c hc hcleE
  have hvertex' : ∀ v : M.InteriorVertex,
      c < (M.interiorVertexConeData C hr hinj v).τ ∧
        ∃ δ C₀ : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ ∀ R : ℝ, 0 < R →
          ∃ F : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
            (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
            (∀ x, R ≤ ‖x‖ → F x =
              (M.interiorVertexConeData C hr hinj v).smoothed c x) ∧
            (∀ x, δ ≤ jacobian2 F x) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C₀) := by
    intro v
    obtain ⟨hτ, hrest⟩ := hvertexV v c hc hcleV
    obtain ⟨δ, C₀, hδ, hC₀, hRsm⟩ := hrest
    refine ⟨hτ, δ, C₀, hδ, hC₀, ?_⟩
    intro R hRpos
    obtain ⟨F, r₀, hr₀, hr₀R, hF, hnear, hfar, hJ, hD⟩ := hRsm R hRpos
    refine ⟨F, r₀, hr₀, hr₀R, hF, hnear, ?_, hJ, hD⟩
    intro x hx
    exact hfar x hx
  have hform : ∀ e x,
      0 < (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 →
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
      |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| <
        c * min (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
          (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1) →
      M.affine.map x = M.affine.map (M.incidence.position (M.endpoints e).1) +
        edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x) := by
    intro e x hx₁ hxℓ hx₂
    apply hform₁ e x hx₁ hxℓ
    · have hmin : 0 < min (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
          (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1) := lt_min hx₁ (by linarith)
      exact hx₂.trans_le (mul_le_mul_of_nonneg_right hcle₁ hmin.le)
  exact ⟨ρ₀, μ, c, hρ₀, hμ, hc, hballs, hρℓ, hangle', hedge',
    hvertex', hform, (M.edge_side_hypotheses_of_conformity C).1,
      (M.edge_side_hypotheses_of_conformity C).2.1,
      (M.edge_side_hypotheses_of_conformity C).2.2⟩

/-- The vertex cone data built from a conforming star uses the global edge
frame at the first endpoint and the reversed frame, with exchanged sides, at
the second endpoint. These are precisely the two `SmoothingLayout` matching
laws `corr_first` and `corr_second`. -/
theorem MeshEdgeGeometry.interior_vertex_edge_correspondence
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (v : M.InteriorVertex) (j : M.IncidentEdge v.1) :
    (v.1 = (M.endpoints j.1).1 →
      (M.interiorVertexConeData C hr hinj v).t j = M.tangent j.1 ∧
      (M.interiorVertexConeData C hr hinj v).n j = M.normal j.1 ∧
      (M.interiorVertexConeData C hr hinj v).ξ j = M.edgeXi1 j.1 ∧
      (M.interiorVertexConeData C hr hinj v).a j = M.edgeXi2First j.1 ∧
      (M.interiorVertexConeData C hr hinj v).b j = M.edgeXi2Second j.1) ∧
    (v.1 = (M.endpoints j.1).2 →
      (M.interiorVertexConeData C hr hinj v).t j = -M.tangent j.1 ∧
      (M.interiorVertexConeData C hr hinj v).n j = -M.normal j.1 ∧
      (M.interiorVertexConeData C hr hinj v).ξ j = -M.edgeXi1 j.1 ∧
      (M.interiorVertexConeData C hr hinj v).a j = -M.edgeXi2Second j.1 ∧
      (M.interiorVertexConeData C hr hinj v).b j = -M.edgeXi2First j.1) := by
  classical
  letI : Fintype M.InteriorVertex :=
    Fintype.ofInjective (fun w : M.InteriorVertex => w.1) Subtype.val_injective
  constructor
  · intro hfirst
    simp [MeshEdgeGeometry.interiorVertexConeData,
      MeshEdgeGeometry.interiorVertexStars, MeshEdgeGeometry.orientVertexStarAt,
      MeshEdgeGeometry.vertexStar, VertexStar.toVertexConeData,
      MeshEdgeGeometry.vertexEdgeTangent, MeshEdgeGeometry.vertexEdgePlus,
      MeshEdgeGeometry.vertexEdgeMinus, M.endpoints_distinct, hfirst, MeshEdgeGeometry.edgeXi1,
      MeshEdgeGeometry.edgeXi2First, MeshEdgeGeometry.edgeXi2Second]
  · intro hsecond
    have hneq : (M.endpoints j.1).2 ≠ (M.endpoints j.1).1 :=
      (M.endpoints_distinct j.1).symm
    have hnot : v.1 ≠ (M.endpoints j.1).1 := by
      intro h
      have hne := M.endpoints_distinct j.1
      exact hne (h.symm.trans hsecond)
    simp [MeshEdgeGeometry.interiorVertexConeData,
      MeshEdgeGeometry.interiorVertexStars, MeshEdgeGeometry.orientVertexStarAt,
      MeshEdgeGeometry.vertexStar, VertexStar.toVertexConeData,
      MeshEdgeGeometry.vertexEdgeTangent, MeshEdgeGeometry.vertexEdgePlus,
      MeshEdgeGeometry.vertexEdgeMinus, M.endpoints_distinct, hneq, hnot, hsecond,
      MeshEdgeGeometry.edgeXi1,
      MeshEdgeGeometry.edgeXi2First, MeshEdgeGeometry.edgeXi2Second]
    exact (M.tangent_derivative_agree j.1).symm

/-- The linear branch selected by a vertex star agrees with the mesh map on
the corresponding triangle. -/
theorem MeshEdgeGeometry.vertexStar_F_eq_linearPart
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ)
    (W : VertexStar (M.IncidentTriangle v) (M.IncidentEdge v))
    (hcone : W.cone = fun j => M.vertexTriangleCone v j.1 j.2)
    (hlinear : W.L = fun j => M.affine.linearPart j.1)
    (i : ι) (hvi : v ∈ M.incidence.cells i) {y : E2}
    (htri : M.incidence.position v + y ∈ M.affine.mesh.triangles i) :
    W.F y = M.affine.linearPart i y := by
  have hycone : y ∈ M.vertexTriangleCone v i hvi :=
    by simpa using M.sub_mem_vertexTriangleCone v i hvi htri
  have hWcone : y ∈ W.cone ⟨i, hvi⟩ := by
    rw [hcone]
    exact hycone
  rw [W.F_eq hWcone, hlinear]

set_option maxHeartbeats 500000 in
/-- Near an interior mesh vertex, the affine mesh map is exactly the
homogeneous cone map defined by its `VertexStar`. The radius is chosen to
avoid all nonincident closed triangles. -/
theorem MeshEdgeGeometry.exists_local_interior_vertex_cone_formula
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (v : M.InteriorVertex) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : E2, ‖y‖ < ρ →
      M.affine.map (M.incidence.position v.1 + y) =
        M.affine.map (M.incidence.position v.1) +
          (M.interiorVertexConeData C hr hinj v).F y := by
  classical
  letI : Fintype M.InteriorVertex :=
    Fintype.ofInjective (fun w : M.InteriorVertex => w.1) Subtype.val_injective
  let bad : Set E2 := ⋃ i : ι, ⋃ (_ : v.1 ∉ M.incidence.cells i),
    M.affine.mesh.triangles i
  have hbad_closed : IsClosed bad := by
    dsimp [bad]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun _ => M.isClosed_triangle i
  have hvbad : M.incidence.position v.1 ∉ bad := by
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨hvi, htri⟩ := Set.mem_iUnion.mp hi
    obtain ⟨i₀, hv₀, -⟩ := v.2
    have hvcell := C.mem_cells_of_mem_triangle hv₀ htri
    exact hvi hvcell
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hbad_closed.isOpen_compl
    (M.incidence.position v.1) hvbad
  obtain ⟨i₀, hv₀, hinterior⟩ := v.2
  obtain ⟨ρI, hρI, hballI⟩ := Metric.isOpen_iff.mp isOpen_interior
    (M.incidence.position v.1) hinterior
  let ρ' := min ρ ρI
  let W := M.interiorVertexStars C hr hinj v
  let V := M.interiorVertexConeData C hr hinj v
  have hVF : V.F = W.F := by
    rfl
  refine ⟨ρ', lt_min hρ hρI, ?_⟩
  intro y hy
  let z := M.incidence.position v.1 + y
  have hzball' : z ∈ ball (M.incidence.position v.1) ρ' := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [z] using hy
  have hzball : z ∈ ball (M.incidence.position v.1) ρ :=
    ball_subset_ball (min_le_left _ _) hzball'
  have hzballI : z ∈ ball (M.incidence.position v.1) ρI :=
    ball_subset_ball (min_le_right _ _) hzball'
  have hzunion : z ∈ ⋃ i : ι, M.affine.mesh.triangles i :=
    interior_subset (hballI hzballI)
  obtain ⟨i, htri⟩ := Set.mem_iUnion.mp hzunion
  have hvcell : v.1 ∈ M.incidence.cells i := by
    by_contra hnot
    have hbad : z ∈ bad := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hnot, htri⟩⟩
    exact (hball hzball) hbad
  let j : M.IncidentTriangle v.1 := ⟨i, hvcell⟩
  have hycone : y ∈ M.vertexTriangleCone v.1 i hvcell := by
    have hzsub : z - M.incidence.position v.1 = y := by simp [z]
    rw [← hzsub]
    exact M.sub_mem_vertexTriangleCone v.1 i hvcell htri
  have hcone : W.cone = fun j => M.vertexTriangleCone v.1 j.1 j.2 := by rfl
  have hlinear : W.L = fun j => M.affine.linearPart j.1 := by rfl
  have hF : W.F y = M.affine.linearPart i y := by
    exact M.vertexStar_F_eq_linearPart v.1 W hcone hlinear i hvcell htri
  have hmapz := M.affine.affine_on_cell i z htri
  have hmapv := M.affine.affine_on_cell i (M.incidence.position v.1) <| by
    rw [M.triangle_eq_hull i]
    exact subset_convexHull ℝ _ ⟨v.1, hvcell, rfl⟩
  change M.affine.map z = M.affine.map (M.incidence.position v.1) + V.F y
  rw [hmapz, hmapv]
  change (M.affine.linearPart i) z + M.affine.offset i =
    (M.affine.linearPart i) (M.incidence.position v.1) +
      M.affine.offset i + W.F y
  rw [show z = M.incidence.position v.1 + y by rfl, map_add, hF]
  abel

/-- Since the mesh has finitely many interior vertices, the local cone formula
holds on one common positive radius at every such vertex. -/
theorem MeshEdgeGeometry.exists_uniform_interior_vertex_cone_formula
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : M.InteriorVertex, ∀ y : E2, ‖y‖ < ρ →
      M.affine.map (M.incidence.position v.1 + y) =
        M.affine.map (M.incidence.position v.1) +
          (M.interiorVertexConeData C hr hinj v).F y := by
  classical
  letI : Fintype M.InteriorVertex :=
    Fintype.ofInjective (fun w : M.InteriorVertex => w.1) Subtype.val_injective
  let q : M.InteriorVertex → ℝ := fun v =>
    Classical.choose (M.exists_local_interior_vertex_cone_formula C hr hinj v)
  have hq : ∀ v, 0 < q v := by
    intro v
    exact (Classical.choose_spec
      (M.exists_local_interior_vertex_cone_formula C hr hinj v)).1
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_all q hq
  refine ⟨ρ, hρ, ?_⟩
  intro v y hy
  exact (Classical.choose_spec
    (M.exists_local_interior_vertex_cone_formula C hr hinj v)).2 y
      (lt_of_lt_of_le hy (hρle v))

/-- A point of a segment is collinear with its endpoints. -/
theorem det2_sub_sub_zero_of_mem_segment {x u w : E2}
    (hx : x ∈ segment ℝ u w) : det2 (u - x) (w - x) = 0 := by
  obtain ⟨a, b, ha, hb, hab, hx⟩ := mem_segment_iff_div.mp hx
  have hxu : u - x = (b / (a + b)) • (u - w) := by
    rw [← hx]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  have hxw : w - x = (a / (a + b)) • (w - u) := by
    rw [← hx]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  rw [hxu, hxw, det2_smul_left, det2_smul_right]
  have hcol : det2 (u - w) (w - u) = 0 := by
    rw [show w - u = -(u - w) by abel]
    simp [det2, sub_eq_add_neg]
    ring
  rw [hcol]
  ring

/-- In a nondegenerate triangle, its two sides from one vertex meet only at
that vertex. -/
theorem eq_of_mem_two_segments_of_det {a b c x : E2}
    (hdet : det2 (b - a) (c - a) ≠ 0)
    (hab : x ∈ segment ℝ a b) (hac : x ∈ segment ℝ a c) : x = a := by
  obtain ⟨α, β, hα, hβ, hαβ, hx₁⟩ := mem_segment_iff_div.mp hab
  obtain ⟨γ, δ, hγ, hδ, hγδ, hx₂⟩ := mem_segment_iff_div.mp hac
  have hrep₁ : x = (1 - β / (α + β)) • a + (β / (α + β)) • b := by
    rw [← hx₁]
    have hcoef : α / (α + β) = 1 - β / (α + β) := by
      field_simp
      ring
    rw [hcoef]
  have hrep₂ : x = (1 - δ / (γ + δ)) • a + (δ / (γ + δ)) • c := by
    rw [← hx₂]
    have hcoef : γ / (γ + δ) = 1 - δ / (γ + δ) := by
      field_simp
      ring
    rw [hcoef]
  have hβa : (β / (α + β)) • (b - a) = x - a := by
    rw [hrep₁]
    module
  have hδa : (δ / (γ + δ)) • (c - a) = x - a := by
    rw [hrep₂]
    module
  have hv : (β / (α + β)) • (b - a) = (δ / (γ + δ)) • (c - a) :=
    hβa.trans hδa.symm
  have heq := congrArg (det2 (b - a)) hv
  simp only [det2_smul_right, det2_self, mul_zero] at heq
  have hδ' : δ / (γ + δ) = 0 := (mul_eq_zero.mp heq.symm).resolve_right hdet
  have hδ0 : δ = 0 := (div_eq_zero_iff.mp hδ').resolve_right (ne_of_gt hγδ)
  have hγpos : 0 < γ := by simpa [hδ0] using hγδ
  rw [hrep₂, hδ0]
  simp [hγpos.ne']

/-- A nondegenerate labeled cell has a third vertex, and all its labels are
one of the chosen edge endpoints or that vertex. -/
theorem MeshEdgeGeometry.exists_third_vertex_of_cell
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (i : ι) (a b : κ)
    (ha : a ∈ M.incidence.cells i) (hb : b ∈ M.incidence.cells i)
    (hab : a ≠ b) :
    ∃ w, w ∈ M.incidence.cells i ∧ w ≠ a ∧ w ≠ b ∧
      ∀ x ∈ M.incidence.cells i, x = a ∨ x = b ∨ x = w := by
  have hcarda : ((M.incidence.cells i).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, M.incidence.cells_card]
  have hb' : b ∈ (M.incidence.cells i).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hcardb : (((M.incidence.cells i).erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', hcarda]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcardb
  have hw' : w ∈ ((M.incidence.cells i).erase a).erase b := by rw [hw]; simp
  have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw').2).1
  have hwb : w ≠ b := (Finset.mem_erase.mp hw').1
  refine ⟨w, ?_, hwa, hwb, ?_⟩
  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw').2).2
  · intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hx' : x ∈ ((M.incidence.cells i).erase a).erase b :=
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hw] at hx'
        exact Or.inr (Or.inr (Finset.mem_singleton.mp hx'))

/-- Conformity forces two mesh edges with no common endpoint to have
disjoint closed segments. -/
theorem MeshEdgeGeometry.disjoint_segments_of_no_common_endpoint
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (e e' : ε)
    (hne₁ : (M.endpoints e).1 ≠ (M.endpoints e').1)
    (hne₂ : (M.endpoints e).1 ≠ (M.endpoints e').2)
    (hne₃ : (M.endpoints e).2 ≠ (M.endpoints e').1)
    (hne₄ : (M.endpoints e).2 ≠ (M.endpoints e').2) :
    Disjoint (segment ℝ (M.incidence.position (M.endpoints e).1)
        (M.incidence.position (M.endpoints e).2))
      (segment ℝ (M.incidence.position (M.endpoints e').1)
        (M.incidence.position (M.endpoints e').2)) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hxi := hx
  rw [← M.shared_edge e] at hxi
  have hxj := hx'
  rw [← M.shared_edge e'] at hxj
  have hxi₁ : x ∈ M.affine.mesh.triangles (M.incident e).1 := hxi.1
  have hxj₁ : x ∈ M.affine.mesh.triangles (M.incident e').1 := hxj.1
  have ha : (M.endpoints e).1 ∈ M.incidence.cells (M.incident e).1 :=
    (M.endpoints_in_first e).1
  have hb : (M.endpoints e).2 ∈ M.incidence.cells (M.incident e).1 :=
    (M.endpoints_in_first e).2
  obtain ⟨w, hw, hwa, hwb, hcases⟩ :=
    M.exists_third_vertex_of_cell (M.incident e).1 _ _ ha hb (M.endpoints_distinct e)
  by_cases hij : (M.incident e).1 = (M.incident e').1
  · have hc : (M.endpoints e').1 ∈ M.incidence.cells (M.incident e).1 := by
      rw [hij]; exact (M.endpoints_in_first e').1
    have hd : (M.endpoints e').2 ∈ M.incidence.cells (M.incident e).1 := by
      rw [hij]; exact (M.endpoints_in_first e').2
    have hccases := hcases (M.endpoints e').1 hc
    have hdcases := hcases (M.endpoints e').2 hd
    rcases hccases with hca | hcb | hcw
    · exact hne₁ hca.symm
    · exact hne₃ hcb.symm
    · rcases hdcases with hda | hdb | hdw
      · exact hne₂ hda.symm
      · exact hne₄ hdb.symm
      · exact (M.endpoints_distinct e') (hcw.trans hdw.symm)
  · have hconf := C.conforming (M.incident e).1 (M.incident e').1 hij ⟨hxi₁, hxj₁⟩
    have hcommon_not_both : ¬ ((M.endpoints e).1 ∈ M.incidence.cells (M.incident e').1 ∧
        (M.endpoints e).2 ∈ M.incidence.cells (M.incident e').1) := by
      intro hab'
      have hc : (M.endpoints e').1 ∈ M.incidence.cells (M.incident e').1 :=
        (M.endpoints_in_first e').1
      have hd : (M.endpoints e').2 ∈ M.incidence.cells (M.incident e').1 :=
        (M.endpoints_in_first e').2
      obtain ⟨z, hz, hza, hzb, hzcases⟩ :=
        M.exists_third_vertex_of_cell (M.incident e').1 _ _ hc hd
          (M.endpoints_distinct e')
      have haz := hzcases (M.endpoints e).1 hab'.1
      have hbz := hzcases (M.endpoints e).2 hab'.2
      rcases haz with haz | haz | haz
      · exact hne₁ haz
      · exact hne₂ haz
      · rcases hbz with hbz | hbz | hbz
        · exact hne₃ hbz
        · exact hne₄ hbz
        · exact (M.endpoints_distinct e) (haz.trans hbz.symm)
    rcases not_and_or.mp hcommon_not_both with ha_missing | hb_missing
    · have hdet : det2 (M.incidence.position (M.endpoints e).1 -
          M.incidence.position (M.endpoints e).2)
          (M.incidence.position w - M.incidence.position (M.endpoints e).2) ≠ 0 :=
        C.nondegenerate (M.incident e).1 _ _ _ hb ha hw
          (M.endpoints_distinct e).symm hwb.symm hwa.symm
      have hsubset : M.incidence.position ''
          (↑(M.incidence.cells (M.incident e).1) ∩
            ↑(M.incidence.cells (M.incident e').1) : Set κ) ⊆
          {M.incidence.position (M.endpoints e).2, M.incidence.position w} := by
        rintro y ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
        rcases hcases z hz₁ with hz | hz | hz
        · exact False.elim (ha_missing (hz ▸ hz₂))
        · subst z; simp
        · subst z; simp
      have hseg := convexHull_mono hsubset hconf
      rw [convexHull_pair] at hseg
      have hxseg : x ∈ segment ℝ (M.incidence.position (M.endpoints e).2)
          (M.incidence.position w) := hseg
      have hxrev : x ∈ segment ℝ (M.incidence.position (M.endpoints e).2)
          (M.incidence.position (M.endpoints e).1) := by
        rw [segment_symm]
        exact hx
      have heq := eq_of_mem_two_segments_of_det hdet hxrev hxseg
      have hvertex : (M.endpoints e).2 ∈ M.incidence.cells (M.incident e').1 := by
        apply C.mem_cells_of_mem_triangle (M := M) hb
        rw [← heq]
        exact hxj₁
      have hmem' : M.incidence.position (M.endpoints e).2 ∈
          segment ℝ (M.incidence.position (M.endpoints e').1)
            (M.incidence.position (M.endpoints e').2) := by
        rw [← heq]
        exact hx'
      have htri : M.incidence.position (M.endpoints e).2 ∈
          M.affine.mesh.triangles (M.incident e').1 := by
        have h := hmem'
        rw [← M.shared_edge e'] at h
        exact h.1
      have hvcell := C.mem_cells_of_mem_triangle hb htri
      by_cases hvfirst : (M.endpoints e).2 = (M.endpoints e').1
      · exact hne₃ hvfirst
      · have hvsecond : (M.endpoints e).2 = (M.endpoints e').2 := by
          by_contra hnot
          have hdet' := C.nondegenerate (M.incident e').1 _ _ _ hvcell
            (M.endpoints_in_first e').1 (M.endpoints_in_first e').2
            hvfirst hnot (M.endpoints_distinct e')
          exact hdet' (det2_sub_sub_zero_of_mem_segment hmem')
        exact hne₄ hvsecond
    · have hdet : det2 (M.incidence.position (M.endpoints e).2 -
          M.incidence.position (M.endpoints e).1)
          (M.incidence.position w - M.incidence.position (M.endpoints e).1) ≠ 0 :=
        C.nondegenerate (M.incident e).1 _ _ _ ha hb hw
          (M.endpoints_distinct e) hwa.symm hwb.symm
      have hsubset : M.incidence.position ''
          (↑(M.incidence.cells (M.incident e).1) ∩
            ↑(M.incidence.cells (M.incident e').1) : Set κ) ⊆
          {M.incidence.position (M.endpoints e).1, M.incidence.position w} := by
        rintro y ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
        rcases hcases z hz₁ with hz | hz | hz
        · subst z; simp
        · exact False.elim (hb_missing (hz ▸ hz₂))
        · subst z; simp
      have hseg := convexHull_mono hsubset hconf
      rw [convexHull_pair] at hseg
      have heq := eq_of_mem_two_segments_of_det hdet hx hseg
      have hvertex : (M.endpoints e).1 ∈ M.incidence.cells (M.incident e').1 := by
        apply C.mem_cells_of_mem_triangle (M := M) ha
        rw [← heq]
        exact hxj₁
      have hmem' : M.incidence.position (M.endpoints e).1 ∈
          segment ℝ (M.incidence.position (M.endpoints e').1)
            (M.incidence.position (M.endpoints e').2) := by
        rw [← heq]
        exact hx'
      have htri : M.incidence.position (M.endpoints e).1 ∈
          M.affine.mesh.triangles (M.incident e').1 := by
        have h := hmem'
        rw [← M.shared_edge e'] at h
        exact h.1
      have hvcell := C.mem_cells_of_mem_triangle ha htri
      by_cases hvfirst : (M.endpoints e).1 = (M.endpoints e').1
      · exact hne₁ hvfirst
      · have hvsecond : (M.endpoints e).1 = (M.endpoints e').2 := by
          by_contra hnot
          have hdet' := C.nondegenerate (M.incident e').1 _ _ _ hvcell
            (M.endpoints_in_first e').1 (M.endpoints_in_first e').2
            hvfirst hnot (M.endpoints_distinct e')
          exact hdet' (det2_sub_sub_zero_of_mem_segment hmem')
        exact hne₂ hvsecond

/-- Since the edge set is finite, all pairs of edges without a common
endpoint have one common positive separation constant. -/
theorem MeshEdgeGeometry.exists_uniform_nonincident_edge_separation
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) :
    ∃ d : ℝ, 0 < d ∧ ∀ e e' : ε,
      (M.endpoints e).1 ≠ (M.endpoints e').1 →
      (M.endpoints e).1 ≠ (M.endpoints e').2 →
      (M.endpoints e).2 ≠ (M.endpoints e').1 →
      (M.endpoints e).2 ≠ (M.endpoints e').2 →
      ∀ x ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
          (M.incidence.position (M.endpoints e).2),
        ∀ y ∈ segment ℝ (M.incidence.position (M.endpoints e').1)
          (M.incidence.position (M.endpoints e').2), d ≤ dist x y := by
  classical
  let noCommon (e e' : ε) : Prop :=
    (M.endpoints e).1 ≠ (M.endpoints e').1 ∧
    (M.endpoints e).1 ≠ (M.endpoints e').2 ∧
    (M.endpoints e).2 ≠ (M.endpoints e').1 ∧
    (M.endpoints e).2 ≠ (M.endpoints e').2
  let q : ε × ε → ℝ := fun p =>
    if h : noCommon p.1 p.2 then
      Classical.choose (exists_uniform_segment_separation
        (M.disjoint_segments_of_no_common_endpoint C p.1 p.2 h.1 h.2.1 h.2.2.1 h.2.2.2))
    else 1
  have hq : ∀ p, 0 < q p := by
    intro p
    by_cases h : noCommon p.1 p.2
    · have hpos := (Classical.choose_spec (exists_uniform_segment_separation
        (M.disjoint_segments_of_no_common_endpoint C p.1 p.2
          h.1 h.2.1 h.2.2.1 h.2.2.2))).1
      simpa [q, h] using hpos
    · simp [q, h]
  obtain ⟨d, hd, hdle⟩ := exists_pos_le_all q hq
  refine ⟨d, hd, ?_⟩
  intro e e' h₁ h₂ h₃ h₄ x hx y hy
  have hnc : noCommon e e' := ⟨h₁, h₂, h₃, h₄⟩
  have h := hdle (e, e')
  have hqle : d ≤ Classical.choose (exists_uniform_segment_separation
      (M.disjoint_segments_of_no_common_endpoint C e e' h₁ h₂ h₃ h₄)) := by
    simpa [q, noCommon, hnc] using h
  exact hqle.trans ((Classical.choose_spec (exists_uniform_segment_separation
    (M.disjoint_segments_of_no_common_endpoint C e e' h₁ h₂ h₃ h₄))).2 x hx y hy)

/-- An interior mesh vertex cannot lie on an edge segment unless it is one
of that edge's endpoints. This is the separation fact needed for the finite
vertex-to-nonincident-edge distance bound. -/
theorem MeshEdgeGeometry.interior_vertex_mem_edge_segment_endpoint
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    (v : M.InteriorVertex) (e : ε)
    (hmem : M.incidence.position v.1 ∈ segment ℝ
      (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2)) :
    v.1 = (M.endpoints e).1 ∨ v.1 = (M.endpoints e).2 := by
  obtain ⟨i₀, hv₀, -⟩ := v.2
  have htri : M.incidence.position v.1 ∈ M.affine.mesh.triangles (M.incident e).1 := by
    have h := hmem
    rw [← M.shared_edge e] at h
    exact h.1
  have hvcell := C.mem_cells_of_mem_triangle hv₀ htri
  by_cases hfirst : v.1 = (M.endpoints e).1
  · exact Or.inl hfirst
  · right
    by_contra hsecond
    have hdet := C.nondegenerate (M.incident e).1 v.1
      (M.endpoints e).1 (M.endpoints e).2 hvcell
      (M.endpoints_in_first e).1 (M.endpoints_in_first e).2
      hfirst hsecond (M.endpoints_distinct e)
    have hzero := det2_sub_sub_zero_of_mem_segment hmem
    exact hdet hzero

/-- The same endpoint property holds for any labeled mesh vertex, including
vertices on the boundary of the mesh domain. -/
theorem MeshEdgeGeometry.mesh_vertex_mem_edge_segment_endpoint
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    (v : κ) (i₀ : ι) (hv₀ : v ∈ M.incidence.cells i₀) (e : ε)
    (hmem : M.incidence.position v ∈ segment ℝ
      (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2)) :
    v = (M.endpoints e).1 ∨ v = (M.endpoints e).2 := by
  have htri : M.incidence.position v ∈ M.affine.mesh.triangles (M.incident e).1 := by
    have h := hmem
    rw [← M.shared_edge e] at h
    exact h.1
  have hvcell := C.mem_cells_of_mem_triangle hv₀ htri
  by_cases hfirst : v = (M.endpoints e).1
  · exact Or.inl hfirst
  · right
    by_contra hsecond
    have hdet := C.nondegenerate (M.incident e).1 v
      (M.endpoints e).1 (M.endpoints e).2 hvcell
      (M.endpoints_in_first e).1 (M.endpoints_in_first e).2
      hfirst hsecond (M.endpoints_distinct e)
    exact hdet (det2_sub_sub_zero_of_mem_segment hmem)

/-- Every closed segment has positive infimum distance from a point outside it. -/
theorem infDist_pos_of_not_mem_segment {x u w : E2}
    (hx : x ∉ segment ℝ u w) : 0 < Metric.infDist x (segment ℝ u w) := by
  have hfin : ({u, w} : Set E2).Finite := by simp
  have hcompact : IsCompact (convexHull ℝ ({u, w} : Set E2)) :=
    hfin.isCompact_convexHull ℝ
  have hclosed : IsClosed (segment ℝ u w) := by
    rw [← convexHull_pair]
    exact hcompact.isClosed
  have hne : (segment ℝ u w).Nonempty := by
    rw [← convexHull_pair]
    exact ⟨u, subset_convexHull ℝ _ (by simp)⟩
  exact (hclosed.notMem_iff_infDist_pos hne).mp hx

/-- Finiteness gives one positive lower bound between all interior vertices
and all edge segments which do not have that vertex as an endpoint. -/
theorem MeshEdgeGeometry.exists_uniform_interior_vertex_edge_separation
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : M.InteriorVertex, ∀ e : ε,
      v.1 ≠ (M.endpoints e).1 → v.1 ≠ (M.endpoints e).2 →
      d ≤ Metric.infDist (M.incidence.position v.1)
        (segment ℝ (M.incidence.position (M.endpoints e).1)
          (M.incidence.position (M.endpoints e).2)) := by
  classical
  letI : Fintype M.InteriorVertex :=
    Fintype.ofInjective (fun v : M.InteriorVertex => v.1) Subtype.val_injective
  let q : M.InteriorVertex × ε → ℝ := fun p =>
    if p.1.1 = (M.endpoints p.2).1 ∨ p.1.1 = (M.endpoints p.2).2 then 1
    else Metric.infDist (M.incidence.position p.1.1)
      (segment ℝ (M.incidence.position (M.endpoints p.2).1)
        (M.incidence.position (M.endpoints p.2).2))
  have hq : ∀ p, 0 < q p := by
    intro p
    by_cases hp : p.1.1 = (M.endpoints p.2).1 ∨ p.1.1 = (M.endpoints p.2).2
    · simp [q, hp]
    · have hnot : M.incidence.position p.1.1 ∉
          segment ℝ (M.incidence.position (M.endpoints p.2).1)
            (M.incidence.position (M.endpoints p.2).2) := by
        intro hmem
        obtain hfirst | hsecond := M.interior_vertex_mem_edge_segment_endpoint C p.1 p.2 hmem
        · exact hp (Or.inl hfirst)
        · exact hp (Or.inr hsecond)
      simpa [q, hp] using infDist_pos_of_not_mem_segment hnot
  obtain ⟨d, hd, hdle⟩ := exists_pos_le_all q hq
  refine ⟨d, hd, ?_⟩
  intro v e hfirst hsecond
  have h := hdle (v, e)
  dsimp [q] at h
  rw [if_neg (not_or.mpr ⟨hfirst, hsecond⟩)] at h
  exact h

/-- Projection to the edge segment costs exactly the transverse coordinate. -/
theorem MeshEdgeGeometry.edgePoint_projection_distance
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (x : E2) :
    dist x (M.edgePoint e ((edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1, 0)) =
      |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| := by
  let z := edgeChart (M.incidence.position (M.endpoints e).1)
    (M.tangent e) (M.normal e) x
  have hdiff : x - M.edgePoint e (z.1, 0) = z.2 • M.normal e := by
    rw [M.frame_reconstruct e x]
    dsimp [MeshEdgeGeometry.edgePoint, z]
    module
  rw [dist_eq_norm, hdiff, norm_smul, M.normal_unit e, mul_one, Real.norm_eq_abs]

theorem MeshEdgeGeometry.unitDirection_close_to_first_tangent
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {c : ℝ} (hc : 0 < c) {x : E2}
    (h₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (h₂ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c *
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1) :
    ‖‖x - M.incidence.position (M.endpoints e).1‖⁻¹ •
      (x - M.incidence.position (M.endpoints e).1) - M.tangent e‖ < 2 * c := by
  let d := x - M.incidence.position (M.endpoints e).1
  let p := ‖d‖⁻¹ • d
  have hcoord₁ : ⟪d, M.tangent e⟫ =
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 := by rfl
  have hcoord₂ : ⟪d, M.normal e⟫ =
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2 := by rfl
  have hdne : d ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hcoord₁
    linarith [h₁, hcoord₁]
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hdne
  have hp : ‖p‖ = 1 := by
    change ‖‖d‖⁻¹ • d‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
  have hpt : 0 < ⟪p, M.tangent e⟫ := by
    change 0 < ⟪‖d‖⁻¹ • d, M.tangent e⟫
    rw [inner_smul_left, hcoord₁]
    simp only [RCLike.conj_to_real]
    exact mul_pos (inv_pos.mpr hdn) h₁
  have hpn : |⟪p, M.normal e⟫| < c * ⟪p, M.tangent e⟫ := by
    change |⟪‖d‖⁻¹ • d, M.normal e⟫| < c * ⟪‖d‖⁻¹ • d, M.tangent e⟫
    rw [inner_smul_left, hcoord₂, inner_smul_left, hcoord₁]
    simp only [RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr hdn)]
    calc
      ‖d‖⁻¹ * |(edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).2| <
          ‖d‖⁻¹ * (c * (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1) :=
        mul_lt_mul_of_pos_left h₂ (inv_pos.mpr hdn)
      _ = c * (‖d‖⁻¹ * (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1) := by ring
  exact norm_sub_lt_of_band (M.tangent_unit e) (M.normal_unit e)
    (M.tangent_normal_orthogonal e) hp hc hpt hpn

/-- Reversing an edge gives the same directional estimate from its second
endpoint, with both frame vectors negated. -/
theorem MeshEdgeGeometry.unitDirection_close_to_second_tangent
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {c : ℝ} (hc : 0 < c) {x : E2}
    (hx₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (hxℓ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (hx₂ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c *
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1)) :
    ‖‖x - M.incidence.position (M.endpoints e).2‖⁻¹ •
      (x - M.incidence.position (M.endpoints e).2) + M.tangent e‖ < 2 * c := by
  let s := M.incidence.position (M.endpoints e).1
  let t := M.tangent e
  let n := M.normal e
  let z := edgeChart s t n x
  let d := x - M.incidence.position (M.endpoints e).2
  let p := ‖d‖⁻¹ • d
  have hz : x = s + z.1 • t + z.2 • n := M.frame_reconstruct e x
  have he₂ : M.incidence.position (M.endpoints e).2 = s + M.edgeLength e • t := by
    rw [← M.edge_vector e]
    dsimp [s, t]
    abel
  have hd : d = (M.edgeLength e - z.1) • (-t) + (-z.2) • (-n) := by
    dsimp [d]
    rw [hz, he₂]
    dsimp [s, t, n, z, edgeChart]
    module
  have hnt : ⟪n, t⟫ = 0 := by
    dsimp [n, t]
    rw [real_inner_comm]
    exact M.tangent_normal_orthogonal e
  have hdt : ⟪d, -t⟫ = M.edgeLength e - z.1 := by
    rw [hd, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq]
    simp [t, n, M.tangent_unit, hnt]
  have hdn : ⟪d, -n⟫ = -z.2 := by
    rw [hd, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq]
    simp [t, n, M.normal_unit, M.tangent_normal_orthogonal]
  have hdtpos : 0 < M.edgeLength e - z.1 := by linarith [hxℓ]
  have hdne : d ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hdt
    linarith
  have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hdne
  have hp : ‖p‖ = 1 := by
    change ‖‖d‖⁻¹ • d‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdnorm.ne']
  have hpt : 0 < ⟪p, -t⟫ := by
    change 0 < ⟪‖d‖⁻¹ • d, -t⟫
    rw [inner_smul_left, hdt]
    simp only [RCLike.conj_to_real]
    exact mul_pos (inv_pos.mpr hdnorm) hdtpos
  have hpn : |⟪p, -n⟫| < c * ⟪p, -t⟫ := by
    change |⟪‖d‖⁻¹ • d, -n⟫| < c * ⟪‖d‖⁻¹ • d, -t⟫
    rw [inner_smul_left, hdn, inner_smul_left, hdt]
    simp only [RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr hdnorm)]
    have hz2 : |z.2| < c * (M.edgeLength e - z.1) := by simpa [z] using hx₂
    calc
      ‖d‖⁻¹ * |-z.2| < ‖d‖⁻¹ * (c * (M.edgeLength e - z.1)) := by
        exact mul_lt_mul_of_pos_left (by simpa using hz2) (inv_pos.mpr hdnorm)
      _ = c * (‖d‖⁻¹ * (M.edgeLength e - z.1)) := by ring
  have htn : ⟪-t, -n⟫ = 0 := by
    simpa [t, n, inner_neg_left, inner_neg_right] using M.tangent_normal_orthogonal e
  simpa [p, t, d, sub_neg_eq_add] using norm_sub_lt_of_band (by simpa [t] using M.tangent_unit e)
    (by simpa [n] using M.normal_unit e) htn hp hc hpt hpn

/-- Two narrow sectors with separated central unit directions cannot contain
the same normalized direction. This is the metric step for incident edges. -/
theorem no_common_direction_of_separated_unit_directions
    {p q u : E2} {c : ℝ}
    (hsep : 4 * c ≤ ‖p - q‖)
    (hpu : ‖u - p‖ < 2 * c)
    (hqu : ‖u - q‖ < 2 * c) : False := by
  have htri : ‖p - q‖ ≤ ‖p - u‖ + ‖u - q‖ := by
    calc
      ‖p - q‖ = ‖(p - u) + (u - q)‖ := by congr 1; abel
      _ ≤ ‖p - u‖ + ‖u - q‖ := norm_add_le _ _
  have hpu' : ‖p - u‖ < 2 * c := by simpa [norm_sub_rev] using hpu
  linarith

/-- The normalized direction from either endpoint to a point of an edge
rhombus is close to that endpoint's outward tangent. -/
theorem MeshEdgeGeometry.edge_rhombus_direction_close_at_endpoint
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (v : κ) {c : ℝ} (hc : 0 < c)
    {x : E2} (hv : v = (M.endpoints e).1 ∨ v = (M.endpoints e).2)
    (h₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (h₂ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (h₃ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1)) :
    ‖‖x - M.incidence.position v‖⁻¹ • (x - M.incidence.position v) -
      (if v = (M.endpoints e).1 then M.tangent e else -M.tangent e)‖ < 2 * c := by
  classical
  rcases hv with hstart | hend
  · subst v
    have hband : |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| < c *
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 :=
      lt_of_lt_of_le h₃ (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)
    simpa using M.unitDirection_close_to_first_tangent e hc h₁ hband
  · have hstart : v ≠ (M.endpoints e).1 := by
      intro h
      exact M.endpoints_distinct e (h.symm.trans hend)
    have hends : (M.endpoints e).2 ≠ (M.endpoints e).1 :=
      (M.endpoints_distinct e).symm
    have hband : |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| < c *
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1) :=
      lt_of_lt_of_le h₃ (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
    have hclose := M.unitDirection_close_to_second_tangent e hc h₁ h₂ hband
    simpa [hend, hends, sub_neg_eq_add] using hclose

/-- Two rhombi incident to the same vertex are disjoint when their outward
edge directions are separated by at least four times their slope. -/
theorem MeshEdgeGeometry.no_overlap_of_shared_endpoint_direction_gap
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e e' : ε) (v : κ) {c : ℝ} (hc : 0 < c)
    (hv : v = (M.endpoints e).1 ∨ v = (M.endpoints e).2)
    (hv' : v = (M.endpoints e').1 ∨ v = (M.endpoints e').2)
    (hgap : 4 * c ≤ ‖(if v = (M.endpoints e).1 then M.tangent e else -M.tangent e) -
      (if v = (M.endpoints e').1 then M.tangent e' else -M.tangent e')‖)
    {x : E2}
    (h₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (h₂ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (h₃ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1))
    (h₁' : 0 < (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1)
    (h₂' : (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1 < M.edgeLength e')
    (h₃' : |(edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1
        (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1)) : False := by
  classical
  have hclose := M.edge_rhombus_direction_close_at_endpoint e v hc hv h₁ h₂ h₃
  have hclose' := M.edge_rhombus_direction_close_at_endpoint e' v hc hv' h₁' h₂' h₃'
  exact no_common_direction_of_separated_unit_directions hgap hclose hclose'

/-- Conformity supplies the angular gap needed to exclude overlap of tapered
rhombi at any shared mesh vertex, including boundary vertices. -/
theorem MeshEdgeGeometry.no_overlap_of_conforming_vertex
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (v : κ)
    (τ : ℝ) (hτ : 0 < τ)
    (hdirs : ∀ e e' : M.IncidentEdge v, e ≠ e' →
      4 * τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖)
    {c : ℝ} (hc : 0 < c) (hcτ : c ≤ τ)
    (e e' : ε) (hne : e ≠ e')
    (hv : v = (M.endpoints e).1 ∨ v = (M.endpoints e).2)
    (hv' : v = (M.endpoints e').1 ∨ v = (M.endpoints e').2) {x : E2}
    (h₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (h₂ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (h₃ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1))
    (h₁' : 0 < (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1)
    (h₂' : (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1 < M.edgeLength e')
    (h₃' : |(edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1
        (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1)) : False := by
  classical
  let ie : M.IncidentEdge v := ⟨e, hv⟩
  let ie' : M.IncidentEdge v := ⟨e', hv'⟩
  have hne' : ie ≠ ie' := by
    intro h
    apply hne
    exact congrArg Subtype.val h
  have hstar := hdirs ie ie' hne'
  have hgap : 4 * c ≤ ‖(if v = (M.endpoints e).1 then M.tangent e else -M.tangent e) -
      (if v = (M.endpoints e').1 then M.tangent e' else -M.tangent e')‖ := by
    have hmul : 4 * c ≤ 4 * τ := by linarith
    have hdir : 4 * τ ≤ ‖M.vertexEdgeTangent v ie - M.vertexEdgeTangent v ie'‖ := hstar
    simpa [MeshEdgeGeometry.vertexEdgeTangent, ie, ie'] using hmul.trans hdir
  exact M.no_overlap_of_shared_endpoint_direction_gap e e' v hc hv hv' hgap
    h₁ h₂ h₃ h₁' h₂' h₃'

/-- The `VertexStar` at an interior mesh vertex supplies a positive uniform
angular gap between all distinct outgoing edge directions. -/
theorem MeshEdgeGeometry.exists_interior_vertex_direction_gap
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (v : M.InteriorVertex) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ e e' : M.IncidentEdge v.1, e ≠ e' →
      4 * τ ≤ ‖M.vertexEdgeTangent v.1 e - M.vertexEdgeTangent v.1 e'‖ := by
  classical
  let W := M.interiorVertexStars C hr hinj v
  let τ : ℝ := Classical.choose W.exists_slope
  have hslope := Classical.choose_spec W.exists_slope
  have hτ : 0 < τ := hslope.1
  have hτs : τ ≤ W.side_slope := hslope.2.1
  have hgap : ∀ e e', e ≠ e' → 4 * τ ≤ ‖W.t e - W.t e'‖ := hslope.2.2
  refine ⟨τ, hτ, ?_⟩
  intro e e' hne
  simpa [W, MeshEdgeGeometry.interiorVertexStars, MeshEdgeGeometry.orientVertexStarAt,
    MeshEdgeGeometry.vertexStar] using hgap e e' hne

/-- Conformity alone gives a positive angular gap between distinct edges at
any mesh vertex, including boundary vertices. -/
theorem MeshEdgeGeometry.exists_conforming_vertex_direction_gap
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (v : κ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ e e' : M.IncidentEdge v, e ≠ e' →
      4 * τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖ := by
  classical
  let q : M.IncidentEdge v × M.IncidentEdge v → ℝ := fun p =>
    if p.1 = p.2 then 1 else
      ‖M.vertexEdgeTangent v p.1 - M.vertexEdgeTangent v p.2‖ / 4
  have hq : ∀ p, 0 < q p := by
    intro p
    by_cases hp : p.1 = p.2
    · simp [q, hp]
    · simp only [q, if_neg hp]
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
        (C.distinct_directions p.1 p.2 hp))) (by norm_num)
  obtain ⟨τ, hτ, hle⟩ := exists_pos_le_all q hq
  refine ⟨τ, hτ, ?_⟩
  intro e e' hne
  have h := hle (e, e')
  have h' : τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖ / 4 := by
    simpa [q, hne] using h
  linarith

/-- Finiteness of the vertex set gives one angular scale valid at every mesh
vertex, including boundary vertices. -/
theorem MeshEdgeGeometry.exists_uniform_conforming_vertex_direction_gap
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ v (e e' : M.IncidentEdge v), e ≠ e' →
      4 * τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖ := by
  classical
  let q : κ → ℝ := fun v => Classical.choose (M.exists_conforming_vertex_direction_gap C v)
  have hq : ∀ v, 0 < q v := fun v =>
    (Classical.choose_spec (M.exists_conforming_vertex_direction_gap C v)).1
  obtain ⟨τ, hτ, hle⟩ := exists_pos_le_all q hq
  refine ⟨τ, hτ, ?_⟩
  intro v e e' hne
  have hlocal := (Classical.choose_spec (M.exists_conforming_vertex_direction_gap C v)).2 e e' hne
  have hscale := hle v
  dsimp [q] at hscale
  have hmul : 4 * τ ≤ 4 * q v := by nlinarith
  exact hmul.trans hlocal

/-- One slope simultaneously satisfies the edge estimates, the interior
vertex smoothing constraints, the affine edge formula, and the angular gap at
every mesh vertex. -/
theorem MeshEdgeGeometry.exists_joint_smoothing_slope
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    {αmin : ℝ} (hα : 0 < αmin) :
    ∃ ρ₀ μ c τ : ℝ, 0 < ρ₀ ∧ 0 < μ ∧ 0 < c ∧ 0 < τ ∧ c ≤ τ ∧
      (∀ v v' : M.InteriorVertex, v ≠ v' →
        Disjoint (ball (M.incidence.position v.1) (2 * ρ₀))
          (ball (M.incidence.position v'.1) (2 * ρ₀))) ∧
      (∀ e, 4 * ρ₀ < M.edgeLength e) ∧
      Real.arctan c < αmin / 3 ∧
      (∀ e, μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
        c * M.edgeBandK e ≤ μ / 2) ∧
      (∀ v : M.InteriorVertex,
        c < (M.interiorVertexConeData C hr hinj v).τ) ∧
      (∀ e x, 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 →
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
        |(edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).2| < c * min
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1
            (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1) →
        M.affine.map x = M.affine.map (M.incidence.position (M.endpoints e).1) +
          edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x)) ∧
      (∀ e, cross (M.edgeXi1 e) (M.edgeXi2First e) ≠ 0) ∧
      (∀ e, cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠ 0) ∧
      (∀ e (κ' : ℝ), 0 < κ' →
        cross (M.edgeXi1 e) (M.edgeXi2Second e) ≠
          -(κ' • cross (M.edgeXi1 e) (M.edgeXi2First e))) ∧
      (∀ v (e e' : M.IncidentEdge v), e ≠ e' →
        4 * τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖) := by
  obtain ⟨ρ₀, μ, c₀, hρ₀, hμ, hc₀, hballs, hρℓ, hangle₀, hedge₀,
    hvertex₀, hform₀, hnp, hnm, hnf⟩ :=
      M.exists_conforming_smoothing_predata_with_edge_form C hr hinj hα
  obtain ⟨τ, hτ, hdirs⟩ := M.exists_uniform_conforming_vertex_direction_gap C
  let c := min c₀ τ
  have hc : 0 < c := lt_min hc₀ hτ
  have hcle₀ : c ≤ c₀ := min_le_left _ _
  have hcleτ : c ≤ τ := min_le_right _ _
  have hangle : Real.arctan c < αmin / 3 :=
    (Real.arctan_mono hcle₀).trans_lt hangle₀
  have hedge : ∀ e, μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
      μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
      c * M.edgeBandK e ≤ μ / 2 := by
    intro e
    obtain ⟨ha, hb, hK⟩ := hedge₀ e
    have hKnonneg : 0 ≤ M.edgeBandK e := by
      unfold MeshEdgeGeometry.edgeBandK
      positivity
    refine ⟨ha, hb, ?_⟩
    exact (mul_le_mul_of_nonneg_right hcle₀ hKnonneg).trans hK
  have hvertex : ∀ v : M.InteriorVertex,
      c < (M.interiorVertexConeData C hr hinj v).τ := by
    intro v
    exact lt_of_le_of_lt hcle₀ (hvertex₀ v).1
  have hform : ∀ e x, 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 →
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
      |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| < c * min
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1
          (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1) →
      M.affine.map x = M.affine.map (M.incidence.position (M.endpoints e).1) +
        edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x) := by
    intro e x hx₁ hxℓ hx₂
    apply hform₀ e x hx₁ hxℓ
    have hmin : 0 < min (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1) := lt_min hx₁ (by linarith)
    exact hx₂.trans_le (mul_le_mul_of_nonneg_right hcle₀ hmin.le)
  refine ⟨ρ₀, μ, c, τ, hρ₀, hμ, hc, hτ, hcleτ, hballs, hρℓ,
    hangle, hedge, hvertex, hform, hnp, hnm, hnf, ?_⟩
  intro v e e' hne
  exact hdirs v e e' hne

/-- The selected cone-data slope is exactly the admissible slope from the
vertex-star direction-gap construction. -/
theorem MeshEdgeGeometry.interior_vertex_cone_direction_gap
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (v : M.InteriorVertex) (e e' : M.IncidentEdge v.1) (hne : e ≠ e') :
    4 * (M.interiorVertexConeData C hr hinj v).τ ≤
      ‖(M.interiorVertexConeData C hr hinj v).t e -
        (M.interiorVertexConeData C hr hinj v).t e'‖ := by
  classical
  let W := M.interiorVertexStars C hr hinj v
  change 4 * Classical.choose W.exists_slope ≤ ‖W.t e - W.t e'‖
  exact (Classical.choose_spec W.exists_slope).2.2 e e' hne

/-- At an interior mesh vertex, the cone slope supplied by its `VertexStar`
excludes intersections of the corresponding incident edge rhombi. -/
theorem MeshEdgeGeometry.no_overlap_of_interior_vertex_cone
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (v : M.InteriorVertex) {c : ℝ} (hc : 0 < c)
    (hcτ : c ≤ (M.interiorVertexConeData C hr hinj v).τ)
    (e e' : M.IncidentEdge v.1) (hne : e ≠ e') {x : E2}
    (h₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e.1).1)
      (M.tangent e.1) (M.normal e.1) x).1)
    (h₂ : (edgeChart (M.incidence.position (M.endpoints e.1).1)
      (M.tangent e.1) (M.normal e.1) x).1 < M.edgeLength e.1)
    (h₃ : |(edgeChart (M.incidence.position (M.endpoints e.1).1)
      (M.tangent e.1) (M.normal e.1) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e.1).1)
          (M.tangent e.1) (M.normal e.1) x).1
        (M.edgeLength e.1 - (edgeChart (M.incidence.position (M.endpoints e.1).1)
          (M.tangent e.1) (M.normal e.1) x).1))
    (h₁' : 0 < (edgeChart (M.incidence.position (M.endpoints e'.1).1)
      (M.tangent e'.1) (M.normal e'.1) x).1)
    (h₂' : (edgeChart (M.incidence.position (M.endpoints e'.1).1)
      (M.tangent e'.1) (M.normal e'.1) x).1 < M.edgeLength e'.1)
    (h₃' : |(edgeChart (M.incidence.position (M.endpoints e'.1).1)
      (M.tangent e'.1) (M.normal e'.1) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e'.1).1)
          (M.tangent e'.1) (M.normal e'.1) x).1
        (M.edgeLength e'.1 - (edgeChart (M.incidence.position (M.endpoints e'.1).1)
          (M.tangent e'.1) (M.normal e'.1) x).1)) : False := by
  classical
  let V := M.interiorVertexConeData C hr hinj v
  have hstar := M.interior_vertex_cone_direction_gap C hr hinj v e e' hne
  have hgap : 4 * c ≤ ‖(if v.1 = (M.endpoints e.1).1 then M.tangent e.1
      else -M.tangent e.1) -
      (if v.1 = (M.endpoints e'.1).1 then M.tangent e'.1
        else -M.tangent e'.1)‖ := by
    have hout : (if v.1 = (M.endpoints e.1).1 then M.tangent e.1
        else -M.tangent e.1) = V.t e := by
      by_cases hfirst : v.1 = (M.endpoints e.1).1
      · simpa [hfirst, V] using
          (M.interior_vertex_edge_correspondence C hr hinj v e).1 hfirst |>.1.symm
      · have hsecond : v.1 = (M.endpoints e.1).2 := e.2.resolve_left hfirst
        simpa [hfirst, V] using
          (M.interior_vertex_edge_correspondence C hr hinj v e).2 hsecond |>.1.symm
    have hout' : (if v.1 = (M.endpoints e'.1).1 then M.tangent e'.1
        else -M.tangent e'.1) = V.t e' := by
      by_cases hfirst : v.1 = (M.endpoints e'.1).1
      · simpa [hfirst, V] using
          (M.interior_vertex_edge_correspondence C hr hinj v e').1 hfirst |>.1.symm
      · have hsecond : v.1 = (M.endpoints e'.1).2 := e'.2.resolve_left hfirst
        simpa [hfirst, V] using
          (M.interior_vertex_edge_correspondence C hr hinj v e').2 hsecond |>.1.symm
    rw [hout, hout']
    have hmul : 4 * c ≤ 4 * V.τ := by nlinarith
    exact hmul.trans hstar
  exact M.no_overlap_of_shared_endpoint_direction_gap e.1 e'.1 v.1 hc e.2 e'.2 hgap
    h₁ h₂ h₃ h₁' h₂' h₃'

/-- A point in a tapered edge rhombus lies within half its width coefficient
times the edge length of the underlying closed segment. -/
theorem MeshEdgeGeometry.dist_to_edge_segment_of_rhombus
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {c : ℝ} (hc : 0 ≤ c) {x : E2}
    (hx₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (hxℓ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (hx₂ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1)) :
    Metric.infDist x (segment ℝ (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2)) < c * M.edgeLength e / 2 := by
  let z := edgeChart (M.incidence.position (M.endpoints e).1)
    (M.tangent e) (M.normal e) x
  let y := M.edgePoint e (z.1, 0)
  have hℓ := M.edgeLength_pos e
  have hratio : z.1 / M.edgeLength e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx₁.le hℓ.le, (div_le_one hℓ).mpr hxℓ.le⟩
  have hline := lineMap_mem_segment ℝ (M.incidence.position (M.endpoints e).1)
    (M.incidence.position (M.endpoints e).2) hratio
  have heq : AffineMap.lineMap (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2) (z.1 / M.edgeLength e) = y := by
    rw [AffineMap.lineMap_apply_module', M.edge_vector e]
    dsimp [y, z, MeshEdgeGeometry.edgePoint, edgeChart]
    simp only [zero_smul, add_zero]
    rw [smul_smul, div_mul_cancel₀ _ hℓ.ne']
    abel
  have hyseg : y ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2) := by
    rw [← heq]
    exact hline
  have hdistxy : dist x y = |z.2| := by
    simpa [y, z] using M.edgePoint_projection_distance e x
  have hmin : min z.1 (M.edgeLength e - z.1) ≤ M.edgeLength e / 2 := by
    have h1 := min_le_left z.1 (M.edgeLength e - z.1)
    have h2 := min_le_right z.1 (M.edgeLength e - z.1)
    linarith
  have hxy : dist x y < c * M.edgeLength e / 2 := by
    rw [hdistxy]
    have hz₂ : |z.2| < c * min z.1 (M.edgeLength e - z.1) := by simpa [z] using hx₂
    nlinarith [mul_le_mul_of_nonneg_left hmin hc]
  have hinf : Metric.infDist x
      (segment ℝ (M.incidence.position (M.endpoints e).1)
        (M.incidence.position (M.endpoints e).2)) ≤ dist x y :=
    Metric.infDist_le_dist_of_mem (x := x) hyseg
  exact lt_of_le_of_lt hinf hxy

/-- The orthogonal coordinate projection of a point onto an edge lies on the
edge segment whenever its longitudinal coordinate is in the edge interval. -/
theorem MeshEdgeGeometry.exists_edge_segment_projection
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x : E2}
    (hx₁ : 0 ≤ (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (hxℓ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 ≤ M.edgeLength e) :
    ∃ y ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2),
      dist x y = |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| := by
  let z := edgeChart (M.incidence.position (M.endpoints e).1)
    (M.tangent e) (M.normal e) x
  let y := M.edgePoint e (z.1, 0)
  have hℓ := M.edgeLength_pos e
  have hratio : z.1 / M.edgeLength e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx₁ hℓ.le, (div_le_one hℓ).mpr hxℓ⟩
  have hline := lineMap_mem_segment ℝ (M.incidence.position (M.endpoints e).1)
    (M.incidence.position (M.endpoints e).2) hratio
  have heq : AffineMap.lineMap (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2) (z.1 / M.edgeLength e) = y := by
    rw [AffineMap.lineMap_apply_module', M.edge_vector e]
    dsimp [y, z, MeshEdgeGeometry.edgePoint, edgeChart]
    simp only [zero_smul, add_zero]
    rw [smul_smul, div_mul_cancel₀ _ hℓ.ne']
    abel
  have hyseg : y ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2) := by
    rw [← heq]
    exact hline
  have hdist : dist x y = |z.2| := by
    simpa [y, z] using M.edgePoint_projection_distance e x
  exact ⟨y, hyseg, by simpa [z] using hdist⟩

/-- Tapered rhombi around two geometrically separated edges are disjoint as
soon as their total half-width is below the separation of the segments. -/
theorem MeshEdgeGeometry.rhombi_disjoint_of_segment_separation
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e e' : ε) {c d : ℝ}
    (hc : 0 ≤ c)
    (hsep : ∀ y ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
        (M.incidence.position (M.endpoints e).2),
      ∀ z ∈ segment ℝ (M.incidence.position (M.endpoints e').1)
        (M.incidence.position (M.endpoints e').2), d ≤ dist y z)
    (hwidth : c * (M.edgeLength e + M.edgeLength e') / 2 < d)
    {x : E2}
    (h₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (h₂ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (h₃ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1))
    (h₁' : 0 < (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1)
    (h₂' : (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1 < M.edgeLength e')
    (h₃' : |(edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1
        (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1)) : False := by
  obtain ⟨y, hy, hxy⟩ := M.exists_edge_segment_projection e h₁.le h₂.le
  obtain ⟨z, hz, hxz⟩ := M.exists_edge_segment_projection e' h₁'.le h₂'.le
  have hmin : min (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1
      (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1) ≤ M.edgeLength e / 2 := by
    have hleft := min_le_left
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1
      (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1)
    have hright := min_le_right
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1
      (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1)
    linarith
  have hmin' : min (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1
      (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
        (M.tangent e') (M.normal e') x).1) ≤ M.edgeLength e' / 2 := by
    have hleft := min_le_left
      (edgeChart (M.incidence.position (M.endpoints e').1)
        (M.tangent e') (M.normal e') x).1
      (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
        (M.tangent e') (M.normal e') x).1)
    have hright := min_le_right
      (edgeChart (M.incidence.position (M.endpoints e').1)
        (M.tangent e') (M.normal e') x).1
      (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
        (M.tangent e') (M.normal e') x).1)
    linarith
  have hxy' : dist x y < c * M.edgeLength e / 2 := by
    rw [hxy]
    nlinarith [mul_le_mul_of_nonneg_left hmin hc]
  have hxz' : dist x z < c * M.edgeLength e' / 2 := by
    rw [hxz]
    nlinarith [mul_le_mul_of_nonneg_left hmin' hc]
  have hlower := hsep y hy z hz
  have htri : dist y z ≤ dist y x + dist x z := dist_triangle y x z
  rw [dist_comm y x] at htri
  linarith

/-- A sufficiently narrow edge rhombus cannot enter a small disk around a
nonincident interior vertex. -/
theorem MeshEdgeGeometry.no_nonincident_edge_rhombus_near_vertex
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) {d ρ slope : ℝ}
    (hρ : 0 < ρ) (hslope : 0 < slope) (v : M.InteriorVertex) (e : ε)
    (hfar : d ≤ Metric.infDist (M.incidence.position v.1)
      (segment ℝ (M.incidence.position (M.endpoints e).1)
        (M.incidence.position (M.endpoints e).2)))
    (hsmall : 2 * ρ + slope * M.edgeLength e / 2 ≤ d)
    {x : E2} (hx : ‖x - M.incidence.position v.1‖ < 2 * ρ)
    (hx₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (hxℓ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (hx₂ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < slope * min
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1)) : False := by
  let z := edgeChart (M.incidence.position (M.endpoints e).1)
    (M.tangent e) (M.normal e) x
  let y := M.edgePoint e (z.1, 0)
  have hyseg : y ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2) := by
    have hℓ := M.edgeLength_pos e
    have hratio : z.1 / M.edgeLength e ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx₁.le hℓ.le, (div_le_one hℓ).mpr hxℓ.le⟩
    have hline := lineMap_mem_segment ℝ (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2) hratio
    have heq : AffineMap.lineMap (M.incidence.position (M.endpoints e).1)
        (M.incidence.position (M.endpoints e).2) (z.1 / M.edgeLength e) = y := by
      rw [AffineMap.lineMap_apply_module', M.edge_vector e]
      dsimp [y, z, MeshEdgeGeometry.edgePoint, edgeChart]
      simp only [zero_smul, add_zero]
      rw [smul_smul, div_mul_cancel₀ _ hℓ.ne']
      abel
    rw [heq] at hline
    exact hline
  have hdistxy : dist x y = |z.2| := by
    simpa [y, z] using M.edgePoint_projection_distance e x
  have hdistvy : dist (M.incidence.position v.1) y ≤
      dist (M.incidence.position v.1) x + dist x y := dist_triangle _ x y
  have hmin : min z.1 (M.edgeLength e - z.1) ≤ M.edgeLength e / 2 := by
    have h1 := min_le_left z.1 (M.edgeLength e - z.1)
    have h2 := min_le_right z.1 (M.edgeLength e - z.1)
    linarith
  have htrans := hx₂.trans_le (mul_le_mul_of_nonneg_left hmin hslope.le)
  have hdist : dist (M.incidence.position v.1) x = ‖x - M.incidence.position v.1‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  rw [hdistxy, hdist] at hdistvy
  have hnear : dist (M.incidence.position v.1) y < d := by linarith
  have hinf : Metric.infDist (M.incidence.position v.1)
      (segment ℝ (M.incidence.position (M.endpoints e).1)
        (M.incidence.position (M.endpoints e).2)) ≤
        dist (M.incidence.position v.1) y :=
    Metric.infDist_le_dist_of_mem (x := M.incidence.position v.1) hyseg
  linarith

/-- Conformity and segment separation together rule out all intersections of
distinct tapered edge rhombi: edges sharing a vertex use the angular sectors,
and disjoint edges use the positive distance between their segments. -/
theorem MeshEdgeGeometry.rhombi_disjoint_of_conformity
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {τ c d : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hcτ : c ≤ τ)
    (hdirs : ∀ v (e e' : M.IncidentEdge v), e ≠ e' →
      4 * τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖)
    (hsep : ∀ e e',
      (M.endpoints e).1 ≠ (M.endpoints e').1 →
      (M.endpoints e).1 ≠ (M.endpoints e').2 →
      (M.endpoints e).2 ≠ (M.endpoints e').1 →
      (M.endpoints e).2 ≠ (M.endpoints e').2 →
      ∀ x ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
          (M.incidence.position (M.endpoints e).2),
        ∀ y ∈ segment ℝ (M.incidence.position (M.endpoints e').1)
          (M.incidence.position (M.endpoints e').2), d ≤ dist x y)
    (hwidth : ∀ e e', c * (M.edgeLength e + M.edgeLength e') / 2 < d)
    (e e' : ε) (hne : e ≠ e') {x : E2}
    (h₁ : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (h₂ : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e)
    (h₃ : |(edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1))
    (h₁' : 0 < (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1)
    (h₂' : (edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).1 < M.edgeLength e')
    (h₃' : |(edgeChart (M.incidence.position (M.endpoints e').1)
      (M.tangent e') (M.normal e') x).2| < c * min
        (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1
        (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1)) : False := by
  classical
  by_cases h₁₁ : (M.endpoints e).1 = (M.endpoints e').1
  · exact M.no_overlap_of_conforming_vertex C (M.endpoints e).1 τ hτ
      (by intro u u' hne'; exact hdirs (M.endpoints e).1 u u' hne') hc hcτ
      e e' hne (Or.inl rfl) (Or.inl h₁₁) h₁ h₂ h₃ h₁' h₂' h₃'
  · by_cases h₁₂ : (M.endpoints e).1 = (M.endpoints e').2
    · exact M.no_overlap_of_conforming_vertex C (M.endpoints e).1 τ hτ
        (by intro u u' hne'; exact hdirs (M.endpoints e).1 u u' hne') hc hcτ
        e e' hne (Or.inl rfl) (Or.inr h₁₂) h₁ h₂ h₃ h₁' h₂' h₃'
    · by_cases h₂₁ : (M.endpoints e).2 = (M.endpoints e').1
      · exact M.no_overlap_of_conforming_vertex C (M.endpoints e).2 τ hτ
          (by intro u u' hne'; exact hdirs (M.endpoints e).2 u u' hne') hc hcτ
          e e' hne (Or.inr rfl) (Or.inl h₂₁) h₁ h₂ h₃ h₁' h₂' h₃'
      · by_cases h₂₂ : (M.endpoints e).2 = (M.endpoints e').2
        · exact M.no_overlap_of_conforming_vertex C (M.endpoints e).2 τ hτ
            (by intro u u' hne'; exact hdirs (M.endpoints e).2 u u' hne') hc hcτ
            e e' hne (Or.inr rfl) (Or.inr h₂₂) h₁ h₂ h₃ h₁' h₂' h₃'
        · exact M.rhombi_disjoint_of_segment_separation e e' hc.le
            (hsep e e' h₁₁ h₁₂ h₂₁ h₂₂) (hwidth e e')
            h₁ h₂ h₃ h₁' h₂' h₃'

/-- Shrink a slope satisfying all analytic and vertex constraints so that it
also separates every nonincident pair of edge rhombi. The finite total edge
length bounds every individual length. -/
theorem MeshEdgeGeometry.exists_uniform_rhombi_disjoint_slope
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {τ c d : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hcτ : c ≤ τ) (hd : 0 < d)
    (hdirs : ∀ v (e e' : M.IncidentEdge v), e ≠ e' →
      4 * τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖)
    (hsep : ∀ e e',
      (M.endpoints e).1 ≠ (M.endpoints e').1 →
      (M.endpoints e).1 ≠ (M.endpoints e').2 →
      (M.endpoints e).2 ≠ (M.endpoints e').1 →
      (M.endpoints e).2 ≠ (M.endpoints e').2 →
      ∀ x ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
          (M.incidence.position (M.endpoints e).2),
        ∀ y ∈ segment ℝ (M.incidence.position (M.endpoints e').1)
          (M.incidence.position (M.endpoints e').2), d ≤ dist x y) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ c' ≤ τ ∧
      ∀ e e' : ε, e ≠ e' → ∀ x,
        0 < (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 →
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
        |(edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).2| < c' * min
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1
            (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1) →
        ¬ (0 < (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1 ∧
          (edgeChart (M.incidence.position (M.endpoints e').1)
            (M.tangent e') (M.normal e') x).1 < M.edgeLength e' ∧
          |(edgeChart (M.incidence.position (M.endpoints e').1)
            (M.tangent e') (M.normal e') x).2| < c' * min
              (edgeChart (M.incidence.position (M.endpoints e').1)
                (M.tangent e') (M.normal e') x).1
              (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
                (M.tangent e') (M.normal e') x).1)) := by
  classical
  let H : ℝ := ∑ e : ε, M.edgeLength e
  have hH : 0 ≤ H := by
    dsimp [H]
    exact Finset.sum_nonneg fun e _ => (M.edgeLength_pos e).le
  have hℓ : ∀ e, M.edgeLength e ≤ H := by
    intro e
    dsimp [H]
    exact Finset.single_le_sum (fun e _ => (M.edgeLength_pos e).le) (Finset.mem_univ e)
  let c' := min c (d / (H + 1))
  have hc' : 0 < c' := lt_min hc (div_pos hd (by linarith))
  have hclec : c' ≤ c := min_le_left _ _
  have hcleH : c' ≤ d / (H + 1) := min_le_right _ _
  have hwidth : ∀ e e', c' * (M.edgeLength e + M.edgeLength e') / 2 < d := by
    intro e e'
    have hsum : M.edgeLength e + M.edgeLength e' ≤ 2 * H := by
      have h₁ := hℓ e
      have h₂ := hℓ e'
      linarith
    have hmul₁ : c' * (M.edgeLength e + M.edgeLength e') / 2 ≤ c' * H := by
      have := mul_le_mul_of_nonneg_left hsum hc'.le
      nlinarith
    have hmul₂ : c' * H ≤ (d / (H + 1)) * H :=
      mul_le_mul_of_nonneg_right hcleH hH
    have hfrac : (d / (H + 1)) * H < d := by
      have hden : 0 < H + 1 := by linarith
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hden).2
      nlinarith
    exact hmul₁.trans_lt (hmul₂.trans_lt hfrac)
  refine ⟨c', hc', hclec, hclec.trans hcτ, ?_⟩
  intro e e' hne x h₁ h₂ h₃ h'
  rcases h' with ⟨h₁', h₂', h₃'⟩
  exact M.rhombi_disjoint_of_conformity C hτ hc' (hclec.trans hcτ) hdirs hsep
    hwidth e e' hne h₁ h₂ h₃ h₁' h₂' h₃'

/-- Conformity alone supplies the segment-separation input, so a finite
conforming mesh always has a positive common edge slope with pairwise
disjoint rhombi. -/
theorem MeshEdgeGeometry.exists_conforming_rhombi_disjoint_slope
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hcτ : c ≤ τ)
    (hdirs : ∀ v (e e' : M.IncidentEdge v), e ≠ e' →
      4 * τ ≤ ‖M.vertexEdgeTangent v e - M.vertexEdgeTangent v e'‖) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ c' ≤ τ ∧
      ∀ e e' : ε, e ≠ e' → ∀ x,
        0 < (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 →
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
        |(edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).2| < c' * min
            (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1
            (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
              (M.tangent e) (M.normal e) x).1) →
        ¬ (0 < (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1 ∧
          (edgeChart (M.incidence.position (M.endpoints e').1)
            (M.tangent e') (M.normal e') x).1 < M.edgeLength e' ∧
          |(edgeChart (M.incidence.position (M.endpoints e').1)
            (M.tangent e') (M.normal e') x).2| < c' * min
              (edgeChart (M.incidence.position (M.endpoints e').1)
                (M.tangent e') (M.normal e') x).1
              (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
                (M.tangent e') (M.normal e') x).1)) := by
  obtain ⟨d, hd, hsep⟩ := M.exists_uniform_nonincident_edge_separation C
  exact M.exists_uniform_rhombi_disjoint_slope C hτ hc hcτ hd hdirs hsep

end

end BenBelgacemBennequin
