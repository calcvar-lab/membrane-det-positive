import BenBelgacemBennequin.MeshSmoothingLayoutBuilder
import BenBelgacemBennequin.MeshAffineLocalBounds

/-! The affine mesh proves the smoothness and positive-Jacobian inputs away
from the edge and vertex modification regions. -/
namespace BenBelgacemBennequin

open Set Filter Metric MeasureTheory Homogenization
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

/-- A finite set of mesh vertices contained in open injectivity patches has
one common ball radius on which the map is injective at every vertex. -/
theorem exists_uniform_vertex_radius_of_open_injectivity_patches
    {κ : Type*} [Fintype κ] {F : E2 → E3}
    (pos : κ → E2)
    (hpatch : ∀ v, ∃ U : Set E2, IsOpen U ∧ pos v ∈ U ∧ InjOn F U) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, InjOn F (ball (pos v) r) := by
  classical
  by_cases hκ : Nonempty κ
  · let rad : κ → ℝ := fun v => Classical.choose
      (Metric.isOpen_iff.mp (Classical.choose_spec (hpatch v)).1
        (pos v) (Classical.choose_spec (hpatch v)).2.1)
    have hrad_pos : ∀ v, 0 < rad v := by
      intro v
      exact (Classical.choose_spec
        (Metric.isOpen_iff.mp (Classical.choose_spec (hpatch v)).1
          (pos v) (Classical.choose_spec (hpatch v)).2.1)).1
    have hrad_ball : ∀ v, ball (pos v) (rad v) ⊆ (Classical.choose (hpatch v)) := by
      intro v
      exact (Classical.choose_spec
        (Metric.isOpen_iff.mp (Classical.choose_spec (hpatch v)).1
          (pos v) (Classical.choose_spec (hpatch v)).2.1)).2
    obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image Finset.univ rad
      (Finset.univ_nonempty_iff.mpr hκ)
    refine ⟨rad v₀, hrad_pos v₀, ?_⟩
    intro v
    apply (Classical.choose_spec (hpatch v)).2.2.mono
    exact (Metric.ball_subset_ball (hmin v (Finset.mem_univ v))).trans (hrad_ball v)
  · refine ⟨1, by norm_num, ?_⟩
    intro v
    exact (hκ ⟨v⟩).elim

/-- The open patches already attached to an affine mesh yield a common
injectivity radius for all labeled vertices that occur in its cells. -/
theorem MeshEdgeGeometry.exists_uniform_vertex_radius_of_vertex_coverage
    {ι κ ε : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε)
    (hvertices : ∀ v : κ, ∃ i, v ∈ M.incidence.cells i) :
    ∃ r : ℝ, 0 < r ∧
      ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r) := by
  have hpatch : ∀ v : κ, ∃ U : Set E2, IsOpen U ∧ M.incidence.position v ∈ U ∧
      InjOn M.affine.map U := by
    intro v
    obtain ⟨i, hvi⟩ := hvertices v
    have hvtri : M.incidence.position v ∈ M.affine.mesh.triangles i := by
      rw [M.triangle_eq_hull i]
      exact subset_convexHull ℝ _ ⟨v, hvi, rfl⟩
    exact ⟨M.affine.mesh.patches i, M.affine.mesh.patch_open i,
      M.affine.mesh.triangle_subset_patch i hvtri, M.affine.locally_injective_on_patch i⟩
  exact exists_uniform_vertex_radius_of_open_injectivity_patches
    M.incidence.position hpatch

/-- Every non-endpoint point of a labeled mesh edge lies in the corresponding
open rhombus of a layout whose edge frame is the mesh frame. -/
theorem MeshEdgeGeometry.segment_point_mem_layout_rhombus
    {ι κ ε κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ε] [Fintype κ']
    (M : MeshEdgeGeometry ι κ ε) (L : SmoothingLayout ε κ') (e : ε)
    (hframe : L.s e = M.incidence.position (M.endpoints e).1 ∧
      L.t e = M.tangent e ∧ L.n e = M.normal e ∧ L.ℓ e = M.edgeLength e)
    {x : E2}
    (hx : x ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2))
    (hxs : x ≠ M.incidence.position (M.endpoints e).1)
    (hxt : x ≠ M.incidence.position (M.endpoints e).2) :
    x ∈ L.rhombus e := by
  obtain ⟨a, b, ha, hb, hab, hrep⟩ := mem_segment_iff_div.mp hx
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by linarith
    subst a
    have hbpos : 0 < b := by linarith
    have hrep' : (b / b) • M.incidence.position (M.endpoints e).2 = x := by
      simpa [hbpos.ne'] using hrep
    apply hxt
    simpa [hbpos.ne'] using hrep'.symm
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by linarith
    subst b
    have hapos : 0 < a := by linarith
    have hrep' : (a / a) • M.incidence.position (M.endpoints e).1 = x := by
      simpa [hapos.ne'] using hrep
    apply hxs
    simpa [hapos.ne'] using hrep'.symm
  have hqpos : 0 < b / (a + b) := div_pos hb_pos hab
  have hq_lt : b / (a + b) < 1 := by
    rw [div_lt_one hab]
    linarith
  have hsub : x - M.incidence.position (M.endpoints e).1 =
      (b / (a + b)) • (M.incidence.position (M.endpoints e).2 -
        M.incidence.position (M.endpoints e).1) := by
    have hsum : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hab.ne']
    have hcoeff : a / (a + b) = 1 - b / (a + b) := by linarith
    rw [← hrep, hcoeff]
    module
  have hcoord1 : (edgeChart (L.s e) (L.t e) (L.n e) x).1 =
      (b / (a + b)) * M.edgeLength e := by
    rw [hframe.1, hframe.2.1, edgeChart]
    rw [hsub, M.edge_vector]
    simp [inner_smul_left, real_inner_self_eq_norm_sq, M.tangent_unit]
  have hcoord2 : (edgeChart (L.s e) (L.t e) (L.n e) x).2 = 0 := by
    rw [hframe.1, hframe.2.2.1, edgeChart]
    rw [hsub, M.edge_vector]
    simp [inner_smul_left, M.tangent_normal_orthogonal]
  change 0 < (L.chart e x).1 ∧ (L.chart e x).1 < L.ℓ e ∧
    |(L.chart e x).2| < L.slope * min (L.chart e x).1 (L.ℓ e - (L.chart e x).1)
  rw [SmoothingLayout.chart, hcoord1, hcoord2, hframe.2.2.2]
  constructor
  · exact mul_pos hqpos (M.edgeLength_pos e)
  constructor
  · have hmul := mul_lt_mul_of_pos_right hq_lt (M.edgeLength_pos e)
    simpa [one_mul] using hmul
  · simp only [abs_zero]
    exact mul_pos L.slope_pos (lt_min (mul_pos hqpos (M.edgeLength_pos e)) (by
      have hleft : 0 < 1 - b / (a + b) := by linarith
      calc
        0 < (1 - b / (a + b)) * M.edgeLength e := mul_pos hleft (M.edgeLength_pos e)
        _ = M.edgeLength e - (b / (a + b)) * M.edgeLength e := by ring))

/-- In an open region covered by finitely many closed mesh cells, a point in
one cell which is not interior to that cell also belongs to a distinct cell. -/
theorem MeshEdgeGeometry.exists_other_cell_or_interior
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (W : Set E2) (hWopen : IsOpen W)
    (hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i) {x : E2} (hx : x ∈ W) :
    ∃ i, x ∈ M.affine.mesh.triangles i ∧
      (x ∈ interior (M.affine.mesh.triangles i) ∨
        ∃ j, i ≠ j ∧ x ∈ M.affine.mesh.triangles j) := by
  classical
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hWsub hx)
  by_cases hi : x ∈ interior (M.affine.mesh.triangles i)
  · exact ⟨i, hxi, Or.inl hi⟩
  · let others : Set E2 := ⋃ j : {j : ι // j ≠ i}, M.affine.mesh.triangles j.1
    have hothersClosed : IsClosed others := by
      apply isClosed_iUnion_of_finite
      intro j
      exact M.isClosed_triangle j.1
    by_cases hxothers : x ∈ others
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hxothers
      exact ⟨i, hxi, Or.inr ⟨j.1, j.2.symm, hj⟩⟩
    · have hopen : IsOpen (W \ others) := hWopen.sdiff hothersClosed
      have hsubset : W \ others ⊆ M.affine.mesh.triangles i := by
        intro y hy
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hWsub hy.1)
        by_cases hji : j = i
        · simpa [hji] using hj
        · exact False.elim (hy.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩))
      have hint := interior_maximal hsubset hopen ⟨hx, hxothers⟩
      exact (hi hint).elim

/-- Conformity confines a point in two distinct triangles to a common
vertex or to the segment of two common vertices. -/
theorem MeshConformity.intersection_point_common_face
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    {M : MeshEdgeGeometry ι κ ε} (C : MeshConformity M)
    {i j : ι} (hij : i ≠ j) {x : E2}
    (hxi : x ∈ M.affine.mesh.triangles i)
    (hxj : x ∈ M.affine.mesh.triangles j) :
    (∃ v, v ∈ M.incidence.cells i ∩ M.incidence.cells j ∧
        x = M.incidence.position v) ∨
      ∃ a b, a ≠ b ∧ a ∈ M.incidence.cells i ∩ M.incidence.cells j ∧
        b ∈ M.incidence.cells i ∩ M.incidence.cells j ∧
        x ∈ segment ℝ (M.incidence.position a) (M.incidence.position b) := by
  classical
  let S : Finset κ := M.incidence.cells i ∩ M.incidence.cells j
  have hxHull : x ∈ convexHull ℝ (M.incidence.position '' (↑S : Set κ)) := by
    simpa [S] using C.conforming i j hij ⟨hxi, hxj⟩
  have hSle : S.card ≤ 2 := by
    by_contra hnot
    have hS3 : S.card = 3 := by
      have hle : S.card ≤ 3 := by
        calc
          S.card ≤ (M.incidence.cells i).card := Finset.card_le_card Finset.inter_subset_left
          _ = 3 := M.incidence.cells_card i
      omega
    have heqi : S = M.incidence.cells i := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      rw [hS3, M.incidence.cells_card]
    have heqj : S = M.incidence.cells j := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      rw [hS3, M.incidence.cells_card]
    apply hij
    apply C.cells_injective
    exact heqi.symm.trans heqj
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp hzero
    simp [hSempty] at hxHull
  · obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hone
    have himage : M.incidence.position '' (↑S : Set κ) =
        {M.incidence.position a} := by rw [hSa]; simp
    have hxeq : x = M.incidence.position a := by
      simpa [himage, convexHull_singleton] using hxHull
    have haS : a ∈ S := by rw [hSa]; simp
    left
    exact ⟨a, by simpa [S] using haS, hxeq⟩
  · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp htwo
    have hxseg : x ∈ segment ℝ (M.incidence.position a) (M.incidence.position b) := by
      simpa [hS, Set.image_insert_eq, convexHull_pair] using hxHull
    have haS : a ∈ S := by rw [hS]; simp [hab]
    have hbS : b ∈ S := by rw [hS]; simp [hab]
    right
    exact ⟨a, b, hab, by simpa [S] using haS, by simpa [S] using hbS, hxseg⟩

/-- Away from the edge rhombi and vertex centers of the mesh-built layout,
every point of the open covered region is interior to one mesh cell. -/
theorem MeshEdgeGeometry.interior_cell_away_from_layout_modifications
    {ι κ ε : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) [Fintype M.InteriorVertex]
    (C : MeshConformity M) (L : SmoothingLayout ε M.InteriorVertex)
    (hLs : ∀ e, L.s e = M.incidence.position (M.endpoints e).1 ∧
      L.t e = M.tangent e ∧ L.n e = M.normal e ∧ L.ℓ e = M.edgeLength e)
    (hLv : ∀ k, L.v k = M.incidence.position k.1)
    (W : Set E2) (hWopen : IsOpen W)
    (hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i)
    {x : E2} (hxW : x ∈ W)
    (hxE : ∀ e, x ∉ L.rhombus e) (hxV : ∀ k, x ≠ L.v k) :
    ∃ i, x ∈ interior (M.affine.mesh.triangles i) := by
  obtain ⟨i, hxi, hcase⟩ := M.exists_other_cell_or_interior W hWopen hWsub hxW
  rcases hcase with hi | ⟨j, hij, hxj⟩
  · exact ⟨i, hi⟩
  · rcases C.intersection_point_common_face hij hxi hxj with hvertex | hedge
    · obtain ⟨v, hv, hxv⟩ := hvertex
      have hxIntU : x ∈ interior (⋃ q, M.affine.mesh.triangles q) :=
        interior_maximal hWsub hWopen hxW
      have hvIntU : M.incidence.position v ∈ interior
          (⋃ q, M.affine.mesh.triangles q) := by simpa [hxv] using hxIntU
      have hv_i : v ∈ M.incidence.cells i := (Finset.mem_inter.mp hv).1
      let k : M.InteriorVertex := ⟨v, ⟨i, hv_i, hvIntU⟩⟩
      exact False.elim (hxV k (by rw [hLv k, hxv]))
    · obtain ⟨a, b, hab, ha, hb, hxseg⟩ := hedge
      let S : Finset κ := M.incidence.cells i ∩ M.incidence.cells j
      have hScard_le : S.card ≤ 2 := by
        by_contra hnot
        have hS3 : S.card = 3 := by
          have hle : S.card ≤ 3 := by
            calc
              S.card ≤ (M.incidence.cells i).card := Finset.card_le_card Finset.inter_subset_left
              _ = 3 := M.incidence.cells_card i
          omega
        have heqi : S = M.incidence.cells i := by
          apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          rw [hS3, M.incidence.cells_card]
        have heqj : S = M.incidence.cells j := by
          apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          rw [hS3, M.incidence.cells_card]
        exact hij (C.cells_injective (heqi.symm.trans heqj))
      have hScard_ge : 2 ≤ S.card := by
        have habsub : ({a, b} : Finset κ) ⊆ S := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ha
          · exact hb
        calc
          2 = ({a, b} : Finset κ).card := (Finset.card_pair hab).symm
          _ ≤ S.card := Finset.card_le_card habsub
      have hScard : S.card = 2 := Nat.le_antisymm hScard_le hScard_ge
      have hncard : Set.ncard (↑S : Set κ) = 2 := by simp [hScard]
      obtain ⟨e, he⟩ := M.edge_complete i j hij (by simpa [S] using hncard)
      have hxShared : x ∈ M.affine.mesh.triangles (M.incident e).1 ∩
          M.affine.mesh.triangles (M.incident e).2 := by
        rcases he with he | he
        · simpa [he] using (show x ∈ M.affine.mesh.triangles i ∧
            x ∈ M.affine.mesh.triangles j from ⟨hxi, hxj⟩)
        · simpa [he] using (show x ∈ M.affine.mesh.triangles j ∧
            x ∈ M.affine.mesh.triangles i from ⟨hxj, hxi⟩)
      rw [M.shared_edge e] at hxShared
      have hstart : x ≠ M.incidence.position (M.endpoints e).1 := by
        intro hxeq
        have hxIntU : x ∈ interior (⋃ q, M.affine.mesh.triangles q) :=
          interior_maximal hWsub hWopen hxW
        have hvIntU : M.incidence.position (M.endpoints e).1 ∈
            interior (⋃ q, M.affine.mesh.triangles q) := by simpa [hxeq] using hxIntU
        let k : M.InteriorVertex := ⟨(M.endpoints e).1,
          ⟨(M.incident e).1, (M.endpoints_in_first e).1, hvIntU⟩⟩
        exact hxV k (by rw [hLv k, hxeq])
      have hend : x ≠ M.incidence.position (M.endpoints e).2 := by
        intro hxeq
        have hxIntU : x ∈ interior (⋃ q, M.affine.mesh.triangles q) :=
          interior_maximal hWsub hWopen hxW
        have hvIntU : M.incidence.position (M.endpoints e).2 ∈
            interior (⋃ q, M.affine.mesh.triangles q) := by simpa [hxeq] using hxIntU
        let k : M.InteriorVertex := ⟨(M.endpoints e).2,
          ⟨(M.incident e).1, (M.endpoints_in_first e).2, hvIntU⟩⟩
        exact hxV k (by rw [hLv k, hxeq])
      exact False.elim (hxE e (M.segment_point_mem_layout_rhombus L e (hLs e)
        hxShared hstart hend))

/-- Expose every geometric and analytic side condition of `final_of_layout`
as data built from a conforming affine mesh. This is useful independently of
the final existence statement: callers can inspect the chosen edge frames,
vertex centers, common Jacobian bound, and the region where the original map
is smooth. -/
theorem MeshEdgeGeometry.exists_complete_layout_data
    {ι κ ε : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) [Fintype M.InteriorVertex]
    (C : MeshConformity M)
    (hvertices : ∀ v : κ, ∃ i, v ∈ M.incidence.cells i)
    (hcont : Continuous M.affine.map)
    (W : Set E2) (hWopen : IsOpen W)
    (hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i) :
    ∃ (L : SmoothingLayout ε M.InteriorVertex) (δ₁ Cφ : ℝ),
      L.φ = M.affine.map ∧ L.W = W ∧
      (∀ e, L.s e = M.incidence.position (M.endpoints e).1 ∧
        L.t e = M.tangent e ∧ L.n e = M.normal e ∧ L.ℓ e = M.edgeLength e) ∧
      (∀ k, L.v k = M.incidence.position k.1) ∧
      (∀ k k', k ≠ k' → Disjoint (ball (L.v k) (2 * L.ρ₀))
        (ball (L.v k') (2 * L.ρ₀))) ∧
      Nonempty (∀ k : M.InteriorVertex,
        VertexStar (M.IncidentTriangle k.1) (M.IncidentEdge k.1)) ∧
      0 < δ₁ ∧ 0 ≤ Cφ ∧
      (∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) →
        ContDiffAt ℝ 1 L.φ x) ∧
      (∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) →
        δ₁ ≤ jacobian2 L.φ x) ∧
      (∀ x ∈ L.W, ‖fderiv ℝ L.φ x‖ ≤ Cφ) ∧
      (∀ e, cross (L.ξ e) (L.a e) ≠ 0) ∧
      (∀ e, cross (L.ξ e) (L.b e) ≠ 0) ∧
      (∀ e (κ' : ℝ), 0 < κ' →
        cross (L.ξ e) (L.b e) ≠ -(κ' • cross (L.ξ e) (L.a e))) := by
  obtain ⟨r, hr, hinj⟩ := M.exists_uniform_vertex_radius_of_vertex_coverage hvertices
  obtain ⟨L, hLφ, hLW, hLs, hLv, hLξ, hLa, hLb, hballs⟩ :=
    M.exists_smoothing_layout C hr hinj hcont W hWopen hWsub
  let stars := M.interiorVertexStars C hr hinj
  obtain ⟨δ₁, hδ₁, hδcell⟩ := M.affine.exists_uniform_jacobian
  obtain ⟨Cφ, hCφ, hCcell⟩ := M.affine.exists_uniform_derivative_bound_on_union
  obtain ⟨hnp, hnm, hnf⟩ := M.edge_side_hypotheses_of_conformity C
  refine ⟨L, δ₁, Cφ, hLφ, hLW, hLs, hLv, hballs, ⟨stars⟩, hδ₁, hCφ,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxE hxV
    have hxW : x ∈ W := by simpa [hLW] using hx
    obtain ⟨i, hi⟩ := M.interior_cell_away_from_layout_modifications
      C L hLs hLv W hWopen hWsub hxW hxE hxV
    rw [hLφ]
    exact M.affine.contDiffAt_of_mem_interior hi
  · intro x hx hxE hxV
    have hxW : x ∈ W := by simpa [hLW] using hx
    obtain ⟨i, hi⟩ := M.interior_cell_away_from_layout_modifications
      C L hLs hLv W hWopen hWsub hxW hxE hxV
    rw [hLφ, M.affine.jacobian2_eq_linearPart_of_mem_interior hi]
    exact hδcell i
  · intro x hx
    have hxW : x ∈ W := by simpa [hLW] using hx
    rw [hLφ]
    exact hCcell x (hWsub hxW)
  · intro e
    simpa [hLξ, hLa] using hnp e
  · intro e
    simpa [hLξ, hLb] using hnm e
  · intro e κ' hκ'
    simpa [hLξ, hLa, hLb] using hnf e κ' hκ'

/-- Apply `final_of_layout` directly to the complete layout data extracted
from a conforming mesh. -/
theorem MeshEdgeGeometry.final_of_complete_layout_data
    {ι κ ε : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) [Fintype M.InteriorVertex]
    (C : MeshConformity M)
    (hvertices : ∀ v : κ, ∃ i, v ∈ M.incidence.cells i)
    (hcont : Continuous M.affine.map)
    (W : Set E2) (hWopen : IsOpen W)
    (hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i)
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hKW : toSp2 ⁻¹' closure Ω ⊆ W) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpt : p < ⊤)
    {u : W1p 2 3 p Ω}
    (hu : ∀ x ∈ Ω, u.toFun x = toModel M.affine.map x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨L, δ₁, Cφ, hLφ, hLW, hLs, hLv, hballs, _, hδ₁, hCφ,
      hφs, hφj, hφg, hnp, hnm, hnf⟩ :=
    M.exists_complete_layout_data C hvertices hcont W hWopen hWsub
  have huL : ∀ x ∈ Ω, u.toFun x = toModel L.φ x := by
    intro x hx
    rw [hLφ]
    exact hu x hx
  exact final_of_layout L hballs hφs hδ₁ hφj hCφ hφg hnp hnm hnf
    hΩ hΩb (by simpa [hLW] using hKW) hp1 hpt huL

theorem MeshEdgeGeometry.final_of_conforming_mesh_of_interior_cell_cover
    {ι κ ε : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) [Fintype M.InteriorVertex]
    (C : MeshConformity M)
    (hvertices : ∀ v : κ, ∃ i, v ∈ M.incidence.cells i)
    (hcont : Continuous M.affine.map) (W : Set E2) (hWopen : IsOpen W)
    (hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i)
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hKW : toSp2 ⁻¹' closure Ω ⊆ W) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpt : p < ⊤)
    {u : W1p 2 3 p Ω}
    (hu : ∀ x ∈ Ω, u.toFun x = toModel M.affine.map x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨r, hr, hinj⟩ := M.exists_uniform_vertex_radius_of_vertex_coverage hvertices
  obtain ⟨δ₁, hδ₁, hδcell⟩ := M.affine.exists_uniform_jacobian
  obtain ⟨Cφ, hCφ, hCcell⟩ := M.affine.exists_uniform_derivative_bound_on_union
  have hφg : ∀ L : SmoothingLayout ε M.InteriorVertex,
      L.φ = M.affine.map → L.W = W →
      ∀ x ∈ L.W, ‖fderiv ℝ L.φ x‖ ≤ Cφ := by
    intro L hLφ hLW x hx
    have hxW : x ∈ W := by simpa [hLW] using hx
    rw [hLφ]
    exact hCcell x (hWsub hxW)
  exact M.final_of_conforming_mesh C hr hinj hcont W hWopen hWsub hδ₁
    (Cφ := Cφ) hCφ
    (by
      intro L hLφ hLW hLs hLv x hx hxE hxV
      have hxW : x ∈ W := by simpa [hLW] using hx
      obtain ⟨i, hi⟩ := M.interior_cell_away_from_layout_modifications
        C L hLs hLv W hWopen hWsub hxW hxE hxV
      rw [hLφ]
      exact M.affine.contDiffAt_of_mem_interior hi)
    (by
      intro L hLφ hLW hLs hLv x hx hxE hxV
      have hxW : x ∈ W := by simpa [hLW] using hx
      obtain ⟨i, hi⟩ := M.interior_cell_away_from_layout_modifications
        C L hLs hLv W hWopen hWsub hxW hxE hxV
      rw [hLφ, M.affine.jacobian2_eq_linearPart_of_mem_interior hi]
      exact hδcell i)
    hφg hΩ hΩb hKW hp1 hpt hu

/-- Article-level final approximation conclusion for a conforming refined
mesh whenever the domain closure lies in the interior of the mesh union.
The working region is chosen canonically as that interior; the smoothing
layout, its vertex stars, disjoint edge rhombi, side estimates, and all
analytic hypotheses are discharged by the preceding mesh lemmas. -/
theorem MeshEdgeGeometry.final_of_domain_inside_mesh_interior
    {ι κ ε : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) [Fintype M.InteriorVertex]
    (C : MeshConformity M)
    (hvertices : ∀ v : κ, ∃ i, v ∈ M.incidence.cells i)
    (hcont : Continuous M.affine.map)
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hclosure : toSp2.symm '' closure Ω ⊆
      interior (⋃ i, M.affine.mesh.triangles i))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p < ⊤)
    {u : W1p 2 3 p Ω}
    (hu : ∀ x ∈ Ω, u.toFun x = toModel M.affine.map x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  let W : Set E2 := interior (⋃ i, M.affine.mesh.triangles i)
  have hWopen : IsOpen W := isOpen_interior
  have hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i := interior_subset
  have hKW : toSp2 ⁻¹' closure Ω ⊆ W := by
    rintro x hx
    exact hclosure ⟨toSp2 x, hx, by simp⟩
  exact M.final_of_complete_layout_data C hvertices hcont
    W hWopen hWsub hΩ hΩb hKW hp1 hpt hu

/-- Transfer the approximation conclusion from an adapted conforming mesh
back to the original article map, provided refinement preserves that map on
the domain closure. This isolates the remaining refinement task from the
layout and analytic assembly. -/
theorem ArticleConformingMesh.final_of_refined_mesh
    {n m : ℕ} {ι κ ε : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    [DecidableEq κ] [Fintype ε]
    {Ω : Set (Sp 2)} (M₀ : ArticleConformingMesh n m Ω)
    (R : MeshEdgeGeometry ι κ ε) [Fintype R.InteriorVertex]
    (C : MeshConformity R)
    (hvertices : ∀ v : κ, ∃ i, v ∈ R.incidence.cells i)
    (hcont : Continuous R.affine.map)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hclosure : toSp2.symm '' closure Ω ⊆
      interior (⋃ i, R.affine.mesh.triangles i))
    (hrefines : ∀ x ∈ toSp2.symm '' closure Ω, R.affine.map x = M₀.φ x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p < ⊤)
    {u : W1p 2 3 p Ω}
    (hu : ∀ x ∈ Ω, u.toFun x = toModel M₀.φ x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  apply R.final_of_domain_inside_mesh_interior C hvertices hcont
    hΩ hΩb hclosure hp1 hpt ?_
  intro x hx
  change u.toFun x = toTgt3 (R.affine.map (toSp2.symm x))
  have hmatch : R.affine.map (toSp2.symm x) = M₀.φ (toSp2.symm x) :=
    hrefines (toSp2.symm x) ⟨x, subset_closure hx, rfl⟩
  rw [hmatch]
  simpa [toModel] using hu x hx

end

end BenBelgacemBennequin
