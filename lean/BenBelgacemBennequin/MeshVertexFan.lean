import BenBelgacemBennequin.MeshVertexStar
import BenBelgacemBennequin.PlaneConeGeometry

/-!
# The fan of a conforming mesh at an interior vertex

For a conforming finite triangular mesh (distinct vertex positions, distinct
cells, non-degenerate triangles, two closed triangles meeting in the convex
hull of their common vertices, one label per interior edge), the geometric
fan conditions of `MeshVertexFanGeometry` hold at every vertex whose position
is surrounded by the mesh.
-/

namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

/-- Conformity hypotheses on a finite mesh. -/
structure MeshConformity {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) : Prop where
  position_injective : Function.Injective M.incidence.position
  cells_injective : Function.Injective M.incidence.cells
  nondegenerate : ∀ i a b c, a ∈ M.incidence.cells i → b ∈ M.incidence.cells i →
    c ∈ M.incidence.cells i → a ≠ b → a ≠ c → b ≠ c →
    det2 (M.incidence.position b - M.incidence.position a)
      (M.incidence.position c - M.incidence.position a) ≠ 0
  conforming : ∀ i j, i ≠ j →
    M.affine.mesh.triangles i ∩ M.affine.mesh.triangles j ⊆
      convexHull ℝ (M.incidence.position '' (↑(M.incidence.cells i) ∩ ↑(M.incidence.cells j)))
  edge_label_unique : ∀ e e',
    ({(M.endpoints e).1, (M.endpoints e).2} : Set κ) =
      {(M.endpoints e').1, (M.endpoints e').2} → e = e'

theorem posCone_comm (u w : E2) : posCone u w = posCone w u := by
  ext x
  constructor <;> rintro ⟨α, β, hα, hβ, rfl⟩ <;> exact ⟨β, α, hβ, hα, add_comm _ _⟩

theorem det2_smul_left (a : ℝ) (u w : E2) : det2 (a • u) w = a * det2 u w := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

theorem det2_smul_right (a : ℝ) (u w : E2) : det2 u (a • w) = a * det2 u w := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

theorem det2_self (u : E2) : det2 u u = 0 := by simp only [det2]; ring

theorem det2_add_right (u w z : E2) : det2 u (w + z) = det2 u w + det2 u z := by
  simp only [det2, PiLp.add_apply]; ring

theorem det2_sub_right (u w z : E2) : det2 u (w - z) = det2 u w - det2 u z := by
  simp only [det2, PiLp.sub_apply]; ring

theorem det2_swap (u w : E2) : det2 w u = -det2 u w := by simp only [det2]; ring

variable {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]

namespace MeshEdgeGeometry

variable (M : MeshEdgeGeometry ι κ ε)

theorem vertexTriangleCone_eq_posCone (v : κ) (i : ι) (hv : v ∈ M.incidence.cells i) :
    M.vertexTriangleCone v i hv =
      posCone (M.incidence.position (M.otherVertices v i hv).1 - M.incidence.position v)
        (M.incidence.position (M.otherVertices v i hv).2 - M.incidence.position v) := rfl

theorem cells_eq_three (v : κ) (i : ι) (hv : v ∈ M.incidence.cells i) {x : κ}
    (hx : x ∈ M.incidence.cells i) :
    x = v ∨ x = (M.otherVertices v i hv).1 ∨ x = (M.otherVertices v i hv).2 := by
  have h := (M.otherVertices_spec v i hv).2.2.2
  have : x ∈ (↑(M.incidence.cells i) : Set κ) := hx
  rw [h] at this
  simpa using this

theorem other_mem_cells₁ (v : κ) (i : ι) (hv : v ∈ M.incidence.cells i) :
    (M.otherVertices v i hv).1 ∈ M.incidence.cells i := by
  have h := (M.otherVertices_spec v i hv).2.2.2
  change _ ∈ (↑(M.incidence.cells i) : Set κ)
  rw [h]; simp

theorem other_mem_cells₂ (v : κ) (i : ι) (hv : v ∈ M.incidence.cells i) :
    (M.otherVertices v i hv).2 ∈ M.incidence.cells i := by
  have h := (M.otherVertices_spec v i hv).2.2.2
  change _ ∈ (↑(M.incidence.cells i) : Set κ)
  rw [h]; simp

theorem triangle_eq_hull_three (v : κ) (i : ι) (hv : v ∈ M.incidence.cells i) :
    M.affine.mesh.triangles i =
      convexHull ℝ {M.incidence.position v,
        M.incidence.position (M.otherVertices v i hv).1,
        M.incidence.position (M.otherVertices v i hv).2} := by
  rw [M.triangle_eq_hull i, (M.otherVertices_spec v i hv).2.2.2]
  simp [Set.image_insert_eq, Set.image_singleton]

theorem isClosed_triangle (i : ι) : IsClosed (M.affine.mesh.triangles i) := by
  rw [M.triangle_eq_hull i]
  exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((Finset.finite_toSet _).image _)).isClosed

/-- A point of an incident triangle, seen from the vertex, lies in its cone. -/
theorem sub_mem_vertexTriangleCone (v : κ) (i : ι) (hv : v ∈ M.incidence.cells i)
    {z : E2} (hz : z ∈ M.affine.mesh.triangles i) :
    z - M.incidence.position v ∈ M.vertexTriangleCone v i hv := by
  rw [M.triangle_eq_hull_three v i hv, convexHull_insert (𝕜 := ℝ) (by simp), convexHull_pair] at hz
  obtain ⟨a, ha, q, hq, hz⟩ := mem_convexJoin.mp hz
  rw [mem_singleton_iff] at ha
  subst ha
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hq
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  refine ⟨β * c, β * d, mul_nonneg hβ hc, mul_nonneg hβ hd, ?_⟩
  have hα' : α = 1 - β := by linarith
  have hc' : c = 1 - d := by linarith
  subst hα' hc'
  simp only [smul_sub, sub_smul, smul_add, smul_smul, one_smul]
  module

end MeshEdgeGeometry

namespace MeshConformity

variable {M : MeshEdgeGeometry ι κ ε} (C : MeshConformity M)
include C

/-- A vertex of a non-degenerate triangle lying in the hull of a subset of
its vertices belongs to that subset. -/
theorem mem_of_mem_hull {k : ι} {a b c : κ} (ha : a ∈ M.incidence.cells k)
    (hb : b ∈ M.incidence.cells k) (hc : c ∈ M.incidence.cells k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {S : Set κ} (hS : S ⊆ ↑(M.incidence.cells k))
    (hmem : M.incidence.position a ∈ convexHull ℝ (M.incidence.position '' S)) : a ∈ S := by
  classical
  by_contra haS
  have hcells : ∀ x ∈ M.incidence.cells k, x = a ∨ x = b ∨ x = c := by
    have hsub : ({a, b, c} : Finset κ) ⊆ M.incidence.cells k := by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c} : Finset κ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_pair hbc]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, M.incidence.cells_card k])
    intro x hx; rw [← heq] at hx; simpa using hx
  have hSbc : M.incidence.position '' S ⊆ {M.incidence.position b, M.incidence.position c} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcells x (hS hx) with rfl | rfl | rfl
    · exact absurd hx haS
    · simp
    · simp
  have hseg := convexHull_mono hSbc hmem
  rw [convexHull_pair] at hseg
  obtain ⟨x, y, hx, hy, hxy, hpos⟩ := hseg
  have hd := C.nondegenerate k a b c ha hb hc hab hac hbc
  apply hd
  rw [← hpos]
  have hx' : x = 1 - y := by linarith
  subst hx'
  simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A vertex lies in a closed triangle only if it is one of its vertices. -/
theorem mem_cells_of_mem_triangle {v : κ} {i₀ : ι} (hv₀ : v ∈ M.incidence.cells i₀) {j : ι}
    (hj : M.incidence.position v ∈ M.affine.mesh.triangles j) : v ∈ M.incidence.cells j := by
  by_cases hij : i₀ = j
  · exact hij ▸ hv₀
  have hv₀' : M.incidence.position v ∈ M.affine.mesh.triangles i₀ := by
    rw [M.triangle_eq_hull i₀]; exact subset_convexHull ℝ _ ⟨v, hv₀, rfl⟩
  have hmem := C.conforming i₀ j hij ⟨hv₀', hj⟩
  have spec := M.otherVertices_spec v i₀ hv₀
  have := C.mem_of_mem_hull hv₀ (M.other_mem_cells₁ v i₀ hv₀) (M.other_mem_cells₂ v i₀ hv₀)
    spec.1.symm spec.2.1.symm spec.2.2.1 inter_subset_left hmem
  exact this.2


omit C in
/-- The three labels of a cell. -/
theorem cells_cases {k : ι} {a b c : κ} (ha : a ∈ M.incidence.cells k)
    (hb : b ∈ M.incidence.cells k) (hc : c ∈ M.incidence.cells k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x ∈ M.incidence.cells k, x = a ∨ x = b ∨ x = c := by
  classical
  have hsub : ({a, b, c} : Finset κ) ⊆ M.incidence.cells k := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset κ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, M.incidence.cells_card k])
  intro x hx; rw [← heq] at hx; simpa using hx

omit C in
/-- The cone of an incident triangle, written with a chosen second vertex. -/
theorem cone_eq_of_mem {v : κ} {i : ι} (hv : v ∈ M.incidence.cells i) {w : κ}
    (hw : w ∈ M.incidence.cells i) (hwv : w ≠ v) :
    ∃ u, u ∈ M.incidence.cells i ∧ u ≠ v ∧ u ≠ w ∧
      M.vertexTriangleCone v i hv =
        posCone (M.incidence.position w - M.incidence.position v)
          (M.incidence.position u - M.incidence.position v) := by
  have spec := M.otherVertices_spec v i hv
  rcases M.cells_eq_three v i hv hw with h | h | h
  · exact absurd h hwv
  · refine ⟨(M.otherVertices v i hv).2, M.other_mem_cells₂ v i hv, spec.2.1, ?_, ?_⟩
    · rw [h]; exact spec.2.2.1.symm
    · rw [M.vertexTriangleCone_eq_posCone, h]
  · refine ⟨(M.otherVertices v i hv).1, M.other_mem_cells₁ v i hv, spec.1, ?_, ?_⟩
    · rw [h]; exact spec.2.2.1
    · rw [M.vertexTriangleCone_eq_posCone, h, posCone_comm]

theorem cone_closed {v : κ} (j : M.IncidentTriangle v) :
    IsClosed (M.vertexTriangleCone v j.1 j.2) := by
  have spec := M.otherVertices_spec v j.1 j.2
  rw [M.vertexTriangleCone_eq_posCone]
  exact isClosed_posCone (C.nondegenerate j.1 v _ _ j.2 (M.other_mem_cells₁ v j.1 j.2)
    (M.other_mem_cells₂ v j.1 j.2) spec.1.symm spec.2.1.symm spec.2.2.1)

/-- Every direction lies in the cone of some incident triangle, when the
vertex is surrounded by the mesh. -/
theorem cone_cover {v : κ} {i₀ : ι} (hv₀ : v ∈ M.incidence.cells i₀) {r : ℝ} (hr : 0 < r)
    (hball : ball (M.incidence.position v) r ⊆ ⋃ i, M.affine.mesh.triangles i) (x : E2) :
    ∃ j : M.IncidentTriangle v, x ∈ M.vertexTriangleCone v j.1 j.2 := by
  classical
  set B : Set E2 := ⋃ j : ι, ⋃ (_ : v ∉ M.incidence.cells j), M.affine.mesh.triangles j
  have hB : IsClosed B :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => M.isClosed_triangle j
  have hvB : M.incidence.position v ∈ Bᶜ := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hnot, hj⟩ := mem_iUnion.mp hj
    exact hnot (C.mem_cells_of_mem_triangle hv₀ hj)
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp hB.isOpen_compl _ hvB
  set ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  set s := ρ / (2 * (‖x‖ + 1))
  have hs : 0 < s := div_pos hρ (by positivity)
  have hsx : ‖s • x‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    have h1 : s * ‖x‖ ≤ s * (‖x‖ + 1) := by nlinarith [norm_nonneg x]
    have h2 : s * (‖x‖ + 1) = ρ / 2 := by
      simp only [s]; field_simp
    linarith
  set y := M.incidence.position v + s • x
  have hy : y ∈ ball (M.incidence.position v) ρ := by
    rw [mem_ball, dist_eq_norm]; simpa [y] using hsx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hball (ball_subset_ball (min_le_left _ _) hy))
  have hvj : v ∈ M.incidence.cells j := by
    by_contra hnot
    exact hball' (ball_subset_ball (min_le_right _ _) hy)
      (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hnot, hj⟩⟩)
  refine ⟨⟨j, hvj⟩, ?_⟩
  have hsx' : s • x ∈ M.vertexTriangleCone v j hvj := by
    have := M.sub_mem_vertexTriangleCone v j hvj hj
    simpa [y] using this
  have := M.smul_mem_vertexTriangleCone v j hvj hsx' (inv_pos.mpr hs).le
  rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this

omit C in
/-- Description of an incident edge from the vertex: its other endpoint. -/
theorem incidentEdge_vector {v : κ} (e : M.IncidentEdge v) :
    ∃ w, w ≠ v ∧ ((M.endpoints e.1) = (v, w) ∨ (M.endpoints e.1) = (w, v)) ∧
      M.incidence.position w - M.incidence.position v =
        M.edgeLength e.1 • M.vertexEdgeTangent v e := by
  classical
  obtain ⟨e, he⟩ := e
  have hd := M.endpoints_distinct e
  have hvec := M.edge_vector e
  by_cases h : v = (M.endpoints e).1
  · refine ⟨(M.endpoints e).2, fun h' => hd (h.symm.trans h'.symm), Or.inl (Prod.ext h.symm rfl), ?_⟩
    simp only [MeshEdgeGeometry.vertexEdgeTangent, h, if_true]
    rw [← hvec]
  · have h2 : v = (M.endpoints e).2 := he.resolve_left h
    refine ⟨(M.endpoints e).1, fun h' => h h'.symm, Or.inr (Prod.ext rfl h2.symm), ?_⟩
    simp only [MeshEdgeGeometry.vertexEdgeTangent, h, if_false]
    rw [smul_neg, ← hvec, h2, neg_sub]

omit C in
theorem endpoints_mem_cells {v w : κ} (e : ε)
    (hwe : (M.endpoints e) = (v, w) ∨ (M.endpoints e) = (w, v)) :
    (v ∈ M.incidence.cells (M.incident e).1 ∧ w ∈ M.incidence.cells (M.incident e).1) ∧
    (v ∈ M.incidence.cells (M.incident e).2 ∧ w ∈ M.incidence.cells (M.incident e).2) := by
  have h1 := M.endpoints_in_first e
  have h2 := M.endpoints_in_second e
  rcases hwe with h | h <;> rw [h] at h1 h2
  · exact ⟨h1, h2⟩
  · exact ⟨⟨h1.2, h1.1⟩, ⟨h2.2, h2.1⟩⟩

omit C in
theorem norm_tangent_smul {v : κ} (e : M.IncidentEdge v) (c : ℝ) (hc : 0 ≤ c) :
    ‖c • M.vertexEdgeTangent v e‖ = c := by
  rw [norm_smul, M.vertexEdgeTangent_unit, mul_one, Real.norm_of_nonneg hc]

/-- Two incident edges in the same direction cannot have different lengths. -/
theorem false_of_same_direction {v : κ} (e e' : M.IncidentEdge v)
    (ht : M.vertexEdgeTangent v e = M.vertexEdgeTangent v e')
    (hlt : M.edgeLength e'.1 < M.edgeLength e.1) : False := by
  obtain ⟨w, hwv, hwe, hw⟩ := incidentEdge_vector e
  obtain ⟨w', hwv', hwe', hw'⟩ := incidentEdge_vector e'
  set T := M.vertexEdgeTangent v e
  set ℓ := M.edgeLength e.1
  set ℓ' := M.edgeLength e'.1
  have hℓ : 0 < ℓ := M.edgeLength_pos _
  have hℓ' : 0 < ℓ' := M.edgeLength_pos _
  rw [← ht] at hw'
  set i := (M.incident e.1).1
  set k := (M.incident e'.1).1
  obtain ⟨⟨hvi, hwi⟩, -⟩ := endpoints_mem_cells e.1 hwe
  obtain ⟨⟨hvk, hwk⟩, -⟩ := endpoints_mem_cells e'.1 hwe'
  have hwi_tri : M.incidence.position w' ∈ M.affine.mesh.triangles i := by
    have hconv : Convex ℝ (M.affine.mesh.triangles i) := by
      rw [M.triangle_eq_hull i]; exact convex_convexHull ℝ _
    have hpv : M.incidence.position v ∈ M.affine.mesh.triangles i := by
      rw [M.triangle_eq_hull i]; exact subset_convexHull ℝ _ ⟨v, hvi, rfl⟩
    have hpw : M.incidence.position w ∈ M.affine.mesh.triangles i := by
      rw [M.triangle_eq_hull i]; exact subset_convexHull ℝ _ ⟨w, hwi, rfl⟩
    have hmem := hconv.add_smul_sub_mem hpv hpw
      (t := ℓ' / ℓ) ⟨div_nonneg hℓ'.le hℓ.le, (div_le_one hℓ).mpr hlt.le⟩
    have heq : M.incidence.position v + (ℓ' / ℓ) •
        (M.incidence.position w - M.incidence.position v) = M.incidence.position w' := by
      rw [hw, smul_smul, div_mul_cancel₀ _ hℓ.ne', ← hw']; abel
    rwa [heq] at hmem
  have hw'i : w' ∈ M.incidence.cells i := by
    by_cases hik : i = k
    · rw [hik]; exact hwk
    have hmem := C.conforming i k hik ⟨hwi_tri, by
      rw [M.triangle_eq_hull k]; exact subset_convexHull ℝ _ ⟨w', hwk, rfl⟩⟩
    obtain ⟨u', hu'k, hu'v, hu'w, -⟩ := cone_eq_of_mem hvk hwk hwv'
    exact (C.mem_of_mem_hull hwk hvk hu'k hwv' (Ne.symm hu'w) (Ne.symm hu'v)
      inter_subset_right hmem).1
  have hww' : w ≠ w' := by
    intro h
    have : ℓ = ℓ' := by
      have h1 := congrArg norm hw
      have h2 := congrArg norm hw'
      rw [h] at h1
      rw [norm_tangent_smul e ℓ hℓ.le] at h1
      rw [h1] at h2
      rwa [norm_tangent_smul e ℓ' hℓ'.le] at h2
    linarith
  apply C.nondegenerate i v w w' hvi hwi hw'i hwv.symm hwv'.symm hww'
  rw [hw, hw', det2_smul_left, det2_smul_right, det2_self]; ring

omit C in
theorem endpoints_set {v w : κ} (e : ε)
    (hwe : (M.endpoints e) = (v, w) ∨ (M.endpoints e) = (w, v)) :
    ({(M.endpoints e).1, (M.endpoints e).2} : Set κ) = {v, w} := by
  rcases hwe with h | h <;> rw [h]
  exact Set.pair_comm _ _

theorem distinct_directions {v : κ} (e e' : M.IncidentEdge v) (hne : e ≠ e') :
    M.vertexEdgeTangent v e ≠ M.vertexEdgeTangent v e' := by
  intro ht
  rcases lt_trichotomy (M.edgeLength e'.1) (M.edgeLength e.1) with h | h | h
  · exact C.false_of_same_direction e e' ht h
  · apply hne
    obtain ⟨w, hwv, hwe, hw⟩ := incidentEdge_vector e
    obtain ⟨w', hwv', hwe', hw'⟩ := incidentEdge_vector e'
    have hpos : M.incidence.position w = M.incidence.position w' := by
      have : M.incidence.position w - M.incidence.position v =
          M.incidence.position w' - M.incidence.position v := by rw [hw, hw', ht, h]
      simpa using this
    have hww := C.position_injective hpos
    apply Subtype.ext
    apply C.edge_label_unique
    rw [endpoints_set e.1 hwe, endpoints_set e'.1 hwe', hww]
  · exact C.false_of_same_direction e' e ht.symm h

/-- Every other vertex of an incident triangle is the far end of an interior
edge from the vertex, provided the vertex is surrounded by the mesh. -/
theorem exists_edge_of_other {v : κ} {i₀ : ι} (hv₀ : v ∈ M.incidence.cells i₀) {r : ℝ}
    (hr : 0 < r) (hball : ball (M.incidence.position v) r ⊆ ⋃ i, M.affine.mesh.triangles i)
    {i : ι} (hvi : v ∈ M.incidence.cells i) {w : κ} (hwi : w ∈ M.incidence.cells i)
    (hwv : w ≠ v) :
    ∃ e : M.IncidentEdge v, M.incidence.position w - M.incidence.position v =
      M.edgeLength e.1 • M.vertexEdgeTangent v e := by
  classical
  obtain ⟨u, hui, huv, huw, hcone⟩ := cone_eq_of_mem hvi hwi hwv
  set d := M.incidence.position w - M.incidence.position v
  set g := M.incidence.position u - M.incidence.position v
  have hD : det2 d g ≠ 0 := C.nondegenerate i v w u hvi hwi hui hwv.symm huv.symm (Ne.symm huw)
  -- step A: `d` lies in the cone of another incident triangle
  set K : Set E2 := ⋃ k : M.IncidentTriangle v, ⋃ (_ : k.1 ≠ i), M.vertexTriangleCone v k.1 k.2
  have hK : IsClosed K :=
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => C.cone_closed k
  set f : ℕ → E2 := fun m => d - (1 / ((m : ℝ) + 1)) • g
  have hf : Filter.Tendsto f Filter.atTop (nhds d) := by
    have h0 : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h0.smul_const g
    simpa [f] using (tendsto_const_nhds (x := d)).sub this
  have hfK : ∀ m, f m ∈ K := by
    intro m
    obtain ⟨k, hk⟩ := C.cone_cover hv₀ hr hball (f m)
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨?_, hk⟩⟩
    intro hki
    have hk' : f m ∈ M.vertexTriangleCone v i hvi := by
      have : k = ⟨i, hvi⟩ := Subtype.ext hki
      subst this; exact hk
    rw [hcone] at hk'
    obtain ⟨α, β, hα, hβ, heq⟩ := hk'
    have h1 := congrArg (det2 d) heq
    simp only [f, det2_sub_right, det2_add_right, det2_smul_right, det2_self] at h1
    have hc : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have : β = -(1 / ((m : ℝ) + 1)) := by
      apply mul_right_cancel₀ hD; linarith
    linarith
  have hdK : d ∈ K := hK.mem_of_tendsto hf (Filter.Eventually.of_forall hfK)
  obtain ⟨k, hk⟩ := mem_iUnion.mp hdK
  obtain ⟨hki, hdk⟩ := mem_iUnion.mp hk
  -- step B: points of the open side `v + s d` are common to both triangles
  obtain ⟨ρ, hρ, hloc⟩ := M.vertexTriangleCone_local_cell v k.1 k.2 hdk
  set s := min (ρ / 2) (1 / 2)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hsk := hloc s hs (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hsi : M.incidence.position v + s • d ∈ M.affine.mesh.triangles i := by
    have hconv : Convex ℝ (M.affine.mesh.triangles i) := by
      rw [M.triangle_eq_hull i]; exact convex_convexHull ℝ _
    have hpv : M.incidence.position v ∈ M.affine.mesh.triangles i := by
      rw [M.triangle_eq_hull i]; exact subset_convexHull ℝ _ ⟨v, hvi, rfl⟩
    have hpw : M.incidence.position w ∈ M.affine.mesh.triangles i := by
      rw [M.triangle_eq_hull i]; exact subset_convexHull ℝ _ ⟨w, hwi, rfl⟩
    exact hconv.add_smul_sub_mem hpv hpw ⟨hs.le, (min_le_right _ _).trans (by norm_num)⟩
  have hhull := C.conforming i k.1 (Ne.symm hki) ⟨hsi, hsk⟩
  have hcases := cells_cases hvi hwi hui hwv.symm huv.symm (Ne.symm huw)
  -- step C: `w` is a common vertex
  have hwk : w ∈ M.incidence.cells k.1 := by
    by_contra hwk
    have hsub : M.incidence.position '' (↑(M.incidence.cells i) ∩ ↑(M.incidence.cells k.1)) ⊆
        {M.incidence.position v, M.incidence.position u} := by
      rintro _ ⟨x, ⟨hxi, hxk⟩, rfl⟩
      rcases hcases x hxi with rfl | rfl | rfl
      · simp
      · exact absurd hxk hwk
      · simp
    have hseg := convexHull_mono hsub hhull
    rw [convexHull_pair] at hseg
    obtain ⟨a, b, ha, hb, hab, hE⟩ := hseg
    have h1 : a • M.incidence.position v + b • M.incidence.position u -
        M.incidence.position v = b • g := by
      rw [show a = 1 - b by linarith]; simp only [g]; module
    have h2 : det2 (a • M.incidence.position v + b • M.incidence.position u -
        M.incidence.position v) g = det2 (M.incidence.position v + s • d -
        M.incidence.position v) g := by rw [hE]
    rw [h1, add_sub_cancel_left, det2_smul_left, det2_smul_left, det2_self] at h2
    exact hD (by
      have : s * det2 d g = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hs.ne')
  -- step D: `u` is not
  have huk : u ∉ M.incidence.cells k.1 := by
    intro huk
    apply hki
    apply C.cells_injective
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases hcases x hx with rfl | rfl | rfl
      · exact k.2
      · exact hwk
      · exact huk
    · rw [M.incidence.cells_card, M.incidence.cells_card]
  have hcommon : (↑(M.incidence.cells i) ∩ ↑(M.incidence.cells k.1) : Set κ) = {v, w} := by
    ext x
    simp only [mem_inter_iff, Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxi, hxk⟩
      rcases hcases x hxi with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hxk huk
    · rintro (rfl | rfl)
      · exact ⟨hvi, k.2⟩
      · exact ⟨hwi, hwk⟩
  have hncard : Set.ncard (↑(M.incidence.cells i) ∩ ↑(M.incidence.cells k.1) : Set κ) = 2 := by
    rw [hcommon]; exact Set.ncard_pair hwv.symm
  obtain ⟨e, he⟩ := M.edge_complete i k.1 (Ne.symm hki) hncard
  -- the endpoints of `e` are `v` and `w`
  have hends : ∀ x, x = (M.endpoints e).1 ∨ x = (M.endpoints e).2 → x = v ∨ x = w := by
    intro x hx
    have hxi : x ∈ M.incidence.cells i ∧ x ∈ M.incidence.cells k.1 := by
      have h1 := M.endpoints_in_first e
      have h2 := M.endpoints_in_second e
      rcases he with h | h <;> rw [h] at h1 h2 <;> rcases hx with rfl | rfl
      exacts [⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩, ⟨h2.1, h1.1⟩, ⟨h2.2, h1.2⟩]
    have : x ∈ (↑(M.incidence.cells i) ∩ ↑(M.incidence.cells k.1) : Set κ) := hxi
    rw [hcommon] at this
    simpa using this
  have hd := M.endpoints_distinct e
  have hvend : v = (M.endpoints e).1 ∨ v = (M.endpoints e).2 := by
    rcases hends _ (Or.inl rfl) with h1 | h1
    · exact Or.inl h1.symm
    · rcases hends _ (Or.inr rfl) with h2 | h2
      · exact Or.inr h2.symm
      · exact absurd (h1.trans h2.symm) hd
  refine ⟨⟨e, hvend⟩, ?_⟩
  obtain ⟨w₀, hw₀v, hw₀e, hvec₀⟩ := incidentEdge_vector (M := M) ⟨e, hvend⟩
  have hw₀ : w₀ = w := by
    have hw₀' : w₀ = v ∨ w₀ = w := by
      rcases hw₀e with h | h
      · exact hends _ (Or.inr (by rw [h]))
      · exact hends _ (Or.inl (by rw [h]))
    exact hw₀'.resolve_left hw₀v
  rw [hw₀] at hvec₀; exact hvec₀

/-- Thin sectors next to an incident edge lie in an incident triangle on a
given side of the edge. -/
theorem exists_side_sector {v : κ} (e : M.IncidentEdge v) {k : ι}
    (hvk : v ∈ M.incidence.cells k) {w : κ} (hwk : w ∈ M.incidence.cells k) (hwv : w ≠ v)
    (hw : M.incidence.position w - M.incidence.position v =
      M.edgeLength e.1 • M.vertexEdgeTangent v e)
    {m : E2} (hm : ‖m‖ = 1) (htm : ⟪M.vertexEdgeTangent v e, m⟫ = 0)
    (hside : ∀ z ∈ M.affine.mesh.triangles k, 0 ≤ ⟪z - M.incidence.position v, m⟫) :
    ∃ τ > 0, ∀ τ', 0 ≤ τ' → τ' ≤ τ → ∀ x, 0 < ⟪x, M.vertexEdgeTangent v e⟫ →
      0 ≤ ⟪x, m⟫ → ⟪x, m⟫ ≤ τ' * ⟪x, M.vertexEdgeTangent v e⟫ →
      x ∈ M.vertexTriangleCone v k hvk := by
  obtain ⟨u, huk, huv, huw, hcone⟩ := cone_eq_of_mem hvk hwk hwv
  set T := M.vertexEdgeTangent v e
  set g := M.incidence.position u - M.incidence.position v
  have hT : ‖T‖ = 1 := M.vertexEdgeTangent_unit v e
  have hℓ := M.edgeLength_pos e.1
  have hb0 : 0 ≤ ⟪g, m⟫ := hside _ (by
    rw [M.triangle_eq_hull k]; exact subset_convexHull ℝ _ ⟨u, huk, rfl⟩)
  have hb : 0 < ⟪g, m⟫ := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    exfalso
    apply C.nondegenerate k v w u hvk hwk huk hwv.symm huv.symm (Ne.symm huw)
    have hg := plane_orthonormal_expansion hT hm htm g
    rw [← h, zero_smul, add_zero] at hg
    show det2 (M.incidence.position w - M.incidence.position v) g = 0
    rw [hw, hg, det2_smul_left, det2_smul_right, det2_self]; ring
  refine ⟨⟪g, m⟫ / (|⟪g, T⟫| + 1), div_pos hb (by positivity), ?_⟩
  intro τ' hτ' hτ'le x h1 h2 h3
  rw [hcone]
  refine sector_subset_posCone hT hm htm hℓ hw hb hτ' ?_ h1 h2 h3
  calc τ' * |⟪g, T⟫| ≤ ⟪g, m⟫ / (|⟪g, T⟫| + 1) * |⟪g, T⟫| :=
        mul_le_mul_of_nonneg_right hτ'le (abs_nonneg _)
    _ ≤ ⟪g, m⟫ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg ⟪g, T⟫]

omit C in
theorem inner_endpoint_normal {v : κ} (e : M.IncidentEdge v) :
    ⟪M.incidence.position v - M.incidence.position (M.endpoints e.1).1, M.normal e.1⟫ = 0 := by
  obtain ⟨e, he⟩ := e
  rcases he with h | h
  · show ⟪M.incidence.position v - M.incidence.position (M.endpoints e).1, M.normal e⟫ = 0
    rw [← h, sub_self, inner_zero_left]
  · have hv : M.incidence.position v - M.incidence.position (M.endpoints e).1 =
        M.edgeLength e • M.tangent e := by rw [h]; exact M.edge_vector e
    show ⟪M.incidence.position v - M.incidence.position (M.endpoints e).1, M.normal e⟫ = 0
    rw [hv, inner_smul_left, M.tangent_normal_orthogonal]; simp

/-- Sectors on both sides of every incident edge, with one common slope. -/
theorem exists_side_slope (v : κ) :
    ∃ τ > 0, ∀ e : M.IncidentEdge v, ∀ x,
      (0 < ⟪x, M.vertexEdgeTangent v e⟫ → 0 ≤ ⟪x, M.normal e.1⟫ →
        ⟪x, M.normal e.1⟫ ≤ τ * ⟪x, M.vertexEdgeTangent v e⟫ →
        x ∈ M.vertexTriangleCone v (M.vertexEdgePlus v e).1 (M.vertexEdgePlus v e).2) ∧
      (0 < ⟪x, M.vertexEdgeTangent v e⟫ → ⟪x, M.normal e.1⟫ ≤ 0 →
        -(τ * ⟪x, M.vertexEdgeTangent v e⟫) ≤ ⟪x, M.normal e.1⟫ →
        x ∈ M.vertexTriangleCone v (M.vertexEdgeMinus v e).1 (M.vertexEdgeMinus v e).2) := by
  have hloc : ∀ e : M.IncidentEdge v, ∃ τ > 0, ∀ τ', 0 ≤ τ' → τ' ≤ τ → ∀ x,
      (0 < ⟪x, M.vertexEdgeTangent v e⟫ → 0 ≤ ⟪x, M.normal e.1⟫ →
        ⟪x, M.normal e.1⟫ ≤ τ' * ⟪x, M.vertexEdgeTangent v e⟫ →
        x ∈ M.vertexTriangleCone v (M.vertexEdgePlus v e).1 (M.vertexEdgePlus v e).2) ∧
      (0 < ⟪x, M.vertexEdgeTangent v e⟫ → ⟪x, M.normal e.1⟫ ≤ 0 →
        -(τ' * ⟪x, M.vertexEdgeTangent v e⟫) ≤ ⟪x, M.normal e.1⟫ →
        x ∈ M.vertexTriangleCone v (M.vertexEdgeMinus v e).1 (M.vertexEdgeMinus v e).2) := by
    intro e
    obtain ⟨w, hwv, hwe, hw⟩ := incidentEdge_vector e
    obtain ⟨⟨-, hw1⟩, ⟨-, hw2⟩⟩ := endpoints_mem_cells (M := M) e.1 hwe
    have hn := M.normal_unit e.1
    have htn := M.vertexEdgeTangent_normal_orthogonal v e
    have h0 := inner_endpoint_normal (M := M) e
    obtain ⟨τ₁, hτ₁, hP⟩ := C.exists_side_sector e (M.vertexEdgePlus v e).2 hw1 hwv hw hn htn
      (by
        intro z hz
        have := M.first_triangle_side e.1 z hz
        have hsplit : z - M.incidence.position v =
            (z - M.incidence.position (M.endpoints e.1).1) -
              (M.incidence.position v - M.incidence.position (M.endpoints e.1).1) := by abel
        rw [hsplit, inner_sub_left, h0, sub_zero]; exact this)
    obtain ⟨τ₂, hτ₂, hN⟩ := C.exists_side_sector e (M.vertexEdgeMinus v e).2 hw2 hwv hw
      (m := -M.normal e.1) (by rw [norm_neg, hn]) (by rw [inner_neg_right, htn, neg_zero])
      (by
        intro z hz
        have := M.second_triangle_side e.1 z hz
        have hsplit : z - M.incidence.position v =
            (z - M.incidence.position (M.endpoints e.1).1) -
              (M.incidence.position v - M.incidence.position (M.endpoints e.1).1) := by abel
        rw [inner_neg_right, hsplit, inner_sub_left, h0, sub_zero]; linarith)
    refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τ' hτ' hτ'le x => ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩⟩
    · exact hP τ' hτ' (hτ'le.trans (min_le_left _ _)) x h1 h2 h3
    · exact hN τ' hτ' (hτ'le.trans (min_le_right _ _)) x h1 (by rw [inner_neg_right]; linarith)
        (by rw [inner_neg_right]; linarith)
  choose τ hτ hτP using hloc
  obtain ⟨τ₀, hτ₀, hτ₀le⟩ := exists_pos_le_all τ hτ
  exact ⟨τ₀, hτ₀, fun e x => hτP e τ₀ hτ₀.le (hτ₀le e) x⟩

/-- **Fan geometry at a surrounded vertex of a conforming mesh.** -/
theorem nonempty_fanGeometry {v : κ} {i₀ : ι} (hv₀ : v ∈ M.incidence.cells i₀) {r : ℝ}
    (hr : 0 < r) (hball : ball (M.incidence.position v) r ⊆ ⋃ i, M.affine.mesh.triangles i) :
    Nonempty (MeshVertexFanGeometry M v) := by
  obtain ⟨τ, hτ, hS⟩ := C.exists_side_slope v
  refine ⟨{
    cone_closed := C.cone_closed
    cone_cover := C.cone_cover hv₀ hr hball
    distinct_directions := C.distinct_directions
    boundary_rays := ?_
    side_slope := τ
    side_slope_pos := hτ
    plus_sector := fun e x => (hS e x).1
    minus_sector := fun e x => (hS e x).2 }⟩
  intro j x hx hx0
  have spec := M.otherVertices_spec v j.1 j.2
  have hfr : x ∈ frontier (posCone
      (M.incidence.position (M.otherVertices v j.1 j.2).1 - M.incidence.position v)
      (M.incidence.position (M.otherVertices v j.1 j.2).2 - M.incidence.position v)) := hx
  have hdet := C.nondegenerate j.1 v _ _ j.2 (M.other_mem_cells₁ v j.1 j.2)
    (M.other_mem_cells₂ v j.1 j.2) spec.1.symm spec.2.1.symm spec.2.2.1
  have key : ∀ w, w ∈ M.incidence.cells j.1 → w ≠ v → ∀ α : ℝ, 0 ≤ α →
      x = α • (M.incidence.position w - M.incidence.position v) →
      ∃ e : M.IncidentEdge v, 0 < ⟪x, M.vertexEdgeTangent v e⟫ ∧ ⟪x, M.normal e.1⟫ = 0 := by
    intro w hw hwv α hα hxα
    obtain ⟨e, he⟩ := C.exists_edge_of_other hv₀ hr hball j.2 hw hwv
    have hαpos : 0 < α := by
      rcases hα.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [hxα, ← h, zero_smul]) hx0
    refine ⟨e, ?_, ?_⟩
    · rw [hxα, he, smul_smul, inner_smul_left, real_inner_self_eq_norm_sq,
        M.vertexEdgeTangent_unit]
      simp only [RCLike.conj_to_real, one_pow, mul_one]
      exact mul_pos hαpos (M.edgeLength_pos _)
    · rw [hxα, he, smul_smul, inner_smul_left, M.vertexEdgeTangent_normal_orthogonal]; simp
  rcases frontier_posCone_subset hdet hfr with ⟨α, hα, hxα⟩ | ⟨β, hβ, hxβ⟩
  · exact key _ (M.other_mem_cells₁ v j.1 j.2) spec.1 α hα hxα
  · exact key _ (M.other_mem_cells₂ v j.1 j.2) spec.2.1 β hβ hxβ


/-- The fan geometry at a surrounded vertex, as data. -/
noncomputable def fanGeometry {v : κ} {i₀ : ι} (hv₀ : v ∈ M.incidence.cells i₀) {r : ℝ}
    (hr : 0 < r) (hball : ball (M.incidence.position v) r ⊆ ⋃ i, M.affine.mesh.triangles i) :
    MeshVertexFanGeometry M v :=
  Classical.choice (C.nonempty_fanGeometry hv₀ hr hball)

end MeshConformity

end

end BenBelgacemBennequin
