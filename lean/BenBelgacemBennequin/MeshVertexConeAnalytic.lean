import BenBelgacemBennequin.MeshVertexCorners

/-! Agreement and injectivity of affine parts on the cones at a mesh vertex. -/
namespace BenBelgacemBennequin

open Set Metric

theorem MeshEdgeGeometry.vertex_mem_triangle
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) :
    M.incidence.position v ∈ M.affine.mesh.triangles i := by
  rw [M.triangle_eq_hull i]
  exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- Along a sufficiently short ray of a triangle cone, the centered affine
map is exactly its linear part. -/
theorem MeshEdgeGeometry.vertex_cone_affine_formula
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) {x : E2}
    (hx : x ∈ M.vertexTriangleCone v i hv) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t < ρ →
      M.affine.map (M.incidence.position v + t • x) -
        M.affine.map (M.incidence.position v) =
          t • M.affine.linearPart i x := by
  obtain ⟨ρ, hρ, hcell⟩ := M.vertexTriangleCone_local_cell v i hv hx
  refine ⟨ρ, hρ, ?_⟩
  intro t ht htρ
  have htri := hcell t ht htρ
  rw [M.affine.affine_on_cell i _ htri,
    M.affine.affine_on_cell i _ (M.vertex_mem_triangle v i hv),
    map_add, map_smul]
  abel

/-- The affine parts of incident triangles agree on the overlap of their
positive vertex cones. This uses only the common continuous mesh map. -/
theorem MeshEdgeGeometry.vertex_linearPart_agree
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ)
    (i j : ι) (hvi : v ∈ M.incidence.cells i)
    (hvj : v ∈ M.incidence.cells j) {x : E2}
    (hi : x ∈ M.vertexTriangleCone v i hvi)
    (hj : x ∈ M.vertexTriangleCone v j hvj) :
    M.affine.linearPart i x = M.affine.linearPart j x := by
  obtain ⟨ρi, hρi, hfi⟩ := M.vertex_cone_affine_formula v i hvi hi
  obtain ⟨ρj, hρj, hfj⟩ := M.vertex_cone_affine_formula v j hvj hj
  let t : ℝ := min ρi ρj / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hti : t < ρi := by dsimp [t]; have := min_le_left ρi ρj; linarith
  have htj : t < ρj := by dsimp [t]; have := min_le_right ρi ρj; linarith
  have heq : t • M.affine.linearPart i x = t • M.affine.linearPart j x := by
    rw [← hfi t ht hti, ← hfj t ht htj]
  exact (smul_right_injective E3 ht.ne') heq

/-- Local injectivity at the vertex makes the linear pieces jointly
injective across all incident positive cones. -/
theorem MeshEdgeGeometry.vertex_linearParts_jointly_injective
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) {R : ℝ} (hR : 0 < R)
    (hinj : InjOn M.affine.map (ball (M.incidence.position v) R))
    (i j : ι) (hvi : v ∈ M.incidence.cells i)
    (hvj : v ∈ M.incidence.cells j) {x y : E2}
    (hi : x ∈ M.vertexTriangleCone v i hvi)
    (hj : y ∈ M.vertexTriangleCone v j hvj)
    (hxy : M.affine.linearPart i x = M.affine.linearPart j y) : x = y := by
  obtain ⟨ρi, hρi, hfi⟩ := M.vertex_cone_affine_formula v i hvi hi
  obtain ⟨ρj, hρj, hfj⟩ := M.vertex_cone_affine_formula v j hvj hj
  let d : ℝ := ‖x‖ + ‖y‖ + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let t : ℝ := min ρi (min ρj (R / d)) / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hti : t < ρi := by
    dsimp [t]
    have := min_le_left ρi (min ρj (R / d))
    linarith
  have htj : t < ρj := by
    dsimp [t]
    have := (min_le_right ρi (min ρj (R / d))).trans (min_le_left ρj (R / d))
    linarith
  have htR : t < R / d := by
    dsimp [t]
    have := (min_le_right ρi (min ρj (R / d))).trans (min_le_right ρj (R / d))
    have hminpos : 0 < min ρi (min ρj (R / d)) := by positivity
    linarith
  have htd : t * d < R := (lt_div_iff₀ hd).mp htR
  have htx : t * ‖x‖ < R := by
    have hxle : ‖x‖ ≤ d := by dsimp [d]; nlinarith [norm_nonneg y]
    exact (mul_le_mul_of_nonneg_left hxle ht.le).trans_lt htd
  have hty : t * ‖y‖ < R := by
    have hyle : ‖y‖ ≤ d := by dsimp [d]; nlinarith [norm_nonneg x]
    exact (mul_le_mul_of_nonneg_left hyle ht.le).trans_lt htd
  have hxball : M.incidence.position v + t • x ∈
      ball (M.incidence.position v) R := by
    rw [mem_ball, dist_eq_norm]
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using htx
  have hyball : M.incidence.position v + t • y ∈
      ball (M.incidence.position v) R := by
    rw [mem_ball, dist_eq_norm]
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using hty
  have hmap : M.affine.map (M.incidence.position v + t • x) =
      M.affine.map (M.incidence.position v + t • y) := by
    have hdiff : M.affine.map (M.incidence.position v + t • x) -
        M.affine.map (M.incidence.position v) =
        M.affine.map (M.incidence.position v + t • y) -
          M.affine.map (M.incidence.position v) := by
      rw [hfi t ht hti, hfj t ht htj, hxy]
    have h := congrArg (fun z : E3 => z + M.affine.map (M.incidence.position v)) hdiff
    simpa only [sub_add_cancel] using h
  have hpoints := hinj hxball hyball hmap
  have hscaled : t • x = t • y := add_left_cancel hpoints
  exact (smul_right_injective E2 ht.ne') hscaled

end BenBelgacemBennequin
