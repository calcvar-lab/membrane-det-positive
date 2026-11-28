import BenBelgacemBennequin.MeshConformityVertexStar
import BenBelgacemBennequin.MeshEdgeConeInjectivity

/-! Local neighborhoods of a conforming interior edge are covered by its two
incident triangles. -/
namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace

theorem MeshEdgeGeometry.exists_other_vertex_of_edge_in_cell
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) {i : ι} {s t : κ}
    (hs : s ∈ M.incidence.cells i) (ht : t ∈ M.incidence.cells i)
    (hst : s ≠ t) :
    ∃ q, q ≠ s ∧ q ≠ t ∧ q ∈ M.incidence.cells i := by
  let p := M.otherVertices s i hs
  have hcases := M.cells_eq_three s i hs ht
  rcases hcases with h | h | h
  · exact False.elim (hst h.symm)
  · refine ⟨p.2, (M.otherVertices_spec s i hs).2.1, ?_, M.other_mem_cells₂ s i hs⟩
    intro hp
    exact (M.otherVertices_spec s i hs).2.2.1 (hp.trans h).symm
  · refine ⟨p.1, (M.otherVertices_spec s i hs).1, ?_, M.other_mem_cells₁ s i hs⟩
    intro hp
    exact (M.otherVertices_spec s i hs).2.2.1 (hp.trans h)

theorem MeshEdgeGeometry.edge_third_vertex_height_pos
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (e : ε)
    {q : κ} (hq : q ∈ M.incidence.cells (M.incident e).1)
    (hqs : q ≠ (M.endpoints e).1) (hqt : q ≠ (M.endpoints e).2) :
    0 < ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
      M.normal e⟫ := by
  have hs := (M.endpoints_in_first e).1
  have ht := (M.endpoints_in_first e).2
  have hside := M.first_triangle_side e (M.incidence.position q) <| by
    rw [M.triangle_eq_hull (M.incident e).1]
    exact subset_convexHull ℝ _ ⟨q, hq, rfl⟩
  rcases hside.eq_or_lt with hzero | hpos
  · have hexp := M.frame_reconstruct e (M.incidence.position q)
    have hqexp : M.incidence.position q =
        M.incidence.position (M.endpoints e).1 +
          ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
            M.tangent e⟫ • M.tangent e := by
      have h := hexp
      simp only [edgeChart] at h
      rw [hzero.symm, zero_smul, add_zero] at h
      exact h
    have hdet := C.nondegenerate (M.incident e).1 (M.endpoints e).1
      (M.endpoints e).2 q hs ht hq (M.endpoints_distinct e) hqs.symm hqt.symm
    have hvec := M.edge_vector e
    have : M.incidence.position q - M.incidence.position (M.endpoints e).1 =
        ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
          M.tangent e⟫ • M.tangent e := by
      rw [hqexp]
      simp [add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq,
        M.tangent_unit]
    have hcol : det2 (M.incidence.position (M.endpoints e).2 -
        M.incidence.position (M.endpoints e).1)
        (M.incidence.position q - M.incidence.position (M.endpoints e).1) = 0 := by
      rw [hvec, this, det2_smul_left, det2_smul_right, det2_self]
      simp
    exact False.elim (hdet hcol)
  · exact hpos

theorem MeshEdgeGeometry.edge_third_vertex_height_neg
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (e : ε)
    {q : κ} (hq : q ∈ M.incidence.cells (M.incident e).2)
    (hqs : q ≠ (M.endpoints e).1) (hqt : q ≠ (M.endpoints e).2) :
    ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
      M.normal e⟫ < 0 := by
  have hs := (M.endpoints_in_second e).1
  have ht := (M.endpoints_in_second e).2
  have hside := M.second_triangle_side e (M.incidence.position q) <| by
    rw [M.triangle_eq_hull (M.incident e).2]
    exact subset_convexHull ℝ _ ⟨q, hq, rfl⟩
  rcases hside.eq_or_lt with hzero | hneg
  · have hexp := M.frame_reconstruct e (M.incidence.position q)
    have hqexp : M.incidence.position q =
        M.incidence.position (M.endpoints e).1 +
          ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
            M.tangent e⟫ • M.tangent e := by
      have h := hexp
      simp only [edgeChart] at h
      rw [hzero, zero_smul, add_zero] at h
      exact h
    have hdet := C.nondegenerate (M.incident e).2 (M.endpoints e).1
      (M.endpoints e).2 q hs ht hq (M.endpoints_distinct e) hqs.symm hqt.symm
    have hvec := M.edge_vector e
    have hsub : M.incidence.position q - M.incidence.position (M.endpoints e).1 =
        ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
          M.tangent e⟫ • M.tangent e := by
      rw [hqexp]
      simp [add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq,
        M.tangent_unit]
    have hcol : det2 (M.incidence.position (M.endpoints e).2 -
        M.incidence.position (M.endpoints e).1)
        (M.incidence.position q - M.incidence.position (M.endpoints e).1) = 0 := by
      rw [hvec, hsub, det2_smul_left, det2_smul_right, det2_self]
      simp
    exact False.elim (hdet hcol)
  · exact hneg

/-- A conforming interior edge has a distinct third vertex in each incident
triangle, and the two third vertices lie on opposite sides of its normal. -/
theorem MeshEdgeGeometry.exists_opposite_edge_third_vertices
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (e : ε) :
    ∃ qplus qminus,
      qplus ∈ M.incidence.cells (M.incident e).1 ∧
      qminus ∈ M.incidence.cells (M.incident e).2 ∧
      qplus ≠ (M.endpoints e).1 ∧ qplus ≠ (M.endpoints e).2 ∧
      qminus ≠ (M.endpoints e).1 ∧ qminus ≠ (M.endpoints e).2 ∧
      0 < ⟪M.incidence.position qplus - M.incidence.position (M.endpoints e).1,
        M.normal e⟫ ∧
      ⟪M.incidence.position qminus - M.incidence.position (M.endpoints e).1,
        M.normal e⟫ < 0 := by
  obtain ⟨qplus, hqsplus, hqtplus, hqplus⟩ := M.exists_other_vertex_of_edge_in_cell
    (M.endpoints_in_first e).1 (M.endpoints_in_first e).2 (M.endpoints_distinct e)
  obtain ⟨qminus, hqsminus, hqtminus, hqminus⟩ := M.exists_other_vertex_of_edge_in_cell
    (M.endpoints_in_second e).1 (M.endpoints_in_second e).2 (M.endpoints_distinct e)
  exact ⟨qplus, qminus, hqplus, hqminus, hqsplus, hqtplus, hqsminus, hqtminus,
    M.edge_third_vertex_height_pos C e hqplus hqsplus hqtplus,
    M.edge_third_vertex_height_neg C e hqminus hqsminus hqtminus⟩

/-! A barycentric helper used to turn the local coordinate calculation into
membership in a closed mesh triangle. -/
theorem MeshEdgeGeometry.mem_triangle_of_edge_barycentric
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (i : ι) (q : κ)
    (hs : (M.endpoints e).1 ∈ M.incidence.cells i)
    (ht : (M.endpoints e).2 ∈ M.incidence.cells i)
    (hq : q ∈ M.incidence.cells i)
    {z x : E2} (hz : z ∈ segment ℝ
      (M.incidence.position (M.endpoints e).1)
      (M.incidence.position (M.endpoints e).2))
    (hline : ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      x = AffineMap.lineMap z (M.incidence.position q) γ) :
    x ∈ M.affine.mesh.triangles i := by
  obtain ⟨γ, hγ, rfl⟩ := hline
  have hqmem : M.incidence.position q ∈
      M.incidence.position '' (↑(M.incidence.cells i) : Set κ) := ⟨q, hq, rfl⟩
  have hsmem : M.incidence.position (M.endpoints e).1 ∈
      M.incidence.position '' (↑(M.incidence.cells i) : Set κ) :=
    ⟨(M.endpoints e).1, hs, rfl⟩
  have htmem : M.incidence.position (M.endpoints e).2 ∈
      M.incidence.position '' (↑(M.incidence.cells i) : Set κ) :=
    ⟨(M.endpoints e).2, ht, rfl⟩
  have htriangleHull :
      convexHull ℝ {M.incidence.position q, M.incidence.position (M.endpoints e).1,
        M.incidence.position (M.endpoints e).2} ⊆
        M.affine.mesh.triangles i := by
    rw [M.triangle_eq_hull i]
    exact convexHull_mono (by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hqmem
      · exact hsmem
      · exact htmem)
  apply htriangleHull
  rw [show ({M.incidence.position q, M.incidence.position (M.endpoints e).1,
      M.incidence.position (M.endpoints e).2} : Set E2) =
      insert (M.incidence.position q)
        {M.incidence.position (M.endpoints e).1, M.incidence.position (M.endpoints e).2} by
        ext y
        simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]]
  rw [convexHull_insert (show ({M.incidence.position (M.endpoints e).1,
      M.incidence.position (M.endpoints e).2} : Set E2).Nonempty by simp), convexHull_pair]
  rw [mem_convexJoin]
  exact ⟨M.incidence.position q, Set.mem_singleton _, z, hz,
    by
      have hseg := lineMap_mem_segment ℝ z (M.incidence.position q) hγ
      rw [segment_symm]
      simpa using hseg⟩

/-- Coordinate form of the barycentric argument: a point with edge
coordinates `(u,v)` lies in a triangle when it is a convex combination of a
point on the edge and the opposite vertex. -/
theorem MeshEdgeGeometry.edgePoint_mem_triangle_of_coordinates
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (i : ι) (q : κ)
    (hs : (M.endpoints e).1 ∈ M.incidence.cells i)
    (ht : (M.endpoints e).2 ∈ M.incidence.cells i)
    (hq : q ∈ M.incidence.cells i) (y : ℝ × ℝ) (A H γ lam : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hqexp : M.incidence.position q =
      M.incidence.position (M.endpoints e).1 + A • M.tangent e + H • M.normal e)
    (hcoord₁ : (1 - γ) * (lam * M.edgeLength e) + γ * A = y.1)
    (hcoord₂ : γ * H = y.2) :
    M.edgePoint e y ∈ M.affine.mesh.triangles i := by
  let s := M.incidence.position (M.endpoints e).1
  let z := s + (lam * M.edgeLength e) • M.tangent e
  have hlam01 : lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hlam.1, by have := hγ.1; linarith [hlam.2]⟩
  have hlineZ : AffineMap.lineMap s (M.incidence.position (M.endpoints e).2) lam = z := by
    rw [AffineMap.lineMap_apply_module', M.edge_vector e]
    simp only [z]
    rw [smul_smul]
    abel
  have hz : z ∈ segment ℝ s (M.incidence.position (M.endpoints e).2) := by
    rw [← hlineZ]
    exact lineMap_mem_segment ℝ s (M.incidence.position (M.endpoints e).2) hlam01
  have hline : M.edgePoint e y =
      AffineMap.lineMap z (M.incidence.position q) γ := by
    rw [AffineMap.lineMap_apply_module', hqexp]
    simp only [z, smul_add, smul_smul, sub_smul, smul_sub]
    have hcoef : γ * A - γ * (lam * M.edgeLength e) + lam * M.edgeLength e = y.1 := by
      calc γ * A - γ * (lam * M.edgeLength e) + lam * M.edgeLength e =
          (1 - γ) * (lam * M.edgeLength e) + γ * A := by ring
        _ = y.1 := hcoord₁
    have hx := M.frame_reconstruct e (M.edgePoint e y)
    rw [M.edgeChart_edgePoint e y] at hx
    have hsPart : γ • s - γ • s + s = s := by module
    have htPart : (γ * A) • M.tangent e -
        (γ * (lam * M.edgeLength e)) • M.tangent e +
        (lam * M.edgeLength e) • M.tangent e = y.1 • M.tangent e := by
      rw [← sub_smul, ← add_smul, hcoef]
    have hparts :
        γ • s + (γ * A) • M.tangent e + (γ * H) • M.normal e -
          (γ • s + (γ * (lam * M.edgeLength e)) • M.tangent e) +
          (s + (lam * M.edgeLength e) • M.tangent e) =
        s + y.1 • M.tangent e + y.2 • M.normal e := by
      calc _ = (γ • s - γ • s + s) +
            ((γ * A) • M.tangent e -
              (γ * (lam * M.edgeLength e)) • M.tangent e +
              (lam * M.edgeLength e) • M.tangent e) + (γ * H) • M.normal e := by abel
        _ = s + y.1 • M.tangent e + y.2 • M.normal e := by
          rw [hsPart, htPart, hcoord₂]
    rw [hx]
    exact hparts.symm
  exact M.mem_triangle_of_edge_barycentric e i q hs ht hq hz
    ⟨γ, hγ, hline⟩

/-- A thin edge sector associated with a third vertex lies in its triangle.
The quantitative slope condition is the barycentric condition that keeps the
coefficient of the third vertex and the remaining edge coefficient positive. -/
theorem MeshEdgeGeometry.edgePoint_mem_triangle_from_slope_bound
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (i : ι) (q : κ)
    (hs : (M.endpoints e).1 ∈ M.incidence.cells i)
    (ht : (M.endpoints e).2 ∈ M.incidence.cells i)
    (hq : q ∈ M.incidence.cells i) (y : ℝ × ℝ) (c A H : ℝ)
    (hH : H ≠ 0)
    (hγ : 0 ≤ y.2 / H)
    (hslope : |y.2| < c * min y.1 (M.edgeLength e - y.1))
    (hbound : c * (|A| + |M.edgeLength e - A| + 1) ≤ |H| / 2)
    (hu : 0 < y.1) (hℓu : y.1 < M.edgeLength e)
    (hqexp : M.incidence.position q =
      M.incidence.position (M.endpoints e).1 + A • M.tangent e + H • M.normal e) :
    M.edgePoint e y ∈ M.affine.mesh.triangles i := by
  let ℓ := M.edgeLength e
  let D := |A| + |ℓ - A| + 1
  let γ := y.2 / H
  let lam := (y.1 - γ * A) / ((1 - γ) * ℓ)
  have hℓ : 0 < ℓ := M.edgeLength_pos e
  have hHabs : 0 < |H| := abs_pos.mpr hH
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; nlinarith [abs_nonneg A, abs_nonneg (ℓ - A)]
  have htriangle : ℓ ≤ |A| + |ℓ - A| := by
    have hA := le_abs_self A
    have hB := le_abs_self (ℓ - A)
    linarith
  have hDℓ : ℓ + 1 ≤ D := by dsimp [D]; linarith
  have hminpos : 0 < min y.1 (ℓ - y.1) := lt_min hu (by linarith)
  have hminD : min y.1 (ℓ - y.1) ≤ D := by
    dsimp [D]
    have := min_le_left y.1 (ℓ - y.1)
    linarith [abs_nonneg A, abs_nonneg (ℓ - A)]
  have hnum : |y.2| * D < |H| * min y.1 (ℓ - y.1) / 2 := by
    calc |y.2| * D < (c * min y.1 (ℓ - y.1)) * D :=
          mul_lt_mul_of_pos_right hslope hDpos
      _ = (c * D) * min y.1 (ℓ - y.1) := by ring
      _ ≤ (|H| / 2) * min y.1 (ℓ - y.1) :=
          mul_le_mul_of_nonneg_right hbound (le_of_lt hminpos)
      _ = |H| * min y.1 (ℓ - y.1) / 2 := by ring
  have hrel : |y.2| = γ * |H| := by
    have hγH : γ * H = y.2 := by
      dsimp [γ]
      field_simp [hH]
    have hγ0 : 0 ≤ γ := hγ
    rw [← hγH, abs_mul, abs_of_nonneg hγ0]
  have hγD : γ * D < min y.1 (ℓ - y.1) / 2 := by
    have hdiv : (|y.2| * D) / |H| < min y.1 (ℓ - y.1) / 2 :=
      (div_lt_iff₀ hHabs).2 (by nlinarith [hnum])
    calc γ * D = (|y.2| * D) / |H| := by rw [hrel]; field_simp
      _ < min y.1 (ℓ - y.1) / 2 := hdiv
  have hγA : γ * |A| < y.1 / 2 := by
    calc γ * |A| ≤ γ * D :=
          mul_le_mul_of_nonneg_left (by dsimp [D]; nlinarith [abs_nonneg (ℓ - A)]) hγ
      _ < min y.1 (ℓ - y.1) / 2 := hγD
      _ ≤ y.1 / 2 := by nlinarith [min_le_left y.1 (ℓ - y.1)]
  have hγB : γ * |ℓ - A| < (ℓ - y.1) / 2 := by
    calc γ * |ℓ - A| ≤ γ * D :=
          mul_le_mul_of_nonneg_left (by dsimp [D]; nlinarith [abs_nonneg A]) hγ
      _ < min y.1 (ℓ - y.1) / 2 := hγD
      _ ≤ (ℓ - y.1) / 2 := by nlinarith [min_le_right y.1 (ℓ - y.1)]
  have hγA' : γ * A ≤ γ * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hγ
  have hγB' : γ * (ℓ - A) ≤ γ * |ℓ - A| :=
    mul_le_mul_of_nonneg_left (le_abs_self (ℓ - A)) hγ
  have hnumpos : 0 < y.1 - γ * A := by nlinarith [hγA, hγA']
  have hγlt : γ < 1 := by
    have hγle : γ ≤ γ * D := by
      dsimp [D]
      nlinarith [mul_nonneg hγ (abs_nonneg A),
        mul_nonneg hγ (abs_nonneg (ℓ - A))]
    have hmin : min y.1 (ℓ - y.1) < ℓ :=
      lt_of_le_of_lt (min_le_left _ _) hℓu
    have hhalfD : min y.1 (ℓ - y.1) / 2 < D / 2 := by
      nlinarith [hmin, hDℓ]
    nlinarith
  have hden : 0 < (1 - γ) * ℓ := mul_pos (by linarith) hℓ
  have hLamNonneg : 0 ≤ lam := by
    dsimp [lam]
    exact div_nonneg hnumpos.le hden.le
  have hLamUpper : lam ≤ 1 := by
    apply (div_le_one hden).2
    nlinarith [hγB, hγB']
  have hγIcc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ, hγlt.le⟩
  have hLamIcc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hLamNonneg, hLamUpper⟩
  have hcoord₁ : (1 - γ) * (lam * ℓ) + γ * A = y.1 := by
    dsimp [lam]
    have hγ1 : 1 - γ ≠ 0 := by linarith
    field_simp [hγ1, ne_of_gt hℓ]
    ring
  have hcoord₂ : γ * H = y.2 := by
    dsimp [γ]
    field_simp [hH]
  exact M.edgePoint_mem_triangle_of_coordinates e i q hs ht hq y A H γ lam
    hγIcc hLamIcc hqexp hcoord₁ hcoord₂

/-- In edge coordinates, points sufficiently close to the midpoint and lying
on the same normal side as a third vertex belong to that vertex's triangle. -/
theorem MeshEdgeGeometry.edgePoint_mem_triangle_half_neighborhood
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (i : ι) (q : κ)
    (hs : (M.endpoints e).1 ∈ M.incidence.cells i)
    (ht : (M.endpoints e).2 ∈ M.incidence.cells i)
    (hq : q ∈ M.incidence.cells i)
    (hqs : q ≠ (M.endpoints e).1) (hqt : q ≠ (M.endpoints e).2)
    (hH : ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
      M.normal e⟫ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball (M.edgeLength e / 2, 0) r,
      0 ≤ y.2 / ⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
        M.normal e⟫ → M.edgePoint e y ∈ M.affine.mesh.triangles i := by
  let s := M.incidence.position (M.endpoints e).1
  let ℓ := M.edgeLength e
  let t := M.tangent e
  let n := M.normal e
  let H := ⟪M.incidence.position q - s, n⟫
  let A := ⟪M.incidence.position q - s, t⟫
  let r := min (ℓ / 16) (min (|H| / 16) (ℓ * |H| / (16 * (|A| + 1))))
  have hℓ : 0 < ℓ := M.edgeLength_pos e
  have hH0 : H ≠ 0 := hH
  have hHabs : 0 < |H| := abs_pos.mpr hH0
  have hr : 0 < r := by
    dsimp [r]
    apply lt_min
    · positivity
    · apply lt_min
      · positivity
      · apply div_pos
        · positivity
        · positivity
  refine ⟨r, hr, ?_⟩
  intro y hy hγ
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hy
  have hy₁ : |y.1 - ℓ / 2| < r := (max_lt_iff.mp hy).1
  have hy₂ : |y.2| < r := (max_lt_iff.mp hy).2
  have hrℓ : r ≤ ℓ / 16 := by dsimp [r]; exact min_le_left _ _
  have hrH : r ≤ |H| / 16 := by
    dsimp [r]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrA : r ≤ ℓ * |H| / (16 * (|A| + 1)) := by
    dsimp [r]; exact (min_le_right _ _).trans (min_le_right _ _)
  let γ := y.2 / H
  have hγ0 : 0 ≤ γ := hγ
  have hγabs : |γ| < 1 / 16 := by
    rw [abs_div]
    apply (div_lt_iff₀ hHabs).2
    have hsmall : |y.2| < |H| / 16 := hy₂.trans_le hrH
    nlinarith [hsmall]
  have hγA : |γ * A / ℓ| < 1 / 16 := by
    have hsmall : |y.2| < ℓ * |H| / (16 * (|A| + 1)) := hy₂.trans_le hrA
    have hprod : |y.2| * |A| < ℓ * |H| / 16 := by
      by_cases hAz : |A| = 0
      · simp [hAz]
        positivity
      · have hmul₁ : |y.2| * |A| < r * |A| :=
          mul_lt_mul_of_pos_right hy₂ (abs_pos.mpr (by
            intro h
            apply hAz
            simp [h]))
        have hmul₂ : r * |A| ≤ (ℓ * |H| / (16 * (|A| + 1))) * |A| :=
          mul_le_mul_of_nonneg_right hrA (abs_nonneg A)
        have hfrac : |A| / (|A| + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith [abs_nonneg A])
        calc |y.2| * |A| < r * |A| := hmul₁
          _ ≤ (ℓ * |H| / (16 * (|A| + 1))) * |A| := hmul₂
          _ = (ℓ * |H| / 16) * (|A| / (|A| + 1)) := by field_simp
          _ ≤ ℓ * |H| / 16 := mul_le_of_le_one_right (by positivity) hfrac
    have hAeq : |γ * A / ℓ| = |y.2| * |A| / (|H| * ℓ) := by
      dsimp [γ]
      rw [abs_div, abs_mul, abs_div, abs_of_pos hℓ]
      field_simp
    rw [hAeq, div_lt_iff₀ (mul_pos hHabs hℓ)]
    nlinarith [hprod]
  have hu : |y.1 / ℓ - 1 / 2| < 1 / 16 := by
    have hsmall : |y.1 - ℓ / 2| < ℓ / 16 := hy₁.trans_le hrℓ
    have hEq : y.1 / ℓ - 1 / 2 = (y.1 - ℓ / 2) / ℓ := by field_simp
    rw [hEq, abs_div, abs_of_pos hℓ]
    exact (div_lt_iff₀ hℓ).2 (by nlinarith [hsmall])
  let β := (y.1 - γ * A) / ℓ
  let lam := β / (1 - γ)
  have hβnear : |β - 1 / 2| < 1 / 8 := by
    have hEq : β - 1 / 2 = (y.1 / ℓ - 1 / 2) - γ * A / ℓ := by
      dsimp [β]
      field_simp [ne_of_gt hℓ]
      ring
    rw [hEq]
    calc |(y.1 / ℓ - 1 / 2) - γ * A / ℓ| ≤
          |y.1 / ℓ - 1 / 2| + |γ * A / ℓ| := abs_sub _ _
      _ < 1 / 8 := by linarith [hu, hγA]
  have hβlo : 3 / 8 < β := by have h := abs_lt.mp hβnear; linarith
  have hβhi : β < 5 / 8 := by have h := abs_lt.mp hβnear; linarith
  have hγlt : γ < 1 / 16 := (abs_lt.mp hγabs).2
  have hden : 0 < 1 - γ := by linarith
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (le_of_lt (by linarith)) hden.le
    · rw [div_le_one hden]
      have : 1 - γ > 15 / 16 := by linarith
      linarith
  have hγIcc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0, by linarith⟩
  let z := s + (lam * ℓ) • t
  have hlineZ : AffineMap.lineMap s (M.incidence.position (M.endpoints e).2) lam = z := by
    rw [AffineMap.lineMap_apply_module', M.edge_vector e]
    simp only [z]
    rw [smul_smul]
    abel
  have hz : z ∈ segment ℝ s (M.incidence.position (M.endpoints e).2) := by
    rw [← hlineZ]
    exact lineMap_mem_segment ℝ s (M.incidence.position (M.endpoints e).2) hlam
  have hqexp : M.incidence.position q = s + A • t + H • n := by
    have h := M.frame_reconstruct e (M.incidence.position q)
    simpa only [edgeChart, s, t, n, H, A] using h
  have hscalar : (1 - γ) * (lam * ℓ) + γ * A = y.1 := by
    dsimp [lam, β]
    field_simp [ne_of_gt hℓ, ne_of_gt hden]
    ring
  have hscalar₂ : γ * H = y.2 := by
    dsimp [γ]
    field_simp [hH0]
  have hline : M.edgePoint e y =
      AffineMap.lineMap z (M.incidence.position q) γ := by
    rw [AffineMap.lineMap_apply_module', hqexp]
    simp only [z, smul_add, smul_smul, add_smul, sub_smul, smul_sub]
    have hcoef : γ * A - γ * (lam * ℓ) + lam * ℓ = y.1 := by
      calc γ * A - γ * (lam * ℓ) + lam * ℓ =
          (1 - γ) * (lam * ℓ) + γ * A := by ring
        _ = y.1 := hscalar
    have hx := M.frame_reconstruct e (M.edgePoint e y)
    rw [M.edgeChart_edgePoint e y] at hx
    have hsPart : γ • s - γ • s + s = s := by module
    have htPart : (γ * A) • t - (γ * (lam * ℓ)) • t + (lam * ℓ) • t =
        y.1 • t := by
      rw [← sub_smul, ← add_smul, hcoef]
    have hrhs : γ • s + (γ * A) • t + (γ * H) • n -
        (γ • s + (γ * (lam * ℓ)) • t) + (s + (lam * ℓ) • t) =
        s + y.1 • t + y.2 • n := by
      calc _ = (γ • s - γ • s + s) +
            ((γ * A) • t - (γ * (lam * ℓ)) • t + (lam * ℓ) • t) +
            (γ * H) • n := by abel
        _ = s + y.1 • t + y.2 • n := by rw [hsPart, htPart, hscalar₂]
    rw [hx]
    exact hrhs.symm
  exact M.mem_triangle_of_edge_barycentric e i q hs ht hq hz
    ⟨γ, hγIcc, hline⟩

/-- The midpoint of an interior edge has a full neighborhood covered by its
two incident triangles. The two half-neighborhoods come from the third
vertices on opposite sides of the edge. -/
theorem MeshEdgeGeometry.exists_local_two_triangle_edge_cover
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (e : ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball (M.edgeLength e / 2, 0) r,
      M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
        M.affine.mesh.triangles (M.incident e).2 := by
  obtain ⟨qplus, qminus, hqplus, hqminus, hqps, hqpt, hqms, hqmt,
      hHplus, hHminus⟩ := M.exists_opposite_edge_third_vertices C e
  have hsPlus := (M.endpoints_in_first e).1
  have htPlus := (M.endpoints_in_first e).2
  have hsMinus := (M.endpoints_in_second e).1
  have htMinus := (M.endpoints_in_second e).2
  obtain ⟨rPlus, hrPlus, hnePlus⟩ := M.edgePoint_mem_triangle_half_neighborhood e
    (i := (M.incident e).1) qplus
    hsPlus htPlus hqplus hqps hqpt (ne_of_gt hHplus)
  obtain ⟨rMinus, hrMinus, hneMinus⟩ := M.edgePoint_mem_triangle_half_neighborhood e
    (i := (M.incident e).2) qminus
    hsMinus htMinus hqminus hqms hqmt (ne_of_lt hHminus)
  refine ⟨min rPlus rMinus, lt_min hrPlus hrMinus, ?_⟩
  intro y hy
  have hyPlus : y ∈ Metric.ball (M.edgeLength e / 2, 0) rPlus :=
    Metric.ball_subset_ball (min_le_left rPlus rMinus) hy
  have hyMinus : y ∈ Metric.ball (M.edgeLength e / 2, 0) rMinus :=
    Metric.ball_subset_ball (min_le_right rPlus rMinus) hy
  by_cases hypos : 0 ≤ y.2
  · left
    apply hnePlus y hyPlus
    exact div_nonneg hypos (le_of_lt hHplus)
  · right
    apply hneMinus y hyMinus
    have hyneg : y.2 ≤ 0 := le_of_not_ge hypos
    let Hm := ⟪M.incidence.position qminus -
      M.incidence.position (M.endpoints e).1, M.normal e⟫
    have hnum : 0 ≤ -y.2 := by linarith
    have hden : 0 < -Hm := neg_pos.mpr hHminus
    have hratio : y.2 / Hm = (-y.2) / (-Hm) := by ring
    rw [hratio]
    exact div_nonneg hnum (le_of_lt hden)

end BenBelgacemBennequin
