import BenBelgacemBennequin.MeshEdgeCoverage
import BenBelgacemBennequin.MeshEdgeLayoutForm

/-! Quantitative coverage of a whole open edge rhombus by its two affine
triangles. The only extra input is the explicit finite slope margin at the
opposite vertices; it is isolated here so it can be obtained by a finite
minimum when the global mesh parameters are chosen. -/

namespace BenBelgacemBennequin

open Set
open scoped RealInnerProductSpace

theorem MeshEdgeGeometry.exists_uniform_rhombus_slope
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) :
    ∃ c : ℝ, 0 < c ∧
      (∀ e q, q ∈ M.incidence.cells (M.incident e).1 →
        q ≠ (M.endpoints e).1 → q ≠ (M.endpoints e).2 →
        c * (|⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
            M.tangent e⟫| +
          |M.edgeLength e - ⟪M.incidence.position q -
            M.incidence.position (M.endpoints e).1, M.tangent e⟫| + 1) ≤
          |⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
            M.normal e⟫| / 2) ∧
      (∀ e q, q ∈ M.incidence.cells (M.incident e).2 →
        q ≠ (M.endpoints e).1 → q ≠ (M.endpoints e).2 →
        c * (|⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
            M.tangent e⟫| +
          |M.edgeLength e - ⟪M.incidence.position q -
            M.incidence.position (M.endpoints e).1, M.tangent e⟫| + 1) ≤
          |⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
            M.normal e⟫| / 2) := by
  classical
  let admissible : ε × κ → Prop := fun z =>
    (z.2 ∈ M.incidence.cells (M.incident z.1).1 ∨
      z.2 ∈ M.incidence.cells (M.incident z.1).2) ∧
      z.2 ≠ (M.endpoints z.1).1 ∧ z.2 ≠ (M.endpoints z.1).2
  let H : ε × κ → ℝ := fun z =>
    ⟪M.incidence.position z.2 - M.incidence.position (M.endpoints z.1).1,
      M.normal z.1⟫
  let A : ε × κ → ℝ := fun z =>
    ⟪M.incidence.position z.2 - M.incidence.position (M.endpoints z.1).1,
      M.tangent z.1⟫
  let D : ε × κ → ℝ := fun z =>
    |A z| + |M.edgeLength z.1 - A z| + 1
  let μ : ε × κ → ℝ := fun z =>
    if hz : admissible z then |H z| / (2 * D z) else 1
  have hD : ∀ z, 0 < D z := by
    intro z
    dsimp [D]
    positivity
  have hμ : ∀ z, 0 < μ z := by
    intro z
    by_cases hz : admissible z
    · simp [μ, hz]
      have hHne : H z ≠ 0 := by
        rcases hz with ⟨hcell | hcell, hqs, hqt⟩
        · exact ne_of_gt (M.edge_third_vertex_height_pos C z.1 hcell hqs hqt)
        · exact ne_of_lt (M.edge_third_vertex_height_neg C z.1 hcell hqs hqt)
      exact div_pos (abs_pos.mpr hHne) (mul_pos (by norm_num) (hD z))
    · simp [μ, hz]
  obtain ⟨c, hc, hcμ⟩ := exists_pos_le_all μ hμ
  refine ⟨c, hc, ?_, ?_⟩
  · intro e q hq hqs hqt
    have hz : admissible (e, q) := ⟨Or.inl hq, hqs, hqt⟩
    have hle := hcμ (e, q)
    have hratio : c ≤ |H (e, q)| / (2 * D (e, q)) := by
      simpa [μ, hz] using hle
    have hDpos := hD (e, q)
    have hmul := mul_le_mul_of_nonneg_right hratio hDpos.le
    have hformula : c * D (e, q) ≤ |H (e, q)| / 2 := by
      calc c * D (e, q) ≤ (|H (e, q)| / (2 * D (e, q))) * D (e, q) := hmul
        _ = |H (e, q)| / 2 := by field_simp [ne_of_gt hDpos]
    simpa [A, H, D] using hformula
  · intro e q hq hqs hqt
    have hz : admissible (e, q) := ⟨Or.inr hq, hqs, hqt⟩
    have hle := hcμ (e, q)
    have hratio : c ≤ |H (e, q)| / (2 * D (e, q)) := by
      simpa [μ, hz] using hle
    have hDpos := hD (e, q)
    have hmul := mul_le_mul_of_nonneg_right hratio hDpos.le
    have hformula : c * D (e, q) ≤ |H (e, q)| / 2 := by
      calc c * D (e, q) ≤ (|H (e, q)| / (2 * D (e, q))) * D (e, q) := hmul
        _ = |H (e, q)| / 2 := by field_simp [ne_of_gt hDpos]
    simpa [A, H, D] using hformula

theorem MeshEdgeGeometry.edge_rhombus_subset_incident_triangles
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) (e : ε) (c : ℝ)
    (hc : 0 < c)
    (hsectorPlus : ∀ q, q ∈ M.incidence.cells (M.incident e).1 →
      q ≠ (M.endpoints e).1 → q ≠ (M.endpoints e).2 →
      c * (|⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
          M.tangent e⟫| +
        |M.edgeLength e - ⟪M.incidence.position q -
          M.incidence.position (M.endpoints e).1, M.tangent e⟫| + 1) ≤
        |⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
          M.normal e⟫| / 2)
    (hsectorMinus : ∀ q, q ∈ M.incidence.cells (M.incident e).2 →
      q ≠ (M.endpoints e).1 → q ≠ (M.endpoints e).2 →
      c * (|⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
          M.tangent e⟫| +
        |M.edgeLength e - ⟪M.incidence.position q -
          M.incidence.position (M.endpoints e).1, M.tangent e⟫| + 1) ≤
        |⟪M.incidence.position q - M.incidence.position (M.endpoints e).1,
          M.normal e⟫| / 2) :
    ∀ y : ℝ × ℝ, 0 < y.1 → y.1 < M.edgeLength e →
      |y.2| < c * min y.1 (M.edgeLength e - y.1) →
      M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
        M.affine.mesh.triangles (M.incident e).2 := by
  intro y hy₁ hyℓ hy₂
  obtain ⟨qPlus, qMinus, hqPlus, hqMinus, hqPluss, hqPlust, hqMinuss, hqMinust, hHPlus, hHMinus⟩ :=
    M.exists_opposite_edge_third_vertices C e
  let s := M.incidence.position (M.endpoints e).1
  let APlus := ⟪M.incidence.position qPlus - s, M.tangent e⟫
  let HPlus := ⟪M.incidence.position qPlus - s, M.normal e⟫
  let AMinus := ⟪M.incidence.position qMinus - s, M.tangent e⟫
  let HMinus := ⟪M.incidence.position qMinus - s, M.normal e⟫
  have hqexpPlus : M.incidence.position qPlus = s + APlus • M.tangent e + HPlus • M.normal e := by
    have h := M.frame_reconstruct e (M.incidence.position qPlus)
    simpa [edgeChart, APlus, HPlus, s] using h
  have hqexpMinus : M.incidence.position qMinus = s + AMinus • M.tangent e + HMinus • M.normal e := by
    have h := M.frame_reconstruct e (M.incidence.position qMinus)
    simpa [edgeChart, AMinus, HMinus, s] using h
  have hboundPlus : c * (|APlus| + |M.edgeLength e - APlus| + 1) ≤ |HPlus| / 2 := by
    exact hsectorPlus qPlus hqPlus hqPluss hqPlust
  have hboundMinus : c * (|AMinus| + |M.edgeLength e - AMinus| + 1) ≤ |HMinus| / 2 := by
    exact hsectorMinus qMinus hqMinus hqMinuss hqMinust
  by_cases hy : 0 ≤ y.2
  · apply Or.inl
    apply M.edgePoint_mem_triangle_from_slope_bound e (M.incident e).1 qPlus
      (M.endpoints_in_first e).1 (M.endpoints_in_first e).2 hqPlus y c APlus HPlus
    · exact ne_of_gt hHPlus
    · exact div_nonneg hy (le_of_lt hHPlus)
    · exact hy₂
    · exact hboundPlus
    · exact hy₁
    · exact hyℓ
    · exact hqexpPlus
  · apply Or.inr
    apply M.edgePoint_mem_triangle_from_slope_bound e (M.incident e).2 qMinus
      (M.endpoints_in_second e).1 (M.endpoints_in_second e).2 hqMinus y c AMinus HMinus
    · exact ne_of_lt hHMinus
    · rw [div_eq_mul_inv]
      exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp hy).le
        (inv_nonpos.mpr hHMinus.le)
    · exact hy₂
    · exact hboundMinus
    · exact hy₁
    · exact hyℓ
    · exact hqexpMinus

/-- Conformity and finite nondegeneracy yield one common edge slope for which
the affine map has the exact `edgeCone` expression throughout every rhombus. -/
theorem MeshEdgeGeometry.exists_uniform_edge_form
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M) :
    ∃ c : ℝ, 0 < c ∧ ∀ e x,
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
  obtain ⟨c, hc, hPlus, hMinus⟩ := M.exists_uniform_rhombus_slope C
  refine ⟨c, hc, ?_⟩
  intro e x hx₁ hxℓ hx₂
  have hxy : x = M.edgePoint e
      (edgeChart (M.incidence.position (M.endpoints e).1) (M.tangent e) (M.normal e) x) := by
    simpa only [MeshEdgeGeometry.edgePoint] using M.frame_reconstruct e x
  have hcover : x ∈ M.affine.mesh.triangles (M.incident e).1 ∪
      M.affine.mesh.triangles (M.incident e).2 := by
    rw [hxy]
    exact M.edge_rhombus_subset_incident_triangles C e c hc
      (fun q hq hqs hqt => hPlus e q hq hqs hqt)
      (fun q hq hqs hqt => hMinus e q hq hqs hqt)
      _ hx₁ hxℓ hx₂
  rcases hcover with hfirst | hsecond
  · exact M.edgeCone_on_first e hfirst
  · exact M.edgeCone_on_second e hsecond

end BenBelgacemBennequin
