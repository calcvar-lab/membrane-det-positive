import BenBelgacemBennequin.MeshEdgeConeInjectivity
import BenBelgacemBennequin.VertexInjectivity

/-! Uniform positive normals and a quantitative width threshold on finitely many edges. -/
namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

/-- The common testing direction from the two affine cell normals. -/
noncomputable def MeshEdgeGeometry.edgeCommonNormal
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) : E3 :=
  unitDirection (cross (M.edgeXi1 e) (M.edgeXi2First e)) +
    unitDirection (cross (M.edgeXi1 e) (M.edgeXi2Second e))

/-- The error coefficient in `edgeBand_estimates`. -/
noncomputable def MeshEdgeGeometry.edgeBandK
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) : ℝ :=
  (‖M.edgeXi2First e‖ + ‖M.edgeXi2Second e‖) / 4 *
    (‖M.edgeXi2First e‖ + ‖M.edgeXi2Second e‖) *
      ‖M.edgeCommonNormal e‖

/-- Local two-triangle coverage at an interior point of every edge gives one
positive normal bound and one admissible width threshold for all edges. -/
theorem MeshEdgeGeometry.exists_uniform_edge_band_parameters
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε)
    (hcover : ∀ e : ε, ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ < M.edgeLength e ∧
      ∃ r > 0, ∀ y ∈ Metric.ball (x₁, 0) r,
        M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
          M.affine.mesh.triangles (M.incident e).2) :
    ∃ μ c₀ : ℝ, 0 < μ ∧ 0 < c₀ ∧ ∀ e : ε,
      μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
      μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ → c * M.edgeBandK e ≤ μ / 2 := by
  classical
  have hpos : ∀ e : ε,
      0 < ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
      0 < ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ := by
    intro e
    obtain ⟨x₁, hx₁, hxℓ, r₀, hr₀, htri⟩ := hcover e
    obtain ⟨r, hr, h⟩ := M.exists_edge_fold_normal_pos_of_local_cover e hx₁ hxℓ
      ⟨r₀, hr₀, htri⟩
    dsimp [MeshEdgeGeometry.edgeCommonNormal] at h
    exact ⟨h.2.1, h.2.2⟩
  let q : ε → ℝ := fun e => min
    ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫
    ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫
  have hq : ∀ e, 0 < q e := fun e => lt_min (hpos e).1 (hpos e).2
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_le_all q hq
  have hK : ∀ e, 0 ≤ M.edgeBandK e := by
    intro e
    unfold MeshEdgeGeometry.edgeBandK
    positivity
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_all
    (fun e : ε => μ / (2 * (M.edgeBandK e + 1)))
    (fun e => div_pos hμ (by have := hK e; positivity))
  refine ⟨μ, c₀, hμ, hc₀, ?_⟩
  intro e
  have hμe := hμle e
  change μ ≤ min _ _ at hμe
  refine ⟨hμe.trans (min_le_left _ _), hμe.trans (min_le_right _ _), ?_⟩
  intro c hc hcle
  have hsmall := hcle.trans (hc₀le e)
  rw [le_div_iff₀ (by have := hK e; positivity)] at hsmall
  nlinarith [hK e, mul_nonneg hc.le (hK e)]

end BenBelgacemBennequin
