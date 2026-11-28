import BenBelgacemBennequin.MeshEdgeConstants
import BenBelgacemBennequin.VertexMeshConstants
import BenBelgacemBennequin.EdgeWidthChoice

/-! One smoothing width for every edge and vertex of a finite mesh. -/
namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

/-- Under the two-triangle local cover at each edge and vertex-cone data at
each interior vertex, there is one positive `c` satisfying the geometric
angle bound, all edge-band estimates, and all vertex smoothing thresholds. -/
theorem exists_global_mesh_smoothing_width
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε)
    (hcover : ∀ e : ε, ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ < M.edgeLength e ∧
      ∃ r > 0, ∀ y ∈ Metric.ball (x₁, 0) r,
        M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
          M.affine.mesh.triangles (M.incident e).2)
    {ν : κ → Type*} [∀ k, Fintype (ν k)]
    (V : ∀ k, VertexConeData (ν k))
    {αmin : ℝ} (hα : 0 < αmin) :
    ∃ μ c : ℝ, 0 < μ ∧ 0 < c ∧ Real.arctan c < αmin / 3 ∧
      (∀ e : ε,
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), M.edgeCommonNormal e⟫ ∧
        μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), M.edgeCommonNormal e⟫ ∧
        c * M.edgeBandK e ≤ μ / 2) ∧
      ∀ k : κ, c < (V k).τ ∧
        ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
          ∃ F : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
            (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
            (∀ x, R ≤ ‖x‖ → F x = (V k).smoothed c x) ∧
            (∀ x, δ ≤ jacobian2 F x) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C) := by
  obtain ⟨μ, cE, hμ, hcE, hE⟩ := M.exists_uniform_edge_band_parameters hcover
  obtain ⟨cV, hcV, hV⟩ := exists_uniform_vertex_smoothing_width V
  obtain ⟨cA, hcA, hA⟩ := exists_edge_width_coefficient hα
  let c := min (min cV cE) cA
  have hc : 0 < c := lt_min (lt_min hcV hcE) hcA
  refine ⟨μ, c, hμ, hc, ?_, ?_, ?_⟩
  · exact (Real.arctan_mono (min_le_right _ _)).trans_lt hA
  · intro e
    obtain ⟨h₁, h₂, h₃⟩ := hE e
    exact ⟨h₁, h₂, h₃ c hc ((min_le_left _ _).trans (min_le_right _ _))⟩
  · intro k
    exact hV k c hc ((min_le_left _ _).trans (min_le_left _ _))

end BenBelgacemBennequin
