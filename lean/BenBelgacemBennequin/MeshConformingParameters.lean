import BenBelgacemBennequin.MeshEdgeCoverage

/-! Uniform edge and vertex smoothing parameters obtained directly from
conformity of the finite mesh. -/
namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace

theorem MeshEdgeGeometry.exists_conforming_mesh_smoothing_parameters
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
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
  apply M.exists_global_smoothing_parameters_of_conformity C hr hinj
  · intro e
    obtain ⟨ρ, hρ, hcover⟩ := M.exists_local_two_triangle_edge_cover C e
    refine ⟨M.edgeLength e / 2, ?_, ?_, ρ, hρ, hcover⟩
    · have hℓ := M.edgeLength_pos e
      linarith
    · have hℓ := M.edgeLength_pos e
      linarith
  · exact hα

end BenBelgacemBennequin
