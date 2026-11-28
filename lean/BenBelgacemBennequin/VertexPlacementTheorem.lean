import BenBelgacemBennequin.VertexScaledPatch

/-! Place the vertex lemma in an arbitrarily small disk around a mesh vertex. -/
namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

/-- Once a vertex cone is available, every admissible width and every positive
scale yield a C¹ replacement in the disk of radius `ρ R` around `s`. The
Jacobian and derivative bounds do not depend on the scale. -/
theorem VertexConeData.exists_placed_vertex_smoothing
    {ι : Type*} [Fintype ι] (V : VertexConeData ι) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ →
      c < V.τ ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ R : ℝ, 0 < R → ∀ s : E2, ∀ q : E3, ∀ ρ : ℝ, 0 < ρ →
          ∃ G : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧
            ContDiff ℝ 1 G ∧
            (∀ x, ‖x - s‖ < ρ * r₀ → G x = q + equatorInclusion (x - s)) ∧
            (∀ x, ρ * R ≤ ‖x - s‖ → G x = q + V.smoothed c (x - s)) ∧
            (∀ x, δ ≤ jacobian2 G x) ∧
            (∀ x, ‖fderiv ℝ G x‖ ≤ C) := by
  obtain ⟨c₀, hc₀, hwidth⟩ := V.exists_vertex_smoothing_after_edges
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc hcle
  obtain ⟨hcτ, δ, C, hδ, hC, hpatch⟩ := hwidth c hc hcle
  refine ⟨hcτ, δ, C, hδ, hC, ?_⟩
  intro R hR s q ρ hρ
  obtain ⟨F, r₀, hr₀, hr₀R, hF, hcore, hout, hJ, hD⟩ := hpatch R hR
  refine ⟨placedVertexSmoothing s q ρ F, r₀, hr₀, hr₀R,
    contDiff_placedVertexSmoothing hF, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact placedVertexSmoothing_eq_near_center hρ hcore hx
  · intro x hx
    exact placedVertexSmoothing_eq_outside_ball hρ
      (fun a ha y => V.smoothed_smul hc ha y) hout hx
  · exact jacobian2_placedVertexSmoothing_lower_bound hρ.ne'
      (hF.differentiable (by norm_num)) hJ
  · exact norm_fderiv_placedVertexSmoothing_le hρ.ne'
      (hF.differentiable (by norm_num)) hD

end BenBelgacemBennequin
