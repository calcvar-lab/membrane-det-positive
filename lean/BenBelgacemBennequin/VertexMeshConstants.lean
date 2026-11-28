import BenBelgacemBennequin.VertexRegularity

/-! A common edge-width coefficient for finitely many vertex cones. -/
namespace BenBelgacemBennequin

/-- Finitely many vertex cones share one width threshold. Every smaller positive
coefficient is valid at every vertex, including when the edge sets differ. -/
theorem exists_uniform_vertex_smoothing_width
    {κ : Type*} [Fintype κ] {ε : κ → Type*} [∀ k, Fintype (ε k)]
    (V : ∀ k, VertexConeData (ε k)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k c, 0 < c → c ≤ c₀ →
      c < (V k).τ ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
        ∃ F : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
          (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
          (∀ x, R ≤ ‖x‖ → F x = (V k).smoothed c x) ∧
          (∀ x, δ ≤ jacobian2 F x) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C) := by
  classical
  have h : ∀ k, ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ →
      c < (V k).τ ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
        ∃ F : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
          (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
          (∀ x, R ≤ ‖x‖ → F x = (V k).smoothed c x) ∧
          (∀ x, δ ≤ jacobian2 F x) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C) :=
    fun k => (V k).exists_vertex_smoothing_after_edges
  let b : κ → ℝ := fun k => Classical.choose (h k)
  have hb : ∀ k, 0 < b k := fun k => (Classical.choose_spec (h k)).1
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_all b hb
  refine ⟨c₀, hc₀, ?_⟩
  intro k c hc hcle
  exact (Classical.choose_spec (h k)).2 c hc (hcle.trans (hc₀le k))

end BenBelgacemBennequin
