import BenBelgacemBennequin.MeshAdaptedSequence
import BenBelgacemBennequin.ArticleConformingMesh
import BenBelgacemBennequin.MeshLocalInjectivity

/-! The article's pointwise ball-injectivity hypothesis supplies the uniform
scale used to adapt a refining finite triangle mesh. -/
namespace BenBelgacemBennequin

open Set Metric Filter Topology Homogenization

theorem exists_uniform_cell_scale_of_ball_injective
    {K : Set E2} (hK : IsCompact K) {φ : E2 → E3}
    (hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ InjOn φ (ball x r)) :
    ∃ δ > 0, ∀ (T : Set E2) (x : E2), x ∈ K → x ∈ T →
      (∀ y ∈ T, dist x y < δ) →
      ∃ U : Set E2, IsOpen U ∧ InjOn φ U ∧ T ⊆ U := by
  apply exists_uniform_injectivity_cell_scale hK
  intro x hx
  obtain ⟨r, hr, hinj⟩ := hloc x hx
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hinj⟩

/-- Pointwise ball-injectivity on the domain closure has one common radius.
This is the uniform scale needed to attach interior vertex stars after mesh
refinement. -/
theorem ArticleConformingMesh.exists_uniform_article_injectivity_radius
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hinj : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      InjOn M.φ (Metric.ball (toSp2.symm x) r)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closure Ω,
      InjOn M.φ (Metric.ball (toSp2.symm x) r) := by
  let K : Set E2 := toSp2.symm '' closure Ω
  have hpre : IsCompact (toSp2.toHomeomorph ⁻¹' closure Ω) :=
    toSp2.toHomeomorph.isCompact_preimage.mpr hΩb.isCompact_closure
  have hK : IsCompact K := by
    rw [show K = toSp2.toHomeomorph ⁻¹' closure Ω by
      ext y
      change (∃ x ∈ closure Ω, toSp2.symm x = y) ↔ toSp2 y ∈ closure Ω
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨toSp2 y, hy, by simp⟩]
    exact hpre
  have hloc : ∀ y ∈ K, ∃ U : Set E2, IsOpen U ∧ y ∈ U ∧ InjOn M.φ U := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hinjBall⟩ := hinj x hx
    exact ⟨Metric.ball (toSp2.symm x) r, isOpen_ball, Metric.mem_ball_self hr, hinjBall⟩
  obtain ⟨r, hr, hball⟩ := exists_uniform_vertex_injectivity_radius hK hloc
  refine ⟨r, hr, ?_⟩
  intro x hx
  exact hball (toSp2.symm x) ⟨x, hx, rfl⟩

/-- A refining family of finite triangles has a level adapted to the
article's local injectivity assumption. -/
theorem exists_adapted_mesh_stage_of_ball_injective
    {K : Set E2} (hK : IsCompact K) {φ : E2 → E3}
    (hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ InjOn φ (ball x r))
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (T : ∀ n, ι n → Set E2) (h : ℕ → ℝ)
    (htriangle : ∀ n i, IsTriangleCell (T n i))
    (hcover : ∀ n, K ⊆ ⋃ i, T n i)
    (hh : Tendsto h atTop (𝓝 0))
    (hdiam : ∀ n i x y, x ∈ T n i → y ∈ T n i → dist x y ≤ h n) :
    ∃ n : ℕ, K ⊆ ⋃ i, T n i ∧
      (∀ i : ι n, IsTriangleCell (T n i)) ∧
      ∀ i : ι n, ∀ x ∈ K, x ∈ T n i →
        ∃ U : Set E2, IsOpen U ∧ InjOn φ U ∧ T n i ⊆ U := by
  apply exists_adapted_mesh_stage hK ?_ T h htriangle hcover hh hdiam
  intro x hx
  obtain ⟨r, hr, hinj⟩ := hloc x hx
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hinj⟩

/-- Article-level local injectivity selects an adapted level in any refining
family of finite triangle collections covering the domain closure. -/
theorem ArticleConformingMesh.exists_adapted_refinement_stage
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hinj : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      InjOn M.φ (Metric.ball (toSp2.symm x) r))
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (T : ∀ k, ι k → Set E2) (h : ℕ → ℝ)
    (htriangle : ∀ k i, IsTriangleCell (T k i))
    (hcover : ∀ k, (toSp2.symm '' closure Ω) ⊆ ⋃ i, T k i)
    (hh : Tendsto h atTop (𝓝 0))
    (hdiam : ∀ k i x y, x ∈ T k i → y ∈ T k i → dist x y ≤ h k) :
    ∃ k : ℕ, (toSp2.symm '' closure Ω) ⊆ ⋃ i, T k i ∧
      (∀ i : ι k, IsTriangleCell (T k i)) ∧
      ∀ i : ι k, ∀ x ∈ toSp2.symm '' closure Ω, x ∈ T k i →
        ∃ U : Set E2, IsOpen U ∧ InjOn M.φ U ∧ T k i ⊆ U := by
  let K : Set E2 := toSp2.symm '' closure Ω
  have hK : IsCompact K := by
    have hpre : IsCompact (toSp2.toHomeomorph ⁻¹' closure Ω) :=
      toSp2.toHomeomorph.isCompact_preimage.mpr hΩb.isCompact_closure
    rw [show K = toSp2.toHomeomorph ⁻¹' closure Ω by
      ext y
      change (∃ x ∈ closure Ω, toSp2.symm x = y) ↔ toSp2 y ∈ closure Ω
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨toSp2 y, hy, by simp⟩]
    exact hpre
  have hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ InjOn M.φ (Metric.ball x r) := by
    rintro x ⟨y, hy, rfl⟩
    exact hinj y hy
  simpa [K] using exists_adapted_mesh_stage_of_ball_injective
    hK hloc T h htriangle hcover hh hdiam

end BenBelgacemBennequin
