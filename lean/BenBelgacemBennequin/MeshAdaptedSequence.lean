import BenBelgacemBennequin.MeshRefinement

/-! Extract an adapted finite mesh from a family with shrinking cell diameters. -/
namespace BenBelgacemBennequin

open Set Metric Filter Topology

/-- For any refining family of finite triangle collections with cell diameters
tending to zero, one stage has every cell meeting the compact set inside an
open injectivity patch. The construction of the finite Kuhn family is separate. -/
theorem exists_adapted_mesh_stage
    {K : Set E2} (hK : IsCompact K) {φ : E2 → E3}
    (hloc : ∀ x ∈ K, ∃ U : Set E2, IsOpen U ∧ x ∈ U ∧ InjOn φ U)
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
  obtain ⟨δ, hδ, hcell⟩ := exists_uniform_injectivity_cell_scale hK hloc
  obtain ⟨n, hn⟩ := (hh.eventually (eventually_lt_nhds hδ)).exists
  refine ⟨n, hcover n, htriangle n, ?_⟩
  intro i x hxK hxT
  exact hcell (T n i) x hxK hxT (fun y hy => (hdiam n i x y hxT hy).trans_lt hn)

end BenBelgacemBennequin
