import BenBelgacemBennequin.FiniteTriangularMesh

/-!
# Uniform injectivity radius on a finite mesh

If a map is injective on each of finitely many open patches covering a compact
mesh domain, the Lebesgue number lemma gives one radius that works uniformly
for pairs of points in the domain.
-/

namespace BenBelgacemBennequin

open Set Metric

/-- Local injectivity on a finite open-patch cover is uniform on the compact
domain: sufficiently close points with equal images must be equal. -/
theorem exists_uniform_mesh_injectivity_radius {ι : Type*} [Fintype ι]
    (M : FiniteTriangularMesh ι) {f : E2 → E3}
    (hinj : ∀ i, InjOn f (M.patches i)) :
    ∃ δ > 0, ∀ ⦃x⦄, x ∈ M.domain → ∀ ⦃y⦄, y ∈ M.domain →
      dist x y < δ → f x = f y → x = y := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    M.domain_compact M.patch_open M.patch_cover
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hdist hfeq
  obtain ⟨i, hsubset⟩ := hball x hx
  have hxpatch : x ∈ M.patches i := by
    have : x ∈ ball x δ := by simpa [mem_ball, dist_self] using hδ
    exact hsubset this
  have hypatch : y ∈ M.patches i := hsubset (by
    rw [mem_ball, dist_comm]
    exact hdist)
  exact hinj i hxpatch hypatch hfeq

end BenBelgacemBennequin
