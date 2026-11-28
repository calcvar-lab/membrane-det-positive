import BenBelgacemBennequin.FiniteTriangularMesh
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Uniform small-cell criterion for a triangulation adapted to local injectivity. -/
namespace BenBelgacemBennequin

open Set Metric

/-- Compactness supplies one mesh scale: every cell meeting `K` and lying
within that scale of its contact point is contained in an injectivity patch. -/
theorem exists_uniform_injectivity_cell_scale {K : Set E2} (hK : IsCompact K)
    {f : E2 → E3}
    (hloc : ∀ x ∈ K, ∃ U : Set E2, IsOpen U ∧ x ∈ U ∧ InjOn f U) :
    ∃ δ > 0, ∀ (T : Set E2) (x : E2), x ∈ K → x ∈ T →
      (∀ y ∈ T, dist x y < δ) →
      ∃ U : Set E2, IsOpen U ∧ InjOn f U ∧ T ⊆ U := by
  classical
  let U : K → Set E2 := fun x => (hloc x.1 x.2).choose
  have hU (x : K) : IsOpen (U x) ∧ x.1 ∈ U x ∧ InjOn f (U x) :=
    (hloc x.1 x.2).choose_spec
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, (hU ⟨x, hx⟩).2.1⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK
    (fun x => (hU x).1) hcover
  refine ⟨δ, hδ, ?_⟩
  intro T x hxK hxT hsmall
  obtain ⟨i, hi⟩ := hball x hxK
  exact ⟨U i, (hU i).1, (hU i).2.2, fun y hy =>
    hi (mem_ball.mpr (by simpa [dist_comm] using hsmall y hy))⟩

/-- The same compactness argument gives one injectivity radius at every point
of the compact set, in particular at every interior mesh vertex. -/
theorem exists_uniform_vertex_injectivity_radius {K : Set E2} (hK : IsCompact K)
    {f : E2 → E3}
    (hloc : ∀ x ∈ K, ∃ U : Set E2, IsOpen U ∧ x ∈ U ∧ InjOn f U) :
    ∃ r > 0, ∀ x ∈ K, InjOn f (ball x r) := by
  obtain ⟨δ, hδ, hcell⟩ := exists_uniform_injectivity_cell_scale hK hloc
  refine ⟨δ / 2, by linarith, ?_⟩
  intro x hx
  have hxball : x ∈ ball x (δ / 2) := mem_ball.mpr (by simp [hδ])
  obtain ⟨U, _, hUinj, hsub⟩ := hcell (ball x (δ / 2)) x hx hxball (by
    intro y hy
    have hdist : dist x y < δ / 2 := by simpa [dist_comm] using hy
    linarith)
  exact hUinj.mono hsub

end BenBelgacemBennequin
