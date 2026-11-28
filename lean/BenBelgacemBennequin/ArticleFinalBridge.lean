import BenBelgacemBennequin.ArticleAdaptedRestriction
import BenBelgacemBennequin.MeshFinalInteriorCells
import BenBelgacemBennequin.ArticleMeshEdgeGeometry
import BenBelgacemBennequin.ArticleRefinedReindexed

/-! Final interface between the article's locally injective conforming mesh
and the full smoothing construction. Refinement, edge frames, vertex fans,
and the layout hypotheses are assembled before applying the analytic result. -/
namespace BenBelgacemBennequin

open Set Filter MeasureTheory Homogenization
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

/-- Complete the article approximation theorem from its local-injectivity
hypothesis. Refinement and patches give the finite mesh; conformity proves
edge-pair uniqueness and hence supplies the edge and vertex geometry needed
by the smoothing layout. -/
theorem ArticleConformingMesh.final_of_local_injectivity_and_edge_geometry_of_nonempty
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p < ⊤)
    (hinj : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      InjOn M.φ (Metric.ball (toSp2.symm x) r))
    {u : W1p 2 3 p Ω}
    (hu : ∀ x ∈ Ω, u.toFun x = toModel M.φ x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨n', m', R, Q, W, hWopen, hKW, hWsub, hRneigh, hRφ,
      hvertices, _⟩ := M.exists_refined_restricted_reindexed_patches hΩb hinj
  have hindex : Nonempty (Fin n') := by
    obtain ⟨x, hx⟩ := hΩne
    have hxR : toSp2.symm x ∈ R.neighborhood := by
      rw [hRneigh]
      exact hKW ⟨x, subset_closure hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (R.neighborhood_covered hxR)
    exact ⟨i⟩
  letI : Fintype R.CommonEdgePair :=
    Fintype.ofInjective Subtype.val Subtype.val_injective
  let C := Classical.choice (R.exists_article_mesh_smoothing_geometry Q
    hvertices hindex)
  letI : Fintype C.edgeType := C.edgeType_fintype
  let G := C.mesh
  letI : Nonempty (Fin n') := C.nonempty_cells
  letI : Fintype G.InteriorVertex :=
    Fintype.ofInjective (fun v : G.InteriorVertex => v.1) Subtype.val_injective
  have hmap : G.affine.map = R.φ := by
    rw [C.affine_eq]
    rfl
  have hcont : Continuous G.affine.map := by
    rw [hmap]
    exact R.φ_cont
  have htri : (⋃ i, G.affine.mesh.triangles i) = ⋃ i, R.triangle i := by
    rw [C.affine_eq]
    ext x
    simp [ArticleConformingMesh.toAffineFiniteMeshMap]
  have hclosure : toSp2.symm '' closure Ω ⊆
      interior (⋃ i, G.affine.mesh.triangles i) := by
    rw [htri]
    exact R.closure_interior_union
  have huG : ∀ x ∈ Ω, u.toFun x = toModel G.affine.map x := by
    intro x hx
    rw [hmap, hRφ]
    exact hu x hx
  exact G.final_of_domain_inside_mesh_interior C.conforms C.vertices_covered
    hcont hΩ hΩb hclosure hp1 hpt huG

/-- Empty-domain case: all estimates use the zero restricted measure, and the
closure immersion conditions are vacuous. -/
theorem final_of_empty_domain
    {Ω : Set (Sp 2)} (hΩ : Ω = ∅) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpt : p < ⊤) {u : W1p 2 3 p Ω} :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  have hμ : volume.restrict Ω = 0 := by simp [hΩ]
  refine ⟨fun _ _ => 0, 1, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact contDiff_const
  · intro n x hx
    simp [hΩ] at hx
  · intro n x hx
    simp [hΩ] at hx
  · simpa [hμ] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · simpa [hμ] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- Article approximation from local injectivity on the closure. For a
nonempty domain, a retained triangle exists because its adapted open
neighborhood is covered by the mesh. -/
theorem ArticleConformingMesh.final_of_local_injectivity_and_edge_geometry
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p < ⊤)
    (hinj : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      InjOn M.φ (Metric.ball (toSp2.symm x) r))
    {u : W1p 2 3 p Ω}
    (hu : ∀ x ∈ Ω, u.toFun x = toModel M.φ x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  by_cases hΩne : Ω.Nonempty
  · exact M.final_of_local_injectivity_and_edge_geometry_of_nonempty
      hΩ hΩb hΩne hp1 hpt hinj hu
  · have hΩ0 : Ω = ∅ := by
      ext x
      simp
      exact fun hx => hΩne ⟨x, hx⟩
    exact final_of_empty_domain hΩ0 hp1 hpt

/-- Final approximation theorem for a conforming article mesh and local
injectivity on the domain closure. -/
theorem benBelgacemBennequinApproximationArticle_of_mesh_combinatorics :
    benBelgacemBennequinApproximationArticle := by
  intro Ω p n m M u hΩ hΩb hp1 hpt hinj hu
  exact M.final_of_local_injectivity_and_edge_geometry hΩ hΩb hp1 hpt hinj hu

end

end BenBelgacemBennequin
