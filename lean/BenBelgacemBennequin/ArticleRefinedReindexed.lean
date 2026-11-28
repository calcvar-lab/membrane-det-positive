import BenBelgacemBennequin.ArticleAdaptedRestriction
import BenBelgacemBennequin.ArticleVertexReindex

/-! Adapted refinement followed by a compact reindexing of the retained
vertex labels. -/
namespace BenBelgacemBennequin

open Set Homogenization

noncomputable section

/-- The article hypotheses produce an adapted restricted mesh whose vertex
labels are exactly those used by its retained cells. The refinement keeps the
affine formulas inherited from the original mesh. -/
theorem ArticleConformingMesh.exists_refined_restricted_reindexed_patches
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hinj : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      InjOn M.φ (Metric.ball (toSp2.symm x) r)) :
    ∃ (n' m' : ℕ) (R : ArticleConformingMesh n' m' Ω)
      (Q : ArticleInjectivityPatches R) (W : Set E2),
      IsOpen W ∧ toSp2.symm '' closure Ω ⊆ W ∧ W ⊆ M.neighborhood ∧
      R.neighborhood = W ∧ R.φ = M.φ ∧
      (∀ v : Fin m', ∃ i, v ∈ R.cells i) ∧
      (∀ i', ∃ i, R.triangle i' ⊆ M.triangle i ∧
        R.linearPart i' = M.linearPart i ∧ R.offset i' = M.offset i) := by
  obtain ⟨n', m₀, R₀, Q₀, W, hWopen, hKW, hWsub, hRneigh, hRφ,
      hparent⟩ := M.exists_refined_restricted_patches hΩb hinj
  obtain ⟨m', R, Q, hvertices, htri, hneigh, hφ, hformula⟩ :=
    R₀.exists_reindexed_vertices Q₀
  refine ⟨n', m', R, Q, W, hWopen, hKW, hWsub, ?_, ?_, hvertices, ?_⟩
  · exact hneigh.trans hRneigh
  · exact hφ.trans hRφ
  · intro i'
    obtain ⟨i, hsub, hlin, hoff⟩ := hparent i'
    refine ⟨i, ?_, ?_, ?_⟩
    · simpa [htri] using hsub
    · exact (hformula i').1.trans hlin
    · exact (hformula i').2.trans hoff

end

end BenBelgacemBennequin
