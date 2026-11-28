import BenBelgacemBennequin.ArticleAdaptedRestriction

/-! Reindex a finite article mesh by precisely the vertex labels used by its
triangles. This removes isolated labels introduced by restricting cells. -/
namespace BenBelgacemBennequin

open Set Homogenization

noncomputable section

/-- Reindex the vertices of a patched article mesh so every new vertex label
belongs to at least one cell. Triangle indices, geometric triangles, patches,
and affine formulas are preserved. -/
theorem ArticleConformingMesh.exists_reindexed_vertices
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (Q : ArticleInjectivityPatches M) :
    ∃ m' : ℕ, ∃ R : ArticleConformingMesh n m' Ω,
      ∃ Q' : ArticleInjectivityPatches R,
      (∀ v : Fin m', ∃ i, v ∈ R.cells i) ∧
      (∀ i, R.triangle i = M.triangle i) ∧
      R.neighborhood = M.neighborhood ∧ R.φ = M.φ ∧
      ∀ i, R.linearPart i = M.linearPart i ∧ R.offset i = M.offset i := by
  classical
  let used : Finset (Fin m) := Finset.univ.biUnion M.cells
  let oldVertex (j : Fin used.card) : Fin m := (used.equivFin.symm j).1
  let newCells (i : Fin n) : Finset (Fin used.card) :=
    Finset.univ.filter fun j => oldVertex j ∈ M.cells i
  have mem_used_of_cell {i : Fin n} {v : Fin m} (hv : v ∈ M.cells i) :
      v ∈ used := by
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
  have newVertex_mem (i : Fin n) (v : Fin m) (hv : v ∈ M.cells i) :
      oldVertex (used.equivFin ⟨v, mem_used_of_cell hv⟩) = v := by
    simp [oldVertex]
  have newCell_card (i : Fin n) : (newCells i).card = 3 := by
    let e : {j : Fin used.card // j ∈ newCells i} ≃
        {v : Fin m // v ∈ M.cells i} := {
      toFun := fun j => ⟨oldVertex j.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun v => ⟨used.equivFin ⟨v.1, mem_used_of_cell v.2⟩, by
        simp [newCells, oldVertex]⟩
      left_inv := by intro j; apply Subtype.ext; simp [oldVertex]
      right_inv := by intro v; apply Subtype.ext; simp [oldVertex] }
    have hcard := Fintype.card_congr e
    have hold : Fintype.card {v : Fin m // v ∈ M.cells i} = 3 := by
      simpa using M.cells_card i
    have hnew : Fintype.card {j : Fin used.card // j ∈ newCells i} = 3 :=
      hcard.trans hold
    have hnew' : (newCells i).attach.card = 3 := by
      change Fintype.card {j : Fin used.card // j ∈ newCells i} = 3
      exact hnew
    exact (Finset.card_attach (s := newCells i)).symm.trans hnew'
  have newImage (i : Fin n) :
      (fun j : Fin used.card => M.position (oldVertex j)) ''
          (↑(newCells i) : Set (Fin used.card)) =
        M.position '' (↑(M.cells i) : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨oldVertex j, (Finset.mem_filter.mp hj).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨used.equivFin ⟨v, mem_used_of_cell hv⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [oldVertex] using hv⟩
      · simp [oldVertex]
  let R : ArticleConformingMesh n used.card Ω := {
    position := fun j => M.position (oldVertex j)
    position_injective := by
      intro a b hab
      apply (used.equivFin.symm).injective
      apply Subtype.ext
      exact M.position_injective hab
    cells := newCells
    cells_card := newCell_card
    triangle := M.triangle
    triangle_eq_hull := fun i => by
      rw [newImage, M.triangle_eq_hull i]
    triangle_contains_ball := M.triangle_contains_ball
    conforming := by
      intro i j hij
      rcases M.conforming i j hij with he | ⟨v, hvi, hvj, h⟩ |
          ⟨v, w, hvw, hvi, hwi, hvj, hwj, h⟩
      · exact Or.inl he
      · refine Or.inr (Or.inl ⟨used.equivFin ⟨v, mem_used_of_cell hvi⟩, ?_, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [oldVertex] using hvi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [oldVertex] using hvj⟩
        · simpa [oldVertex]
      · refine Or.inr (Or.inr ⟨used.equivFin ⟨v, mem_used_of_cell hvi⟩,
          used.equivFin ⟨w, mem_used_of_cell hwi⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩)
        · intro heq
          apply hvw
          have := congrArg oldVertex heq
          simpa [oldVertex] using this
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [oldVertex] using hvi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [oldVertex] using hwi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [oldVertex] using hvj⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [oldVertex] using hwj⟩
        · simpa [oldVertex]
    φ := M.φ
    φ_cont := M.φ_cont
    linearPart := M.linearPart
    offset := M.offset
    affine_on_cell := M.affine_on_cell
    neighborhood := M.neighborhood
    neighborhood_open := M.neighborhood_open
    closure_in_neighborhood := M.closure_in_neighborhood
    neighborhood_covered := M.neighborhood_covered }
  let Q' : ArticleInjectivityPatches R := {
    patch := Q.patch
    patch_open := Q.patch_open
    triangle_subset := Q.triangle_subset
    locally_injective := Q.locally_injective }
  refine ⟨used.card, R, Q', ?_, ?_, rfl, rfl, ?_⟩
  · intro v
    let w := used.equivFin.symm v
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp w.property
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [oldVertex] using hv⟩⟩
  · intro i
    rfl
  · intro i
    exact ⟨rfl, rfl⟩

end

end BenBelgacemBennequin
