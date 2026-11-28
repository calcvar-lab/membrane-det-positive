import BenBelgacemBennequin.ArticleConformingMesh
import BenBelgacemBennequin.GEStatement
import Homogenization

/-! A finite regular mesh carrying an `AffRegC` map is an article mesh on any
domain whose closure lies in the interior of the mesh union. -/

namespace BenBelgacemBennequin

open Set Homogenization

noncomputable section

/-- The article mesh and the finite-element interface share the same
geometric data; this forgetful conversion allows meshes obtained by the
conforming-refinement pipeline to be used as `RegularPlaneMesh` witnesses. -/
def ArticleConformingMesh.toRegularPlaneMesh
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) :
    RegularPlaneMesh n m :=
  { position := M.position
    position_injective := M.position_injective
    cells := M.cells
    cells_card := M.cells_card
    triangle := M.triangle
    triangle_eq_hull := M.triangle_eq_hull
    triangle_contains_ball := M.triangle_contains_ball
    conforming := M.conforming }

/-- A piecewise-affine article map which vanishes off its finite mesh belongs
to the class `AffRegC` from §4.1.4. -/
theorem ArticleConformingMesh.affRegC_of_vanishes_off_mesh
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (hzero : ∀ x, x ∉ ⋃ i, M.triangle i → M.φ x = 0) : AffRegC M.φ := by
  refine ⟨M.φ_cont, n, m, M.toRegularPlaneMesh, M.linearPart, M.offset,
    ?_, hzero⟩
  intro i x hx
  exact M.affine_on_cell i x hx

/-- Turn the regular mesh witnessing `AffRegC` into the article's conforming
mesh data, retaining the vanishing statement off the finite union. -/
theorem exists_articleConformingMesh_of_affine_mesh
    {ψ : E2 → E3} {Ω : Set (Sp 2)} {n m : ℕ}
    (hcont : Continuous ψ) (T : RegularPlaneMesh n m)
    (A : Fin n → E2 →L[ℝ] E3) (b : Fin n → E3)
    (haff : ∀ i x, x ∈ T.triangle i → ψ x = A i x + b i)
    (hzero : ∀ x, x ∉ ⋃ i, T.triangle i → ψ x = 0)
    (hclosure : toSp2.symm '' closure Ω ⊆
      interior (⋃ i, T.triangle i)) :
    ∃ M : ArticleConformingMesh n m Ω,
      M.φ = ψ ∧ (∀ x, x ∉ ⋃ i, M.triangle i → ψ x = 0) := by
  classical
  let V : Set E2 := interior (⋃ i, T.triangle i)
  have hVopen : IsOpen V := isOpen_interior
  have hVcover : V ⊆ ⋃ i, T.triangle i := interior_subset
  have hcl : toSp2.symm '' closure Ω ⊆ V := by
    simpa [V] using hclosure
  let M : ArticleConformingMesh n m Ω := {
    position := T.position
    position_injective := T.position_injective
    cells := T.cells
    cells_card := T.cells_card
    triangle := T.triangle
    triangle_eq_hull := T.triangle_eq_hull
    triangle_contains_ball := T.triangle_contains_ball
    conforming := T.conforming
    φ := ψ
    φ_cont := hcont
    linearPart := A
    offset := b
    affine_on_cell := haff
    neighborhood := V
    neighborhood_open := hVopen
    closure_in_neighborhood := hcl
    neighborhood_covered := hVcover }
  exact ⟨M, rfl, hzero⟩

end

end BenBelgacemBennequin
