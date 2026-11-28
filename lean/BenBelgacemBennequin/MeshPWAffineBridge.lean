import BenBelgacemBennequin.MeshCombinatorics

/-! A regular finite affine triangulation and its Sobolev piecewise-affine bridge. -/
namespace BenBelgacemBennequin

open MeasureTheory Homogenization Set

/-- Geometric finite mesh data together with the open-cell decomposition needed
to view its continuous affine map in Homogenization's `IsPWAffine` class. -/
structure RegularArticleMesh (n : ℕ) (Ω : Set (Sp 2)) where
  affineMesh : AffineFiniteMeshMap (Fin n)
  continuous_map : Continuous affineMesh.map
  neighborhood : Set E2
  neighborhood_open : IsOpen neighborhood
  closure_in_neighborhood : toSp2.symm '' closure Ω ⊆ neighborhood
  neighborhood_covered : neighborhood ⊆ affineMesh.mesh.domain
  pieces : Fin n → Set (Sp 2)
  pieces_open : ∀ i, IsOpen (pieces i)
  pieces_in_domain : ∀ i, pieces i ⊆ Ω
  pieces_in_triangle : ∀ i, toSp2.symm '' pieces i ⊆ affineMesh.mesh.triangles i
  pieces_disjoint : Pairwise (fun i j => Disjoint (pieces i) (pieces j))
  frontier_null : ∀ i, volume (Ω ∩ frontier (pieces i)) = 0
  cover_ae : volume (Ω \ ⋃ i, pieces i) = 0
  lipschitz_on_domain : ∃ K, LipschitzOnWith K (toModel affineMesh.map) Ω
  model_linearPart : Fin n → Mat 3 2
  derivative_on_piece : ∀ i, ∀ x ∈ pieces i,
    HasFDerivAt (toModel affineMesh.map) (model_linearPart i) x

/-- The regular finite affine subdivision gives the `IsPWAffine` condition
used by the Homogenization Sobolev framework. -/
theorem RegularArticleMesh.isPWAffine {n : ℕ} {Ω : Set (Sp 2)}
    (M : RegularArticleMesh n Ω) : IsPWAffine Ω (toModel M.affineMesh.map) := by
  exact ⟨M.lipschitz_on_domain, n, M.pieces, M.model_linearPart,
    M.pieces_open, M.pieces_in_domain, M.pieces_disjoint,
    M.frontier_null, M.cover_ae, M.derivative_on_piece⟩

end BenBelgacemBennequin
