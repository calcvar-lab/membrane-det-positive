import BenBelgacemBennequin.CrossProduct
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Finite triangular covers with local patches

A mesh records a compact parameter domain covered by finitely many closed
triangles. Each triangle is contained in an open patch on which a map can be
studied locally. The open patches are the input to the Lebesgue-number
argument in `MeshLocalInjectivity`.
-/

namespace BenBelgacemBennequin

open Set

/-- A (possibly degenerate) triangle as the convex hull of three vertices. -/
def IsTriangleCell (T : Set E2) : Prop :=
  ∃ a b c : E2, T = convexHull ℝ ({a, b, c} : Set E2)

/-- A finite triangular cover equipped with an open neighborhood for each
cell. The cover is allowed to overlap along edges and vertices. -/
structure FiniteTriangularMesh (ι : Type*) [Fintype ι] where
  domain : Set E2
  triangles : ι → Set E2
  triangle_shape : ∀ i, IsTriangleCell (triangles i)
  patches : ι → Set E2
  triangle_subset_patch : ∀ i, triangles i ⊆ patches i
  patch_open : ∀ i, IsOpen (patches i)
  cover_domain : domain ⊆ ⋃ i, triangles i
  domain_compact : IsCompact domain

/-- The local open patches cover the entire finite mesh domain. -/
theorem FiniteTriangularMesh.patch_cover {ι : Type*} [Fintype ι]
    (M : FiniteTriangularMesh ι) : M.domain ⊆ ⋃ i, M.patches i := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (M.cover_domain hx)
  exact Set.mem_iUnion.mpr ⟨i, M.triangle_subset_patch i hi⟩

end BenBelgacemBennequin
