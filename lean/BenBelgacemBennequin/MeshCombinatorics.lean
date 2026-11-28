import BenBelgacemBennequin.FiniteTriangularMesh
import BenBelgacemBennequin.Scaling
import BenBelgacemBennequin.SobolevBridge
import Homogenization.PwAffineInterp

/-!
# Finite mesh incidence and uniform area bounds

The combinatorial sets used in the edge and vertex stages are recorded here.
For a finite affine mesh, strict positivity of the Jacobian on every cell
implies one positive lower bound shared by all cells.
-/

namespace BenBelgacemBennequin

open Set

/-- The closed triangle determined by three consecutive vertices of a
two-dimensional Kuhn simplex, transported to the Euclidean parameter plane. -/
def kuhnTriangleCell (h : ℝ) (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) : Set E2 :=
  convexHull ℝ ({toSp2.symm (Homogenization.kuhnVertex (N := 2) h k σ 0),
    toSp2.symm (Homogenization.kuhnVertex (N := 2) h k σ 1),
    toSp2.symm (Homogenization.kuhnVertex (N := 2) h k σ 2)} : Set E2)

/-- Kuhn cells have the triangular-cell shape used by `FiniteTriangularMesh`. -/
theorem kuhnTriangleCell_isTriangleCell (h : ℝ) (k : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) : IsTriangleCell (kuhnTriangleCell h k σ) := by
  exact ⟨toSp2.symm (Homogenization.kuhnVertex (N := 2) h k σ 0),
    toSp2.symm (Homogenization.kuhnVertex (N := 2) h k σ 1),
    toSp2.symm (Homogenization.kuhnVertex (N := 2) h k σ 2), rfl⟩

/-- Finite incidence data for a triangular mesh. `cells i` is the set of its
three vertex labels, and `position` gives their geometric locations. -/
structure FiniteTriangleIncidence (ι κ : Type*) [Fintype ι] [Fintype κ] where
  position : κ → E2
  cells : ι → Finset κ
  cells_card : ∀ i, (cells i).card = 3

/-- The set `A` of pairs of distinct triangles sharing exactly an edge
(two vertex labels). -/
noncomputable def commonEdgePairs {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FiniteTriangleIncidence ι κ) : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧
    ((M.cells ij.1).filter fun v => v ∈ M.cells ij.2).card = 2

/-- The set `S` of vertices lying in the interior of the mesh domain. -/
noncomputable def interiorMeshVertices {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FiniteTriangleIncidence ι κ) (Ω : Set E2) : Finset κ := by
  classical
  exact Finset.univ.filter fun v => M.position v ∈ interior Ω

/-- On finitely many cells, positive affine Jacobians have a uniform positive
lower bound. This is the finite-minimum step needed to define `δ₁`. -/
theorem exists_uniform_positive_cell_jacobian {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : ι → E2 →L[ℝ] E3)
    (hA : ∀ i, 0 < jacobian2Linear (A i)) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ i, δ₁ ≤ jacobian2Linear (A i) := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => jacobian2Linear (A i)) (Finset.univ_nonempty_iff.mpr ‹Nonempty ι›)
  refine ⟨jacobian2Linear (A i₀), hA i₀, ?_⟩
  intro i
  exact hmin i (Finset.mem_univ i)

/-- If a map is affine on an open neighborhood and injective there, its linear
part is injective (hence has rank two). This is the local affine-cell
consequence of local injectivity. -/
theorem affine_linearPart_injective_of_local_injective
    {U : Set E2} {F : E2 → E3} {A : E2 →L[ℝ] E3} {b : E3}
    (hball : ∃ z r, 0 < r ∧ Metric.ball z r ⊆ U)
    (haffine : ∀ x ∈ U, F x = A x + b)
    (hinj : Set.InjOn F U) : Function.Injective A := by
  intro x y hAxy
  by_contra hxy
  have hv : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hAv : A (x - y) = 0 := by
    rw [map_sub, hAxy, sub_self]
  obtain ⟨z, r, hr, hballU⟩ := hball
  have hnormv : 0 < ‖x - y‖ := norm_pos_iff.mpr hv
  let t : ℝ := r / (2 * ‖x - y‖)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) hnormv)
  have hsmall : ‖t • (x - y)‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    have hcancel : r / (2 * ‖x - y‖) * ‖x - y‖ = r / 2 := by
      field_simp
    rw [hcancel]
    linarith
  have hz : z ∈ U := hballU (Metric.mem_ball.mpr (by simp [hr]))
  have hzt : z + t • (x - y) ∈ U := hballU <| Metric.mem_ball.mpr <| by
    simpa [dist_eq_norm] using hsmall
  have hF : F z = F (z + t • (x - y)) := by
    rw [haffine z hz, haffine (z + t • (x - y)) hzt]
    rw [map_add, map_smul, hAv]
    simp
  have hpoints := hinj hz hzt hF
  have htv : t • (x - y) = 0 := by
    have := congrArg (fun w : E2 => w - z) hpoints
    simpa using this.symm
  exact hv ((smul_eq_zero_iff_right (ne_of_gt ht)).mp htv)

/-- A finite mesh map that is affine on each triangle and locally injective
on its controlling patches. `cell_contains_ball` records the nondegeneracy of
the regular triangular cells. -/
structure AffineFiniteMeshMap (ι : Type*) [Fintype ι] where
  mesh : FiniteTriangularMesh ι
  map : E2 → E3
  linearPart : ι → E2 →L[ℝ] E3
  offset : ι → E3
  affine_on_cell : ∀ i x, x ∈ mesh.triangles i →
    map x = linearPart i x + offset i
  cell_contains_ball : ∀ i, ∃ z r, 0 < r ∧ Metric.ball z r ⊆ mesh.triangles i
  locally_injective_on_patch : ∀ i, Set.InjOn map (mesh.patches i)

/-- Local injectivity forces the affine part to have rank two on every
nondegenerate triangular cell. -/
theorem AffineFiniteMeshMap.linearPart_injective {ι : Type*} [Fintype ι]
    (M : AffineFiniteMeshMap ι) (i : ι) : Function.Injective (M.linearPart i) := by
  apply affine_linearPart_injective_of_local_injective (M.cell_contains_ball i)
    (fun x hx => M.affine_on_cell i x hx)
  intro x hx y hy hxy
  exact M.locally_injective_on_patch i
    (M.mesh.triangle_subset_patch i hx) (M.mesh.triangle_subset_patch i hy) hxy

end BenBelgacemBennequin
