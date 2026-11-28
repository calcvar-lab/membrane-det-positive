import BenBelgacemBennequin.MeshJacobian
import Mathlib.Topology.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Local differential data of a finite affine mesh on interiors of its cells. -/
namespace BenBelgacemBennequin

open Set Filter
open scoped Topology

/-- On the interior of a mesh triangle, the continuous piecewise-affine map is
locally exactly its affine formula. -/
theorem AffineFiniteMeshMap.eventuallyEq_affine_of_mem_interior
    {ι : Type*} [Fintype ι] (M : AffineFiniteMeshMap ι)
    {i : ι} {x : E2} (hx : x ∈ interior (M.mesh.triangles i)) :
    M.map =ᶠ[𝓝 x] fun y => M.linearPart i y + M.offset i := by
  filter_upwards [(isOpen_interior.mem_nhds hx)] with y hy
  exact M.affine_on_cell i y (interior_subset hy)

/-- The affine map has the expected derivative at every point interior to a
cell. -/
theorem AffineFiniteMeshMap.fderiv_eq_linearPart_of_mem_interior
    {ι : Type*} [Fintype ι] (M : AffineFiniteMeshMap ι)
    {i : ι} {x : E2} (hx : x ∈ interior (M.mesh.triangles i)) :
    fderiv ℝ M.map x = M.linearPart i := by
  have hA : HasFDerivAt (fun y : E2 => M.linearPart i y + M.offset i)
      (M.linearPart i) x := (M.linearPart i).hasFDerivAt.add_const _
  exact (hA.congr_of_eventuallyEq
    (M.eventuallyEq_affine_of_mem_interior hx)).fderiv

/-- A mesh map is C¹ at every point interior to one of its cells. -/
theorem AffineFiniteMeshMap.contDiffAt_of_mem_interior
    {ι : Type*} [Fintype ι] (M : AffineFiniteMeshMap ι)
    {i : ι} {x : E2} (hx : x ∈ interior (M.mesh.triangles i)) :
    ContDiffAt ℝ 1 M.map x := by
  have hA : ContDiff ℝ 1 (fun y : E2 => M.linearPart i y + M.offset i) :=
    (M.linearPart i).contDiff.add contDiff_const
  exact hA.contDiffAt.congr_of_eventuallyEq
    (M.eventuallyEq_affine_of_mem_interior hx)

/-- On cell interiors the Jacobian is the area of the corresponding linear
part. -/
theorem AffineFiniteMeshMap.jacobian2_eq_linearPart_of_mem_interior
    {ι : Type*} [Fintype ι] (M : AffineFiniteMeshMap ι)
    {i : ι} {x : E2} (hx : x ∈ interior (M.mesh.triangles i)) :
    jacobian2 M.map x = jacobian2Linear (M.linearPart i) := by
  rw [jacobian2, M.fderiv_eq_linearPart_of_mem_interior hx]

/-- Finitely many affine pieces have a common derivative bound on all cell
interiors. -/
theorem AffineFiniteMeshMap.exists_uniform_interior_derivative_bound
    {ι : Type*} [Fintype ι] [Nonempty ι] (M : AffineFiniteMeshMap ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ interior (M.mesh.triangles i) →
      ‖fderiv ℝ M.map x‖ ≤ C := by
  obtain ⟨i₀, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i : ι => ‖M.linearPart i‖) Finset.univ_nonempty
  refine ⟨‖M.linearPart i₀‖, norm_nonneg _, ?_⟩
  intro i x hx
  rw [M.fderiv_eq_linearPart_of_mem_interior hx]
  exact hi₀.2 i (Finset.mem_univ i)

/-- At every point of the mesh domain, the total derivative (including the
chosen zero derivative at a corner where differentiability fails) is bounded
by the largest norm of the finitely many affine pieces. -/
theorem AffineFiniteMeshMap.norm_fderiv_le_of_mem_union
    {ι : Type*} [Fintype ι] (M : AffineFiniteMeshMap ι) {C : ℝ}
    (hC : ∀ i, ‖M.linearPart i‖ ≤ C) {x : E2}
    (hx : x ∈ ⋃ i, M.mesh.triangles i) :
    ‖fderiv ℝ M.map x‖ ≤ C := by
  classical
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  by_cases hd : DifferentiableAt ℝ M.map x
  · have hconv : Convex ℝ (M.mesh.triangles i) := by
      obtain ⟨a, b, c, hshape⟩ := M.mesh.triangle_shape i
      rw [hshape]
      exact convex_convexHull ℝ _
    obtain ⟨z, r, hr, hball⟩ := M.cell_contains_ball i
    have hz : z ∈ interior (M.mesh.triangles i) :=
      interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hinter : (interior (M.mesh.triangles i)).Nonempty := ⟨z, hz⟩
    have hunique := uniqueDiffWithinAt_convex hconv hinter (subset_closure hxi)
    have hlin : HasFDerivWithinAt
        (fun y : E2 => M.linearPart i y + M.offset i) (M.linearPart i)
        (M.mesh.triangles i) x :=
      (M.linearPart i).hasFDerivAt.add_const _ |>.hasFDerivWithinAt
    have hmap : HasFDerivWithinAt M.map (M.linearPart i)
        (M.mesh.triangles i) x :=
      hlin.congr (fun y hy => M.affine_on_cell i y hy)
        (M.affine_on_cell i x hxi)
    have hderiv : fderiv ℝ M.map x = M.linearPart i :=
      hunique.eq hd.hasFDerivAt.hasFDerivWithinAt hmap
    rw [hderiv]
    exact hC i
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simpa using (norm_nonneg (M.linearPart i)).trans (hC i)

/-- A finite affine mesh has a uniform derivative bound at every point of its
domain, including its edges and vertices. -/
theorem AffineFiniteMeshMap.exists_uniform_derivative_bound_on_domain
    {ι : Type*} [Fintype ι] [Nonempty ι] (M : AffineFiniteMeshMap ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ M.mesh.domain,
      ‖fderiv ℝ M.map x‖ ≤ C := by
  obtain ⟨i₀, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i : ι => ‖M.linearPart i‖) Finset.univ_nonempty
  refine ⟨‖M.linearPart i₀‖, norm_nonneg _, ?_⟩
  intro x hx
  apply M.norm_fderiv_le_of_mem_union (fun i => hi₀.2 i (Finset.mem_univ i))
  exact M.mesh.cover_domain hx

/-- The same finite bound is valid on the whole union of cells, whether or not
that union is declared to be the mesh's `domain` field. -/
theorem AffineFiniteMeshMap.exists_uniform_derivative_bound_on_union
    {ι : Type*} [Fintype ι] [Nonempty ι] (M : AffineFiniteMeshMap ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ⋃ i, M.mesh.triangles i,
      ‖fderiv ℝ M.map x‖ ≤ C := by
  obtain ⟨i₀, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i : ι => ‖M.linearPart i‖) Finset.univ_nonempty
  refine ⟨‖M.linearPart i₀‖, norm_nonneg _, ?_⟩
  intro x hx
  exact M.norm_fderiv_le_of_mem_union
    (fun i => hi₀.2 i (Finset.mem_univ i)) hx

end BenBelgacemBennequin
