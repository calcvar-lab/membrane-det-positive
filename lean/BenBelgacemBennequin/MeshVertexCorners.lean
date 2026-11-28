import BenBelgacemBennequin.MeshEdgeGeometry

/-! The two outgoing sides of a triangle incident to a mesh vertex. -/
namespace BenBelgacemBennequin

open Set

private theorem exists_other_vertices
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) :
    ∃ p : κ × κ, p.1 ≠ v ∧ p.2 ≠ v ∧ p.1 ≠ p.2 ∧
      (↑(M.incidence.cells i) : Set κ) = {v, p.1, p.2} := by
  classical
  have hcard : ((M.incidence.cells i).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv]
    rw [M.incidence.cells_card i]
  obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.mp hcard
  have hu : u ≠ v := by
    have : u ∈ (M.incidence.cells i).erase v := by rw [heq]; simp [huw]
    exact (Finset.mem_erase.mp this).1
  have hw : w ≠ v := by
    have : w ∈ (M.incidence.cells i).erase v := by rw [heq]; simp
    exact (Finset.mem_erase.mp this).1
  refine ⟨(u, w), hu, hw, huw, ?_⟩
  have hfin : M.incidence.cells i = ({v, u, w} : Finset κ) := by
    calc
      M.incidence.cells i = insert v ((M.incidence.cells i).erase v) :=
        (Finset.insert_erase hv).symm
      _ = {v, u, w} := by rw [heq]
  simpa using congrArg (fun s : Finset κ => (↑s : Set κ)) hfin

/-- The ordered pair of other vertices of a triangle incident to `v`.
The order is arbitrary; its cone is independent of that order. -/
noncomputable def MeshEdgeGeometry.otherVertices
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) : κ × κ :=
  (exists_other_vertices M v i hv).choose

theorem MeshEdgeGeometry.otherVertices_spec
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) :
    (M.otherVertices v i hv).1 ≠ v ∧
    (M.otherVertices v i hv).2 ≠ v ∧
    (M.otherVertices v i hv).1 ≠ (M.otherVertices v i hv).2 ∧
    (↑(M.incidence.cells i) : Set κ) =
      {v, (M.otherVertices v i hv).1, (M.otherVertices v i hv).2} :=
  (exists_other_vertices M v i hv).choose_spec

/-- The closed positive cone spanned by the two sides of an incident
triangle, translated so that its vertex is the origin. -/
def MeshEdgeGeometry.vertexTriangleCone
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) : Set E2 :=
  let p := M.otherVertices v i hv
  {x | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
    x = α • (M.incidence.position p.1 - M.incidence.position v) +
      β • (M.incidence.position p.2 - M.incidence.position v)}

theorem MeshEdgeGeometry.zero_mem_vertexTriangleCone
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) :
    0 ∈ M.vertexTriangleCone v i hv := by
  refine ⟨0, 0, le_refl _, le_refl _, ?_⟩
  simp

theorem MeshEdgeGeometry.smul_mem_vertexTriangleCone
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) {x : E2}
    (hx : x ∈ M.vertexTriangleCone v i hv)
    {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ M.vertexTriangleCone v i hv := by
  rcases hx with ⟨α, β, hα, hβ, rfl⟩
  refine ⟨t * α, t * β, mul_nonneg ht hα, mul_nonneg ht hβ, ?_⟩
  simp only [smul_add, smul_smul]

/-- Every vector of a vertex triangle cone enters the corresponding closed
triangle after a sufficiently small positive scaling. -/
theorem MeshEdgeGeometry.vertexTriangleCone_local_cell
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (v : κ) (i : ι)
    (hv : v ∈ M.incidence.cells i) {x : E2}
    (hx : x ∈ M.vertexTriangleCone v i hv) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t < ρ →
      M.incidence.position v + t • x ∈ M.affine.mesh.triangles i := by
  classical
  let p := M.otherVertices v i hv
  rcases hx with ⟨α, β, hα, hβ, hx⟩
  have hden : 0 < α + β + 1 := by linarith
  refine ⟨(α + β + 1)⁻¹, inv_pos.mpr hden, ?_⟩
  intro t ht htρ
  have hmul : t * (α + β + 1) < 1 := by
    apply (lt_div_iff₀ hden).mp
    simpa only [one_div] using htρ
  have hwt : 0 ≤ 1 - t * α - t * β := by nlinarith
  have hs : M.incidence.position v ∈ M.affine.mesh.triangles i := by
    rw [M.triangle_eq_hull i]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hu : M.incidence.position p.1 ∈ M.affine.mesh.triangles i := by
    rw [M.triangle_eq_hull i]
    have hpu : p.1 ∈ M.incidence.cells i := by
      have hp := (M.otherVertices_spec v i hv).2.2.2
      change p.1 ∈ (↑(M.incidence.cells i) : Set κ)
      rw [hp]
      change p.1 = v ∨ p.1 = p.1 ∨ p.1 = p.2
      exact Or.inr (Or.inl rfl)
    exact subset_convexHull ℝ _ ⟨p.1, hpu, rfl⟩
  have hw : M.incidence.position p.2 ∈ M.affine.mesh.triangles i := by
    rw [M.triangle_eq_hull i]
    have hpw : p.2 ∈ M.incidence.cells i := by
      have hp := (M.otherVertices_spec v i hv).2.2.2
      change p.2 ∈ (↑(M.incidence.cells i) : Set κ)
      rw [hp]
      change p.2 = v ∨ p.2 = p.1 ∨ p.2 = p.2
      exact Or.inr (Or.inr rfl)
    exact subset_convexHull ℝ _ ⟨p.2, hpw, rfl⟩
  let w : Fin 3 → ℝ := ![1 - t * α - t * β, t * α, t * β]
  let z : Fin 3 → E2 :=
    ![M.incidence.position v, M.incidence.position p.1, M.incidence.position p.2]
  have hnonneg : ∀ j : Fin 3, 0 ≤ w j := by
    intro j
    fin_cases j <;> simp [w, hwt, mul_nonneg ht.le hα, mul_nonneg ht.le hβ]
  have hone : ∑ j : Fin 3, w j = 1 := by
    simp [w, Fin.sum_univ_three]
    ring
  have hz : ∀ j : Fin 3, z j ∈ M.affine.mesh.triangles i := by
    intro j
    fin_cases j <;> simp [z, hs, hu, hw]
  have hsum : (∑ j : Fin 3, w j • z j) = M.incidence.position v + t • x := by
    rw [hx]
    simp [Fin.sum_univ_three, w, z]
    module
  have hconv : Convex ℝ (M.affine.mesh.triangles i) := by
    rw [M.triangle_eq_hull i]
    exact convex_convexHull ℝ _
  have hmem : (∑ j : Fin 3, w j • z j) ∈ M.affine.mesh.triangles i :=
    hconv.sum_mem (t := Finset.univ) (w := w) (z := z)
      (fun j _ => hnonneg j) (by simpa using hone) (fun j _ => hz j)
  exact hsum ▸ hmem

end BenBelgacemBennequin
