import BenBelgacemBennequin.MeshEdgeFold

/-! Transfer local mesh injectivity to the affine cone on an interior edge. -/
namespace BenBelgacemBennequin

open Set
open scoped RealInnerProductSpace

/-- A point expressed in the orthonormal edge frame. -/
def MeshEdgeGeometry.edgePoint
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (y : ℝ × ℝ) : E2 :=
  M.incidence.position (M.endpoints e).1 + y.1 • M.tangent e + y.2 • M.normal e

theorem MeshEdgeGeometry.continuous_edgePoint
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) : Continuous (M.edgePoint e) := by
  unfold MeshEdgeGeometry.edgePoint
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

/-- Every coordinate point on the closed edge lies in the first triangle's
injectivity patch. -/
theorem MeshEdgeGeometry.edgePoint_center_mem_patch
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x₁ : ℝ}
    (hx₁ : 0 ≤ x₁) (hxℓ : x₁ ≤ M.edgeLength e) :
    M.edgePoint e (x₁, 0) ∈ M.affine.mesh.patches (M.incident e).1 := by
  let s := M.incidence.position (M.endpoints e).1
  let t := M.incidence.position (M.endpoints e).2
  let ℓ := M.edgeLength e
  have hℓ : 0 < ℓ := M.edgeLength_pos e
  have hu : x₁ / ℓ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx₁ hℓ.le, (div_le_one hℓ).mpr hxℓ⟩
  have hseg : AffineMap.lineMap s t (x₁ / ℓ) ∈ segment ℝ s t :=
    lineMap_mem_segment ℝ s t hu
  have heq : AffineMap.lineMap s t (x₁ / ℓ) = M.edgePoint e (x₁, 0) := by
    rw [AffineMap.lineMap_apply_module', M.edge_vector e]
    simp only [MeshEdgeGeometry.edgePoint, zero_smul, add_zero]
    rw [smul_smul, div_mul_cancel₀ _ hℓ.ne']
    abel
  rw [heq] at hseg
  have htri : M.edgePoint e (x₁, 0) ∈ M.affine.mesh.triangles (M.incident e).1 := by
    have h := hseg
    rw [← M.shared_edge e] at h
    exact h.1
  exact M.affine.mesh.triangle_subset_patch (M.incident e).1 htri

theorem MeshEdgeGeometry.edgeChart_edgePoint
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (y : ℝ × ℝ) :
    edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) (M.edgePoint e y) = y := by
  let s := M.incidence.position (M.endpoints e).1
  have hsub : M.edgePoint e y - s = y.1 • M.tangent e + y.2 • M.normal e := by
    dsimp [MeshEdgeGeometry.edgePoint, s]
    abel
  have hnt : ⟪M.normal e, M.tangent e⟫ = 0 := by
    rw [real_inner_comm]
    exact M.tangent_normal_orthogonal e
  change (⟪M.edgePoint e y - s, M.tangent e⟫,
    ⟪M.edgePoint e y - s, M.normal e⟫) = y
  rw [hsub]
  apply Prod.ext
  · simp [inner_add_left, inner_smul_left,
      M.tangent_unit e, hnt]
  · simp [inner_add_left, inner_smul_left,
      M.normal_unit e, M.tangent_normal_orthogonal e]

/-- If a coordinate ball is covered by the two adjacent triangles and lies
inside an injectivity patch, then the affine edge cone is injective there. -/
theorem MeshEdgeGeometry.edgeCone_injOn_of_mesh
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x₁ r : ℝ}
    (htri : ∀ y ∈ Metric.ball (x₁, 0) r,
      M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
        M.affine.mesh.triangles (M.incident e).2)
    (hpatch : ∀ y ∈ Metric.ball (x₁, 0) r,
      M.edgePoint e y ∈ M.affine.mesh.patches (M.incident e).1) :
    InjOn (edgeCone (M.edgeXi1 e) (M.edgeXi2First e)
      (M.edgeXi2Second e)) (Metric.ball (x₁, 0) r) := by
  let s := M.incidence.position (M.endpoints e).1
  let E := edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
  have hmap : ∀ y ∈ Metric.ball (x₁, 0) r,
      M.affine.map (M.edgePoint e y) = M.affine.map s + E y := by
    intro y hy
    rcases htri y hy with hfirst | hsecond
    · have h := M.edgeCone_on_first e hfirst
      rw [M.edgeChart_edgePoint e y] at h
      exact h
    · have h := M.edgeCone_on_second e hsecond
      rw [M.edgeChart_edgePoint e y] at h
      exact h
  intro y hy z hz heq
  change E y = E z at heq
  have hpoints : M.edgePoint e y = M.edgePoint e z :=
    M.affine.locally_injective_on_patch (M.incident e).1
      (hpatch y hy) (hpatch z hz) (by rw [hmap y hy, hmap z hz, heq])
  have hcoords := congrArg (edgeChart s (M.tangent e) (M.normal e)) hpoints
  change edgeChart (M.incidence.position (M.endpoints e).1) (M.tangent e)
    (M.normal e) (M.edgePoint e y) =
      edgeChart (M.incidence.position (M.endpoints e).1) (M.tangent e)
        (M.normal e) (M.edgePoint e z) at hcoords
  simpa only [M.edgeChart_edgePoint e y, M.edgeChart_edgePoint e z] using hcoords

/-- The mesh patch assumptions supply the positive common normal used by the
edge-band Jacobian estimate. -/
theorem MeshEdgeGeometry.edge_fold_normal_pos_of_mesh
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x₁ r : ℝ} (hr : 0 < r)
    (htri : ∀ y ∈ Metric.ball (x₁, 0) r,
      M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
        M.affine.mesh.triangles (M.incident e).2)
    (hpatch : ∀ y ∈ Metric.ball (x₁, 0) r,
      M.edgePoint e y ∈ M.affine.mesh.patches (M.incident e).1) :
    let n := cross (M.edgeXi1 e) (M.edgeXi2First e);
    let p := cross (M.edgeXi1 e) (M.edgeXi2Second e);
    let ν := unitDirection n + unitDirection p;
    ν ≠ 0 ∧ 0 < ⟪n, ν⟫ ∧ 0 < ⟪p, ν⟫ := by
  exact M.edge_fold_normal_pos e hr (M.edgeCone_injOn_of_mesh e htri hpatch)

/-- A two-triangle local cover around an edge point can be shrunk into the
mesh's open injectivity patch. Consequently the edge cone is injective on a
possibly smaller coordinate ball. -/
theorem MeshEdgeGeometry.exists_edgeCone_injOn_of_local_cover
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) (x₁ : ℝ)
    (hcenter : M.edgePoint e (x₁, 0) ∈
      M.affine.mesh.patches (M.incident e).1)
    (hcover : ∃ r₀ > 0, ∀ y ∈ Metric.ball (x₁, 0) r₀,
      M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
        M.affine.mesh.triangles (M.incident e).2) :
    ∃ r > 0, InjOn (edgeCone (M.edgeXi1 e) (M.edgeXi2First e)
      (M.edgeXi2Second e)) (Metric.ball (x₁, 0) r) := by
  obtain ⟨r₀, hr₀, htri⟩ := hcover
  have hopen : IsOpen (M.edgePoint e ⁻¹' M.affine.mesh.patches (M.incident e).1) :=
    (M.affine.mesh.patch_open (M.incident e).1).preimage (M.continuous_edgePoint e)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen (x₁, 0) hcenter
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨r, hr, M.edgeCone_injOn_of_mesh e ?_ ?_⟩
  · intro y hy
    apply htri y
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))
  · intro y hy
    apply hball
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))

/-- At an interior point of an edge, a genuine two-triangle neighborhood
forces the no-fold condition and a positive common normal. -/
theorem MeshEdgeGeometry.exists_edge_fold_normal_pos_of_local_cover
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) {x₁ : ℝ}
    (hx₁ : 0 < x₁) (hxℓ : x₁ < M.edgeLength e)
    (hcover : ∃ r₀ > 0, ∀ y ∈ Metric.ball (x₁, 0) r₀,
      M.edgePoint e y ∈ M.affine.mesh.triangles (M.incident e).1 ∪
        M.affine.mesh.triangles (M.incident e).2) :
    ∃ r : ℝ, 0 < r ∧
      let n := cross (M.edgeXi1 e) (M.edgeXi2First e);
      let p := cross (M.edgeXi1 e) (M.edgeXi2Second e);
      let ν := unitDirection n + unitDirection p;
      ν ≠ 0 ∧ 0 < ⟪n, ν⟫ ∧ 0 < ⟪p, ν⟫ := by
  obtain ⟨r, hr, hinj⟩ := M.exists_edgeCone_injOn_of_local_cover e x₁
    (M.edgePoint_center_mem_patch e hx₁.le hxℓ.le) hcover
  exact ⟨r, hr, M.edge_fold_normal_pos e hr hinj⟩

end BenBelgacemBennequin
