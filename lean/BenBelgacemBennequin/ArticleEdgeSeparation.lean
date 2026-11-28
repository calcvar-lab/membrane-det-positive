import BenBelgacemBennequin.ArticleEdgeFrames
import BenBelgacemBennequin.ArticleRefinement
import BenBelgacemBennequin.RefinementConformity

/-! Separating affine functionals for the two triangles incident to an
article common edge. This fixes the side signs needed for edge frames. -/
namespace BenBelgacemBennequin

open Set Homogenization

theorem ArticleConformingMesh.exists_common_edge_separating_affine_map
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ),
      f.linear ≠ 0 ∧
      f (M.position (M.commonEdgeEndpoints e).1) = c ∧
      f (M.position (M.commonEdgeEndpoints e).2) = c ∧
      (∀ x ∈ M.triangle e.1.1, f x ≤ c) ∧
      (∀ x ∈ M.triangle e.1.2, c ≤ f x) := by
  have hfirstInterior : (interior (M.triangle e.1.1)).Nonempty :=
    M.interior_triangle_nonempty e.1.1
  have hsecondInterior : (interior (M.triangle e.1.2)).Nonempty :=
    M.interior_triangle_nonempty e.1.2
  obtain ⟨f, c, hf, hfirst, hsecond⟩ :=
    exists_separation_of_disjoint_interiors
      (M.convex_triangle e.1.1) (M.convex_triangle e.1.2)
      (M.isClosed_triangle e.1.1) (M.isClosed_triangle e.1.2)
      hfirstInterior hsecondInterior (M.interiors_disjoint (ne_of_lt e.2.1))
  have hpFirst : M.position (M.commonEdgeEndpoints e).1 ∈ M.triangle e.1.1 := by
    rw [M.triangle_eq_hull]
    exact subset_convexHull ℝ _
      ⟨_, (M.commonEdgeEndpoints_mem_first e).1, rfl⟩
  have hpSecond : M.position (M.commonEdgeEndpoints e).1 ∈ M.triangle e.1.2 := by
    rw [M.triangle_eq_hull]
    exact subset_convexHull ℝ _
      ⟨_, (M.commonEdgeEndpoints_mem_second e).1, rfl⟩
  have hqFirst : M.position (M.commonEdgeEndpoints e).2 ∈ M.triangle e.1.1 := by
    rw [M.triangle_eq_hull]
    exact subset_convexHull ℝ _
      ⟨_, (M.commonEdgeEndpoints_mem_first e).2, rfl⟩
  have hqSecond : M.position (M.commonEdgeEndpoints e).2 ∈ M.triangle e.1.2 := by
    rw [M.triangle_eq_hull]
    exact subset_convexHull ℝ _
      ⟨_, (M.commonEdgeEndpoints_mem_second e).2, rfl⟩
  refine ⟨f, c, hf, ?_, ?_, hfirst, hsecond⟩
  · exact le_antisymm (hfirst _ hpFirst) (hsecond _ hpSecond)
  · exact le_antisymm (hfirst _ hqFirst) (hsecond _ hqSecond)

/-- The linear part of the separating affine function annihilates the common
edge direction, since both endpoints lie on its separating level. -/
theorem ArticleConformingMesh.exists_common_edge_separator_kernel
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ),
      f.linear ≠ 0 ∧
      f (M.position (M.commonEdgeEndpoints e).1) = c ∧
      f (M.position (M.commonEdgeEndpoints e).2) = c ∧
      f.linear (M.commonEdgeVector e) = 0 ∧
      (∀ x ∈ M.triangle e.1.1, f x ≤ c) ∧
      (∀ x ∈ M.triangle e.1.2, c ≤ f x) := by
  obtain ⟨f, c, hf, hp, hq, hfirst, hsecond⟩ :=
    M.exists_common_edge_separating_affine_map e
  have hmap := f.map_vadd (M.position (M.commonEdgeEndpoints e).1)
    (M.commonEdgeVector e)
  have hvadd : M.commonEdgeVector e +ᵥ
      M.position (M.commonEdgeEndpoints e).1 =
      M.position (M.commonEdgeEndpoints e).2 := by
    simp [ArticleConformingMesh.commonEdgeVector, vadd_eq_add]
  rw [hvadd] at hmap
  have hzero : f.linear (M.commonEdgeVector e) = 0 := by
    rw [hp, hq, vadd_eq_add] at hmap
    linarith
  exact ⟨f, c, hf, hp, hq, hzero, hfirst, hsecond⟩

/-- The separating affine functional orients the canonical unit normal so the
first triangle lies on its positive side and the second on its negative side.
This is the side-sign datum required by `MeshEdgeGeometry`. -/
theorem ArticleConformingMesh.exists_common_edge_frame_sides
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ) (ν : E2),
      f.linear ≠ 0 ∧
      f (M.position (M.commonEdgeEndpoints e).1) = c ∧
      f (M.position (M.commonEdgeEndpoints e).2) = c ∧
      f.linear (M.commonEdgeVector e) = 0 ∧
      (∀ x ∈ M.triangle e.1.1, f x ≤ c) ∧
      (∀ x ∈ M.triangle e.1.2, c ≤ f x) ∧
      ν = (if 0 < f.linear (quarterTurn (M.commonEdgeTangent e)) then
        -quarterTurn (M.commonEdgeTangent e) else quarterTurn (M.commonEdgeTangent e)) ∧
      ‖ν‖ = 1 ∧
      inner ℝ (M.commonEdgeTangent e) ν = 0 ∧
      (∀ x : E2, x = inner ℝ x (M.commonEdgeTangent e) • M.commonEdgeTangent e +
        inner ℝ x ν • ν) ∧
      (∀ x ∈ M.triangle e.1.1,
        0 ≤ inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) ν) ∧
      (∀ x ∈ M.triangle e.1.2,
        inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) ν ≤ 0) := by
  obtain ⟨f, c, hf, hp, hq, hker, hfirst, hsecond⟩ :=
    M.exists_common_edge_separator_kernel e
  let t := M.commonEdgeTangent e
  let Jt := quarterTurn t
  let s := f.linear Jt
  have ht : ‖t‖ = 1 := M.commonEdgeTangent_unit e
  have hft : f.linear t = 0 := by
    have hv := M.commonEdge_vector_eq_length_tangent e
    rw [hv, map_smul, smul_eq_mul] at hker
    exact (mul_eq_zero.mp hker).resolve_left (ne_of_gt (M.commonEdgeLength_pos e))
  have hs : s ≠ 0 := by
    intro hs0
    apply hf
    ext x
    have hrec := quarterTurn_frame_reconstruct (t := t) (x := x) ht
    have hlin := congrArg f.linear hrec
    simp only [map_add, map_smul, hft, zero_smul, add_zero, smul_eq_mul] at hlin
    have hs0' : f.linear (quarterTurn t) = 0 := by simpa [s, Jt] using hs0
    rw [hs0'] at hlin
    simp at hlin
    exact hlin
  let ν : E2 := if 0 < s then -Jt else Jt
  have hνunit : ‖ν‖ = 1 := by
    dsimp [ν]
    split_ifs <;> simp [Jt, norm_quarterTurn, ht]
  have htn : inner ℝ t ν = 0 := by
    dsimp [ν]
    split_ifs with hsign
    · simp [Jt, inner_neg_right, inner_quarterTurn_eq_zero]
    · simp [Jt, inner_quarterTurn_eq_zero]
  have hcoord (z : E2) : f.linear z = s * inner ℝ z Jt := by
    have hrec := quarterTurn_frame_reconstruct (t := t) (x := z) ht
    have hlin := congrArg f.linear hrec
    simp only [map_add, map_smul, hft, zero_smul, add_zero, smul_eq_mul] at hlin
    simpa [s, Jt, mul_comm] using hlin
  have hdiff (x : E2) :
      f.linear (x - M.position (M.commonEdgeEndpoints e).1) =
        f x - c := by
    have hmap := f.map_vadd (M.position (M.commonEdgeEndpoints e).1)
      (x - M.position (M.commonEdgeEndpoints e).1)
    have hvadd : (x - M.position (M.commonEdgeEndpoints e).1) +ᵥ
        M.position (M.commonEdgeEndpoints e).1 = x := by
      simp [vadd_eq_add]
    rw [hvadd, vadd_eq_add, hp] at hmap
    linarith
  refine ⟨f, c, ν, hf, hp, hq, hker, hfirst, hsecond, ?_, hνunit, htn,
    ?_, ?_, ?_⟩
  · simp [ν, s, Jt, t]
  · intro x
    by_cases hsign : 0 < s
    · simpa [ν, Jt, t, hsign, inner_neg_right] using
        (quarterTurn_frame_reconstruct (t := t) (x := x) ht)
    · simpa [ν, Jt, t, hsign, inner_neg_right] using
        (quarterTurn_frame_reconstruct (t := t) (x := x) ht)
  · intro x hx
    by_cases hspos : 0 < s
    · have hν : ν = -Jt := by simp [ν, hspos]
      have hfx : f.linear (x - M.position (M.commonEdgeEndpoints e).1) ≤ 0 := by
        rw [hdiff]
        linarith [hfirst x hx]
      have hνcoord : inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) ν =
          -inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) Jt := by
        rw [hν]
        simp [inner_neg_right]
      rw [hcoord] at hfx
      rw [hνcoord]
      nlinarith [hspos]
    · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hs
      have hν : ν = Jt := by simp [ν, hspos]
      have hfx : f.linear (x - M.position (M.commonEdgeEndpoints e).1) ≤ 0 := by
        rw [hdiff]
        linarith [hfirst x hx]
      have hνcoord : inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) ν =
          inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) Jt := by rw [hν]
      rw [hcoord] at hfx
      rw [hνcoord]
      nlinarith [hsneg]
  · intro x hx
    by_cases hspos : 0 < s
    · have hν : ν = -Jt := by simp [ν, hspos]
      have hfx : 0 ≤ f.linear (x - M.position (M.commonEdgeEndpoints e).1) := by
        rw [hdiff]
        linarith [hsecond x hx]
      have hνcoord : inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) ν =
          -inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) Jt := by
        rw [hν]
        simp [inner_neg_right]
      rw [hcoord] at hfx
      rw [hνcoord]
      nlinarith [hspos]
    · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hs
      have hν : ν = Jt := by simp [ν, hspos]
      have hfx : 0 ≤ f.linear (x - M.position (M.commonEdgeEndpoints e).1) := by
        rw [hdiff]
        linarith [hsecond x hx]
      have hνcoord : inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) ν =
          inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) Jt := by rw [hν]
      rw [hcoord] at hfx
      rw [hνcoord]
      nlinarith [hsneg]

end BenBelgacemBennequin
