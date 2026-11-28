import BenBelgacemBennequin.ArticleConformingMesh
import BenBelgacemBennequin.EuclideanPlane
import BenBelgacemBennequin.SeparatingNormal

/-! Unit edge frames attached canonically to the common-edge labels of an
article mesh. -/
namespace BenBelgacemBennequin

open Homogenization
open scoped RealInnerProductSpace

noncomputable section

/-- The oriented chord determined by the canonical endpoint order. -/
def ArticleConformingMesh.commonEdgeVector
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : E2 :=
  M.position (M.commonEdgeEndpoints e).2 - M.position (M.commonEdgeEndpoints e).1

/-- Euclidean length of a common mesh edge. -/
def ArticleConformingMesh.commonEdgeLength
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : ℝ := ‖M.commonEdgeVector e‖

/-- Unit tangent in canonical endpoint order. -/
def ArticleConformingMesh.commonEdgeTangent
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : E2 := unitDirection (M.commonEdgeVector e)

/-- Counterclockwise unit normal to the canonical edge tangent. -/
def ArticleConformingMesh.commonEdgeNormal
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : E2 := quarterTurn (M.commonEdgeTangent e)

theorem ArticleConformingMesh.commonEdgeVector_ne_zero
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : M.commonEdgeVector e ≠ 0 := by
  intro h
  apply (M.commonEdgeEndpoints_spec e).1
  exact (M.position_injective (sub_eq_zero.mp h)).symm

theorem ArticleConformingMesh.commonEdgeLength_pos
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : 0 < M.commonEdgeLength e :=
  norm_pos_iff.mpr (M.commonEdgeVector_ne_zero e)

theorem ArticleConformingMesh.commonEdge_vector_eq_length_tangent
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    M.commonEdgeVector e = M.commonEdgeLength e • M.commonEdgeTangent e := by
  simp only [commonEdgeLength, commonEdgeTangent, unitDirection, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (M.commonEdgeVector_ne_zero e))]
  simp

theorem ArticleConformingMesh.commonEdgeTangent_unit
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : ‖M.commonEdgeTangent e‖ = 1 :=
  norm_unitDirection (M.commonEdgeVector_ne_zero e)

theorem ArticleConformingMesh.commonEdgeNormal_unit
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : ‖M.commonEdgeNormal e‖ = 1 := by
  rw [commonEdgeNormal, norm_quarterTurn]
  exact M.commonEdgeTangent_unit e

theorem inner_quarterTurn_eq_zero (x : E2) :
    inner ℝ x (quarterTurn x) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, quarterTurn_apply_zero, quarterTurn_apply_one]
  ring

/-- The tangent and its quarter turn form a positively oriented orthonormal
basis, so their inner-product coordinates reconstruct every plane vector. -/
theorem quarterTurn_frame_reconstruct {t x : E2} (ht : ‖t‖ = 1) :
    x = inner ℝ x t • t + inner ℝ x (quarterTurn t) • quarterTurn t := by
  have hsum : t 0 ^ 2 + t 1 ^ 2 = 1 := by
    have hnorm := norm_sq_plane t
    rw [ht] at hnorm
    nlinarith
  ext i
  fin_cases i
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      quarterTurn_apply_zero, quarterTurn_apply_one]
    have hmul := congrArg (fun y : ℝ => y * x 0) hsum
    nlinarith [hmul]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      quarterTurn_apply_zero, quarterTurn_apply_one]
    have hmul := congrArg (fun y : ℝ => y * x 1) hsum
    nlinarith [hmul]

theorem ArticleConformingMesh.commonEdgeTangent_normal_orthogonal
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    inner ℝ (M.commonEdgeTangent e) (M.commonEdgeNormal e) = 0 := by
  change inner ℝ (M.commonEdgeTangent e)
    (quarterTurn (M.commonEdgeTangent e)) = 0
  exact inner_quarterTurn_eq_zero _

theorem ArticleConformingMesh.commonEdge_frame_reconstruct
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) (x : E2) :
    x = M.position (M.commonEdgeEndpoints e).1 +
      inner ℝ (x - M.position (M.commonEdgeEndpoints e).1)
        (M.commonEdgeTangent e) • M.commonEdgeTangent e +
      inner ℝ (x - M.position (M.commonEdgeEndpoints e).1)
        (M.commonEdgeNormal e) • M.commonEdgeNormal e := by
  have h := quarterTurn_frame_reconstruct (t := M.commonEdgeTangent e)
    (x := x - M.position (M.commonEdgeEndpoints e).1) (M.commonEdgeTangent_unit e)
  have h' := congrArg (fun y : E2 => M.position (M.commonEdgeEndpoints e).1 + y) h
  simp only [commonEdgeNormal]
  rw [add_assoc]
  rw [show M.position (M.commonEdgeEndpoints e).1 +
    (x - M.position (M.commonEdgeEndpoints e).1) = x by abel] at h'
  exact h'

end

end BenBelgacemBennequin
