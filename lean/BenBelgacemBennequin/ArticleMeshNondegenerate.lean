import BenBelgacemBennequin.ArticleConformingMesh
import BenBelgacemBennequin.PlaneConeGeometry

/-! A triangle in the article mesh contains a ball, hence its three labeled
vertices cannot be collinear. This is the rank-two fact needed by the fan and
edge constructions. -/
namespace BenBelgacemBennequin

open Set
open Homogenization
open scoped RealInnerProductSpace

private def affineDetLine (u a : E2) : Set E2 :=
  {x | det2 u (x - a) = 0}

private theorem det2_add_right' (u w z : E2) :
    det2 u (w + z) = det2 u w + det2 u z := by
  simp only [det2, PiLp.add_apply]
  ring

private theorem det2_smul_right' (u : E2) (r : ℝ) (w : E2) :
    det2 u (r • w) = r * det2 u w := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem convex_affineDetLine (u a : E2) : Convex ℝ (affineDetLine u a) := by
  intro x hx y hy α β hα hβ hsum
  change det2 u (x - a) = 0 at hx
  change det2 u (y - a) = 0 at hy
  change det2 u (α • x + β • y - a) = 0
  calc
    det2 u (α • x + β • y - a) =
        det2 u (α • (x - a) + β • (y - a)) := by
          congr 1
          calc
            α • x + β • y - a = α • x + β • y - (α + β) • a := by
              rw [hsum]
              simp
            _ = α • (x - a) + β • (y - a) := by module
    _ = α * det2 u (x - a) + β * det2 u (y - a) := by
      rw [det2_add_right', det2_smul_right', det2_smul_right']
    _ = 0 := by rw [hx, hy]; ring

private theorem det2_quarterTurn_eq_norm_sq (u : E2) :
    det2 u (quarterTurn u) = ‖u‖ ^ 2 := by
  rw [norm_sq_plane]
  simp [det2, quarterTurn_apply_zero, quarterTurn_apply_one]
  ring

/-- Every labeled cell of an `ArticleConformingMesh` has nonzero determinant.
The proof uses only the ball-in-triangle hypothesis and injectivity of the
vertex positions. -/
theorem ArticleConformingMesh.cell_det2_ne_zero
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (i : Fin n) {a b c : Fin m}
    (ha : a ∈ M.cells i) (hb : b ∈ M.cells i) (hc : c ∈ M.cells i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det2 (M.position b - M.position a) (M.position c - M.position a) ≠ 0 := by
  classical
  let u := M.position b - M.position a
  let v := M.position c - M.position a
  intro hdet
  have hu : u ≠ 0 := by
    dsimp [u]
    intro h
    apply hab
    exact (M.position_injective (sub_eq_zero.mp h)).symm
  have hvline : det2 u v = 0 := by simpa [u, v] using hdet
  obtain ⟨z, r, hr, hball⟩ := M.triangle_contains_ball i
  have hztri : z ∈ M.triangle i := hball (Metric.mem_ball_self hr)
  have hline_a : M.position a ∈ affineDetLine u (M.position a) := by
    simp [affineDetLine, det2]
  have hline_b : M.position b ∈ affineDetLine u (M.position a) := by
    change det2 u (M.position b - M.position a) = 0
    rw [show M.position b - M.position a = u by rfl]
    simp only [det2]
    ring
  have hline_c : M.position c ∈ affineDetLine u (M.position a) := by
    change det2 u (M.position c - M.position a) = 0
    simpa [u, v] using hvline
  have hverts : M.position '' (↑(M.cells i) : Set (Fin m)) ⊆
      affineDetLine u (M.position a) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := hx
    have hdabc : d = a ∨ d = b ∨ d = c := by
      have hsub : ({a, b, c} : Finset (Fin m)) ⊆ M.cells i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard : ({a, b, c} : Finset (Fin m)).card = 3 := by
        simp [hab, hac, hbc]
      have hEq : ({a, b, c} : Finset (Fin m)) = M.cells i :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard, M.cells_card])
      have : d ∈ ({a, b, c} : Finset (Fin m)) := by simpa [hEq] using hd
      simpa using this
    rcases hdabc with rfl | rfl | rfl
    · exact hline_a
    · exact hline_b
    · exact hline_c
  have htriangle_line : M.triangle i ⊆ affineDetLine u (M.position a) := by
    rw [M.triangle_eq_hull i]
    exact convexHull_min hverts (convex_affineDetLine u (M.position a))
  have hzline := htriangle_line hztri
  have hquarter : quarterTurn u ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    rw [norm_quarterTurn] at hnorm
    exact hu (norm_eq_zero.mp (by simpa using hnorm))
  let t : ℝ := r / (2 * ‖quarterTurn u‖)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hquarter))
  let z' := z + t • quarterTurn u
  have hz'ball : z' ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [z']
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    have hcancel : r / (2 * ‖quarterTurn u‖) * ‖quarterTurn u‖ = r / 2 := by
      field_simp
    rw [hcancel]
    linarith
  have hz'tri : z' ∈ M.triangle i := hball hz'ball
  have hz'line := htriangle_line hz'tri
  have hdiff : det2 u (z' - M.position a) - det2 u (z - M.position a) = 0 := by
    rw [show det2 u (z' - M.position a) = 0 from hz'line,
      show det2 u (z - M.position a) = 0 from hzline]
    ring
  have hdiff' : t * det2 u (quarterTurn u) = 0 := by
    dsimp [z'] at hdiff
    rw [show z + t • quarterTurn u - M.position a =
      (z - M.position a) + t • quarterTurn u by module] at hdiff
    rw [det2_add_right', det2_smul_right'] at hdiff
    linarith
  have hnormsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [det2_quarterTurn_eq_norm_sq] at hdiff'
  exact (ne_of_gt (mul_pos ht hnormsq)) hdiff'

end BenBelgacemBennequin
