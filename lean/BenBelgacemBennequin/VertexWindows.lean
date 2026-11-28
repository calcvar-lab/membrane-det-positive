import BenBelgacemBennequin.VertexCone

/-!
# Windows at a vertex

Geometry of the unit circle around an edge direction and the window
injectivity of the smoothed vertex cone, parametrized by the slope
`u = ⟨p, n⟩ / ⟨p, t⟩`.
-/

namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

theorem inner_coords_plane (w v : E2) : ⟪w, v⟫ = w 0 * v 0 + w 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

/-- Expansion in an orthonormal frame of the plane. -/
theorem plane_orthonormal_expansion {t n : E2} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : ⟪t, n⟫ = 0) (x : E2) : x = ⟪x, t⟫ • t + ⟪x, n⟫ • n := by
  set w := x - ⟪x, t⟫ • t - ⟪x, n⟫ • n with hw
  have hnt : ⟪n, t⟫ = 0 := by rw [real_inner_comm]; exact htn
  have hwt : ⟪w, t⟫ = 0 := by
    rw [hw, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, ht, hnt]; simp
  have hwn : ⟪w, n⟫ = 0 := by
    rw [hw, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hn, htn]; simp
  have hd := frame_det_sq ht hn htn
  rw [inner_coords_plane] at hwt hwn
  have h0 : w 0 * (t 0 * n 1 - t 1 * n 0) = 0 := by linear_combination n 1 * hwt - t 1 * hwn
  have h1 : w 1 * (t 0 * n 1 - t 1 * n 0) = 0 := by linear_combination t 0 * hwn - n 0 * hwt
  have hdet : t 0 * n 1 - t 1 * n 0 ≠ 0 := fun h => by rw [h] at hd; norm_num at hd
  have hw0 : w = 0 := by
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_right hdet
    · exact (mul_eq_zero.mp h1).resolve_right hdet
  rw [hw] at hw0
  rw [← sub_eq_zero, show x - (⟪x, t⟫ • t + ⟪x, n⟫ • n) = x - ⟪x, t⟫ • t - ⟪x, n⟫ • n by abel]
  exact hw0

theorem norm_sq_orthonormal {t n : E2} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : ⟪t, n⟫ = 0) (x : E2) : ‖x‖ ^ 2 = ⟪x, t⟫ ^ 2 + ⟪x, n⟫ ^ 2 := by
  have e := plane_orthonormal_expansion ht hn htn x
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [e]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- Points of the circle in a band are close to the edge direction. -/
theorem norm_sub_lt_of_band {t n p : E2} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0)
    (hp : ‖p‖ = 1) {c : ℝ} (hc : 0 < c) (h1 : 0 < ⟪p, t⟫) (h2 : |⟪p, n⟫| < c * ⟪p, t⟫) :
    ‖p - t‖ < 2 * c := by
  have hs := norm_sq_orthonormal ht hn htn p
  rw [hp] at hs
  have hpt : ⟪p, t⟫ ≤ 1 := by nlinarith [sq_nonneg ⟪p, n⟫]
  have hd : ‖p - t‖ ^ 2 = 2 - 2 * ⟪p, t⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, ht, real_inner_comm t p]
    ring
  have h2' : ⟪p, n⟫ ^ 2 < c ^ 2 := by
    have := abs_lt.mp h2
    nlinarith
  have hlt : ‖p - t‖ ^ 2 < (2 * c) ^ 2 := by
    rw [hd]; nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hlt

/-- Points of the circle near the edge direction lie well inside the sector. -/
theorem window_coords {t n p : E2} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0)
    (hp : ‖p‖ = 1) {β : ℝ} (hβ : β ≤ 1 / 2) (hpt : ‖p - t‖ ≤ β) :
    7 / 8 ≤ ⟪p, t⟫ ∧ |⟪p, n⟫| ≤ β := by
  have hd : ‖p - t‖ ^ 2 = 2 - 2 * ⟪p, t⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, ht, real_inner_comm t p]
    ring
  refine ⟨by nlinarith [norm_nonneg (p - t)], ?_⟩
  have : ⟪p, n⟫ = ⟪p - t, n⟫ := by rw [inner_sub_left, htn, sub_zero]
  rw [this]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hn, mul_one]; exact hpt)

namespace VertexConeData

variable {ι : Type*} [Fintype ι] (V : VertexConeData ι)

/-- Inverse of the vertex coordinates of edge `e`. -/
def vinv (e : ι) (y : ℝ × ℝ) : E2 := y.1 • V.t e + y.2 • V.n e

theorem vcoord_vinv (e : ι) (y : ℝ × ℝ) : vcoord (V.t e) (V.n e) (V.vinv e y) = y := by
  have hnt : ⟪V.n e, V.t e⟫ = 0 := by rw [real_inner_comm]; exact V.tn_orth e
  simp only [vcoord, vinv, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
    V.t_unit e, V.n_unit e, V.tn_orth e, hnt]
  simp

/-- The edge cone is injective near the edge, hence has no fold. -/
theorem no_fold (e : ι) : ∀ κ : ℝ, 0 < κ → cross (V.ξ e) (V.b e) ≠ -(κ • cross (V.ξ e) (V.a e)) := by
  have hξ : V.ξ e ≠ 0 := fun h => V.nplus_ne e (by rw [h]; simp [cross])
  set r := min (1 / 2) (V.τ / 4) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by linarith [V.τ_pos])
  apply no_fold_of_injOn hξ hr0
  intro y hy z hz hyz
  have hsec : ∀ w ∈ ball ((1 : ℝ), (0 : ℝ)) r,
      edgeCone (V.ξ e) (V.a e) (V.b e) w = V.F (V.vinv e w) := by
    intro w hw
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hw
    have h1 := (max_lt_iff.mp hw).1
    have h2 := (max_lt_iff.mp hw).2
    have hw1 : 1 / 2 < w.1 := by
      have := abs_lt.mp h1; linarith [min_le_left (1 / 2 : ℝ) (V.τ / 4)]
    have hw2 : |w.2| < V.τ / 4 := h2.trans_le (min_le_right _ _)
    have hc := V.vcoord_vinv e w
    have hc1 : ⟪V.vinv e w, V.t e⟫ = w.1 := congrArg Prod.fst hc
    have hc2 : ⟪V.vinv e w, V.n e⟫ = w.2 := congrArg Prod.snd hc
    have hs1 : 0 < ⟪V.vinv e w, V.t e⟫ := by rw [hc1]; linarith
    have hs2 : |⟪V.vinv e w, V.n e⟫| < V.τ * ⟪V.vinv e w, V.t e⟫ := by
      rw [hc1, hc2]; nlinarith [V.τ_pos]
    rw [V.local_form e (V.vinv e w) hs1 hs2, hc]
  rw [hsec y hy, hsec z hz] at hyz
  have := congrArg (vcoord (V.t e) (V.n e)) (V.inj hyz)
  rwa [V.vcoord_vinv, V.vcoord_vinv] at this

end VertexConeData

end

end BenBelgacemBennequin
