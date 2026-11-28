import BenBelgacemBennequin.VertexInjectivity
import BenBelgacemBennequin.VertexSmoothing

/-!
# Regularity of the smoothed vertex cone and the vertex lemma at a mesh vertex

The vertex cone after edge smoothing is C¹ with positive Jacobian away from
the vertex; combined with its injectivity, the vertex smoothing lemma applies.
-/

namespace BenBelgacemBennequin

open Set Metric Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace VertexConeData

variable {ι : Type*} [Fintype ι] (V : VertexConeData ι)

theorem isOpen_sector (e : ι) :
    IsOpen {x : E2 | 0 < ⟪x, V.t e⟫ ∧ |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫} := by
  have h1 : Continuous fun x : E2 => ⟪x, V.t e⟫ := continuous_id.inner continuous_const
  have h2 : Continuous fun x : E2 => ⟪x, V.n e⟫ := continuous_id.inner continuous_const
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2.abs (continuous_const.mul h1))

theorem contDiffAt_edgeMap {c : ℝ} (hc : 0 < c) (e : ι) {y : ℝ × ℝ} (hy : 0 < y.1) :
    ContDiffAt ℝ 1 (V.edgeMap c e) y := by
  have hf1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => c * z.1) y :=
    contDiffAt_const.mul contDiffAt_fst
  have hq : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.2 / (c * z.1)) y :=
    contDiffAt_snd.div hf1 (by positivity)
  exact (contDiffAt_fst.smul contDiffAt_const).add
    (hf1.smul ((contDiff_edgeProfile (V.a e) (V.b e)).contDiffAt.comp y hq))

theorem contDiff_vcoord (t n : E2) : ContDiff ℝ 1 (vcoord t n) :=
  (contDiff_id.inner ℝ contDiff_const).prodMk (contDiff_id.inner ℝ contDiff_const)

/-- Near a point of no sector, the smoothed cone is the cone. -/
theorem smoothed_eventuallyEq_F {c : ℝ} (hc : 0 < c) (hcτ : c < V.τ) {x : E2} (hx : x ≠ 0)
    (h : ∀ e, ¬ (0 < ⟪x, V.t e⟫ ∧ |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫)) :
    V.smoothed c =ᶠ[𝓝 x] V.F := by
  have hK : ∀ e, ∀ᶠ y in 𝓝 x, ¬ (0 ≤ ⟪y, V.t e⟫ ∧ |⟪y, V.n e⟫| ≤ c * ⟪y, V.t e⟫) := by
    intro e
    have h1 : Continuous fun x : E2 => ⟪x, V.t e⟫ := continuous_id.inner continuous_const
    have h2 : Continuous fun x : E2 => ⟪x, V.n e⟫ := continuous_id.inner continuous_const
    have hcl : IsClosed {y : E2 | 0 ≤ ⟪y, V.t e⟫ ∧ |⟪y, V.n e⟫| ≤ c * ⟪y, V.t e⟫} :=
      (isClosed_le continuous_const h1).inter (isClosed_le h2.abs (continuous_const.mul h1))
    apply hcl.isOpen_compl.mem_nhds
    rintro ⟨hx1, hx2⟩
    rcases hx1.lt_or_eq with hx1 | hx1
    · exact h e ⟨hx1, hx2.trans_lt (mul_lt_mul_of_pos_right hcτ hx1)⟩
    · rw [← hx1, mul_zero, abs_nonpos_iff] at hx2
      apply hx
      rw [plane_orthonormal_expansion (V.t_unit e) (V.n_unit e) (V.tn_orth e) x, ← hx1, hx2]
      simp
  filter_upwards [eventually_all.mpr hK] with y hy
  unfold smoothed
  rw [Finset.sum_eq_zero fun e _ => V.corr_eq_zero_of_not_band hc fun hb =>
    hy e ⟨hb.1.le, hb.2.le⟩, add_zero]

theorem smoothed_eventuallyEq_sector {c : ℝ} (hc : 0 < c) (hcτ : c ≤ V.τ) {e : ι} {x : E2}
    (h1 : 0 < ⟪x, V.t e⟫) (h2 : |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫) :
    V.smoothed c =ᶠ[𝓝 x] fun y => V.edgeMap c e (vcoord (V.t e) (V.n e) y) := by
  filter_upwards [(V.isOpen_sector e).mem_nhds ⟨h1, h2⟩] with y hy
  exact V.smoothed_eq_on_sector hc hcτ hy.1 hy.2

theorem contDiffAt_smoothed {c : ℝ} (hc : 0 < c) (hcτ : c < V.τ) {x : E2} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (V.smoothed c) x := by
  by_cases hs : ∃ e, 0 < ⟪x, V.t e⟫ ∧ |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫
  · obtain ⟨e, h1, h2⟩ := hs
    exact ((V.contDiffAt_edgeMap hc e (by simpa [vcoord] using h1)).comp x
      (contDiff_vcoord (V.t e) (V.n e)).contDiffAt).congr_of_eventuallyEq
        (V.smoothed_eventuallyEq_sector hc hcτ.le h1 h2)
  · push Not at hs
    have hoff : ∀ e, ¬ (0 < ⟪x, V.t e⟫ ∧ ⟪x, V.n e⟫ = 0) := fun e ⟨h1, h2⟩ =>
      (not_lt.mpr (hs e h1)) (by rw [h2, abs_zero]; exact mul_pos V.τ_pos h1)
    exact (V.smooth_off_edges x hx hoff).congr_of_eventuallyEq
      (V.smoothed_eventuallyEq_F hc hcτ hx fun e ⟨h1, h2⟩ => not_lt.mpr (hs e h1) h2)

theorem jacobian2_smoothed_pos {c : ℝ} (hc : 0 < c) (hcτ : c < V.τ)
    (hcK : ∀ e, c * ((‖V.a e‖ + ‖V.b e‖) / 4 * (‖V.a e‖ + ‖V.b e‖) * ‖V.edgeNu e‖) ≤
      V.edgeMu e / 2) {x : E2} (hx : x ≠ 0) : 0 < jacobian2 (V.smoothed c) x := by
  by_cases hs : ∃ e, 0 < ⟪x, V.t e⟫ ∧ |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫
  · obtain ⟨e, h1, h2⟩ := hs
    have heq := V.smoothed_eventuallyEq_sector hc hcτ.le h1 h2
    have hj : jacobian2 (V.smoothed c) x =
        jacobian2 (fun y => (0 : E3) + V.edgeMap c e (edgeChart 0 (V.t e) (V.n e) y)) x := by
      unfold jacobian2
      rw [heq.fderiv_eq]
      congr 2
      funext y; simp [edgeChart, vcoord]
    set y := edgeChart 0 (V.t e) (V.n e) x
    have hy1 : 0 < y.1 := by simpa [y, edgeChart] using h1
    have hfpos : 0 < (fun s => c * s) y.1 := by simp only; positivity
    have hd1 := hasDerivAt_edgeSmooth_fst (V.ξ e) (V.a e) (V.b e) (x₂ := y.2) hfpos
      ((hasDerivAt_id y.1).const_mul c)
    have hd2 := hasDerivAt_edgeSmooth_snd (V.ξ e) (V.a e) (V.b e) (x₂ := y.2) hfpos
    rw [hj, jacobian2_edgeChart (V.t_unit e) (V.n_unit e) (V.tn_orth e)
      ((V.contDiffAt_edgeMap hc e hy1).differentiableAt one_ne_zero) hd1 hd2]
    have hb := inner_cross_edgeSmooth_ge (V.ξ e) (V.a e) (V.b e) (V.edgeNu e)
      (min_le_left _ _) (min_le_right _ _) (c * 1) (y.2 / (c * y.1))
    rw [mul_one, abs_of_pos hc] at hb
    have hpos : 0 < ⟪cross (V.ξ e + c • (edgeProfile (V.a e) (V.b e) (y.2 / (c * y.1)) -
        (y.2 / (c * y.1)) • edgeProfileDeriv (V.a e) (V.b e) (y.2 / (c * y.1))))
        (edgeProfileDeriv (V.a e) (V.b e) (y.2 / (c * y.1))), V.edgeNu e⟫ := by
      have := hcK e; have := V.edgeMu_pos e; change V.edgeMu e - _ ≤ _ at hb; linarith
    apply norm_pos_iff.mpr
    intro h0
    simp only [mul_one] at h0
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  · push Not at hs
    have hoff : ∀ e, ¬ (0 < ⟪x, V.t e⟫ ∧ ⟪x, V.n e⟫ = 0) := fun e ⟨h1, h2⟩ =>
      (not_lt.mpr (hs e h1)) (by rw [h2, abs_zero]; exact mul_pos V.τ_pos h1)
    have heq := V.smoothed_eventuallyEq_F hc hcτ hx fun e ⟨h1, h2⟩ => not_lt.mpr (hs e h1) h2
    unfold jacobian2
    rw [heq.fderiv_eq]
    exact V.jac_off_edges x hx hoff

/-- **Vertex lemma at a mesh vertex.** For every small enough width
constant `c`, after edge smoothing with homogeneous width `c x₁` the vertex
cone is replaced near the vertex by a linear map, with uniform Jacobian and
gradient bounds, without change outside any prescribed ball. -/
theorem exists_vertex_smoothing_after_edges :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → c < V.τ ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ F : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
        (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
        (∀ x, R ≤ ‖x‖ → F x = V.smoothed c x) ∧
        (∀ x, δ ≤ jacobian2 F x) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C) := by
  obtain ⟨c₀, hc₀, hinj⟩ := V.exists_smoothed_injective
  obtain ⟨c₁, hc₁, hc₁le⟩ := exists_pos_le_all
    (fun e => V.edgeMu e / (2 * ((‖V.a e‖ + ‖V.b e‖) / 4 * (‖V.a e‖ + ‖V.b e‖) *
      ‖V.edgeNu e‖) + 1))
    (fun e => div_pos (V.edgeMu_pos e) (by positivity))
  refine ⟨min (min c₀ (V.τ / 2)) c₁, lt_min (lt_min hc₀ (by linarith [V.τ_pos])) hc₁, ?_⟩
  intro c hc hcle
  have hcτ : c < V.τ := (hcle.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt
    (by linarith [V.τ_pos])
  have hcK : ∀ e, c * ((‖V.a e‖ + ‖V.b e‖) / 4 * (‖V.a e‖ + ‖V.b e‖) * ‖V.edgeNu e‖) ≤
      V.edgeMu e / 2 := by
    intro e
    have h := (hcle.trans (min_le_right (min c₀ (V.τ / 2)) c₁)).trans (hc₁le e)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [V.edgeMu_pos e, norm_nonneg (V.edgeNu e), norm_nonneg (V.a e),
      norm_nonneg (V.b e)]
  refine ⟨hcτ, ?_⟩
  exact exists_vertex_smoothing (fun r hr x => V.smoothed_smul hc hr x)
    (fun x hx => V.contDiffAt_smoothed hc hcτ hx)
    (fun x hx => V.jacobian2_smoothed_pos hc hcτ hcK hx) one_pos
    ((hinj c hc (hcle.trans ((min_le_left _ _).trans (min_le_left _ _)))).injOn)

end VertexConeData

end

end BenBelgacemBennequin
