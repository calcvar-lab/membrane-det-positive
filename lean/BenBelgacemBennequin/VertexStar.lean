import BenBelgacemBennequin.VertexRegularity

/-!
# The star of a vertex

Abstract data of the star of an interior vertex: finitely many closed cones
covering the plane, on each of which the cone map is linear of rank two, the
linear maps agreeing on overlaps; boundary points of the cones lie on edge
rays; each edge is bordered by one cone on each side, containing a thin
sector on that side. From these data we build a `VertexConeData`.
-/

namespace BenBelgacemBennequin

open Set Metric Filter
open scoped RealInnerProductSpace Topology

noncomputable section

structure VertexStar (κ ι : Type*) [Fintype κ] [Fintype ι] where
  cone : κ → Set E2
  L : κ → E2 →L[ℝ] E3
  cone_closed : ∀ i, IsClosed (cone i)
  cone_smul : ∀ i, ∀ x ∈ cone i, ∀ a : ℝ, 0 < a → a • x ∈ cone i
  cover : ∀ x, ∃ i, x ∈ cone i
  agree : ∀ i j x, x ∈ cone i → x ∈ cone j → L i x = L j x
  rank : ∀ i, 0 < jacobian2Linear (L i)
  inj : ∀ i j x y, x ∈ cone i → y ∈ cone j → L i x = L j y → x = y
  t : ι → E2
  n : ι → E2
  t_unit : ∀ e, ‖t e‖ = 1
  n_unit : ∀ e, ‖n e‖ = 1
  tn_orth : ∀ e, ⟪t e, n e⟫ = 0
  distinct_dirs : ∀ e e', e ≠ e' → t e ≠ t e'
  edge_rays : ∀ i, ∀ x ∈ frontier (cone i), x ≠ 0 → ∃ e, 0 < ⟪x, t e⟫ ∧ ⟪x, n e⟫ = 0
  plus : ι → κ
  minus : ι → κ
  side_slope : ℝ
  side_slope_pos : 0 < side_slope
  plus_side : ∀ e x, 0 < ⟪x, t e⟫ → 0 ≤ ⟪x, n e⟫ → ⟪x, n e⟫ ≤ side_slope * ⟪x, t e⟫ →
    x ∈ cone (plus e)
  minus_side : ∀ e x, 0 < ⟪x, t e⟫ → ⟪x, n e⟫ ≤ 0 → -(side_slope * ⟪x, t e⟫) ≤ ⟪x, n e⟫ →
    x ∈ cone (minus e)

theorem star_brokenLine_nonneg (a b : E3) {t : ℝ} (ht : 0 ≤ t) : brokenLine a b t = t • a := by
  simp [brokenLine, max_eq_right ht, max_eq_left (neg_nonpos.mpr ht)]

theorem star_brokenLine_nonpos (a b : E3) {t : ℝ} (ht : t ≤ 0) : brokenLine a b t = t • b := by
  simp [brokenLine, max_eq_left ht, max_eq_right (neg_nonneg.mpr ht), neg_smul]

namespace VertexStar

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (W : VertexStar κ ι)

/-- The cone map of the star. -/
def F (x : E2) : E3 := W.L (W.cover x).choose x

theorem F_eq {i : κ} {x : E2} (hx : x ∈ W.cone i) : W.F x = W.L i x :=
  W.agree _ i x (W.cover x).choose_spec hx

theorem F_hom (a : ℝ) (ha : 0 < a) (x : E2) : W.F (a • x) = a • W.F x := by
  obtain ⟨i, hi⟩ := W.cover x
  rw [W.F_eq (W.cone_smul i x hi a ha), W.F_eq hi, map_smul]

theorem F_cont : Continuous W.F :=
  (locallyFinite_of_finite W.cone).continuous
    (eq_univ_of_forall fun x => mem_iUnion.mpr (W.cover x)) W.cone_closed
    (fun i => (W.L i).continuous.continuousOn.congr fun x hx => W.F_eq hx)

theorem F_inj : Function.Injective W.F := by
  intro x y h
  obtain ⟨i, hi⟩ := W.cover x
  obtain ⟨j, hj⟩ := W.cover y
  rw [W.F_eq hi, W.F_eq hj] at h
  exact W.inj i j x y hi hj h

/-- A slope small enough for the sectors of distinct edges to be disjoint. -/
theorem exists_slope : ∃ τ > 0, τ ≤ W.side_slope ∧
    ∀ e e', e ≠ e' → 4 * τ ≤ ‖W.t e - W.t e'‖ := by
  classical
  obtain ⟨m, hm, hle⟩ := exists_pos_le_all
    (fun p : ι × ι => if p.1 = p.2 then 1 else ‖W.t p.1 - W.t p.2‖ / 4)
    (fun p => by
      split_ifs with h
      · exact one_pos
      · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (W.distinct_dirs _ _ h))) (by norm_num))
  refine ⟨min m W.side_slope, lt_min hm W.side_slope_pos, min_le_right _ _, fun e e' h => ?_⟩
  have := hle (e, e')
  rw [if_neg h] at this
  have := min_le_left m W.side_slope
  linarith

/-- Points of a thin sector are close to the edge direction after normalization. -/
theorem norm_unit_sub_lt {e : ι} {τ : ℝ} (hτ : 0 < τ) {x : E2} (h1 : 0 < ⟪x, W.t e⟫)
    (h2 : |⟪x, W.n e⟫| < τ * ⟪x, W.t e⟫) : ‖‖x‖⁻¹ • x - W.t e‖ < 2 * τ := by
  have hx : x ≠ 0 := fun h => by rw [h, inner_zero_left] at h1; exact lt_irrefl _ h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  apply norm_sub_lt_of_band (W.t_unit e) (W.n_unit e) (W.tn_orth e) hp hτ
  · rw [inner_smul_left]; simp only [conj_trivial]; positivity
  · rw [inner_smul_left, inner_smul_left]; simp only [conj_trivial]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hxn)]
    nlinarith [inv_pos.mpr hxn]

/-- **From the star to the vertex cone data.** -/
def toVertexConeData (τ : ℝ) (hτ : 0 < τ) (hτs : τ ≤ W.side_slope)
    (hdis : ∀ e e', e ≠ e' → 4 * τ ≤ ‖W.t e - W.t e'‖) : VertexConeData ι where
  F := W.F
  hom := W.F_hom
  cont := W.F_cont
  inj := W.F_inj
  t := W.t
  n := W.n
  t_unit := W.t_unit
  n_unit := W.n_unit
  tn_orth := W.tn_orth
  ξ := fun e => W.L (W.plus e) (W.t e)
  a := fun e => W.L (W.plus e) (W.n e)
  b := fun e => W.L (W.minus e) (W.n e)
  nplus_ne := fun e h => by
    have := W.rank (W.plus e)
    rw [← jacobian2Linear_frame _ (W.t_unit e) (W.n_unit e) (W.tn_orth e), h, norm_zero] at this
    exact lt_irrefl _ this
  nminus_ne := fun e h => by
    have ht : W.t e ∈ W.cone (W.plus e) ∩ W.cone (W.minus e) := by
      have h1 : 0 < ⟪W.t e, W.t e⟫ := by rw [real_inner_self_eq_norm_sq, W.t_unit e]; norm_num
      refine ⟨W.plus_side e _ h1 (by rw [W.tn_orth e]) ?_, W.minus_side e _ h1
        (by rw [W.tn_orth e]) ?_⟩
      · rw [W.tn_orth e]; exact mul_nonneg W.side_slope_pos.le h1.le
      · rw [W.tn_orth e]; nlinarith [W.side_slope_pos]
    have hagree := W.agree _ _ _ ht.1 ht.2
    have := W.rank (W.minus e)
    rw [← jacobian2Linear_frame _ (W.t_unit e) (W.n_unit e) (W.tn_orth e), ← hagree, h,
      norm_zero] at this
    exact lt_irrefl _ this
  τ := τ
  τ_pos := hτ
  local_form := fun e x h1 h2 => by
    have hexp := plane_orthonormal_expansion (W.t_unit e) (W.n_unit e) (W.tn_orth e) x
    have ht : W.t e ∈ W.cone (W.plus e) ∩ W.cone (W.minus e) := by
      have h1 : 0 < ⟪W.t e, W.t e⟫ := by rw [real_inner_self_eq_norm_sq, W.t_unit e]; norm_num
      refine ⟨W.plus_side e _ h1 (by rw [W.tn_orth e]) ?_, W.minus_side e _ h1
        (by rw [W.tn_orth e]) ?_⟩
      · rw [W.tn_orth e]; exact mul_nonneg W.side_slope_pos.le h1.le
      · rw [W.tn_orth e]; nlinarith [W.side_slope_pos]
    have hagree := W.agree _ _ _ ht.1 ht.2
    have h2' := abs_lt.mp h2
    simp only [edgeCone, vcoord]
    rcases le_total 0 ⟪x, W.n e⟫ with hn | hn
    · rw [W.F_eq (W.plus_side e x h1 hn (by nlinarith)), star_brokenLine_nonneg _ _ hn]
      conv_lhs => rw [hexp]
      rw [map_add, map_smul, map_smul]
    · rw [W.F_eq (W.minus_side e x h1 hn (by nlinarith)), star_brokenLine_nonpos _ _ hn]
      conv_lhs => rw [hexp]
      rw [map_add, map_smul, map_smul, ← hagree]
  sectors_disjoint := fun e e' hne x h1 h2 ⟨h1', h2'⟩ => by
    have d1 := W.norm_unit_sub_lt hτ h1 h2
    have d2 := W.norm_unit_sub_lt hτ h1' h2'
    have := hdis e e' hne
    have htri := norm_sub_le_norm_sub_add_norm_sub (W.t e) (‖x‖⁻¹ • x) (W.t e')
    rw [norm_sub_rev (W.t e) (‖x‖⁻¹ • x)] at htri
    linarith
  smooth_off_edges := fun x hx hoff => by
    obtain ⟨i, hi⟩ := W.cover x
    have hint : x ∈ interior (W.cone i) := by
      by_contra hni
      have hfr : x ∈ frontier (W.cone i) := ⟨subset_closure hi, hni⟩
      obtain ⟨e, he1, he2⟩ := W.edge_rays i x hfr hx
      exact hoff e ⟨he1, he2⟩
    have heq : W.F =ᶠ[𝓝 x] W.L i := by
      filter_upwards [isOpen_interior.mem_nhds hint] with y hy
      exact W.F_eq (interior_subset hy)
    exact (W.L i).contDiff.contDiffAt.congr_of_eventuallyEq heq
  jac_off_edges := fun x hx hoff => by
    obtain ⟨i, hi⟩ := W.cover x
    have hint : x ∈ interior (W.cone i) := by
      by_contra hni
      have hfr : x ∈ frontier (W.cone i) := ⟨subset_closure hi, hni⟩
      obtain ⟨e, he1, he2⟩ := W.edge_rays i x hfr hx
      exact hoff e ⟨he1, he2⟩
    have heq : W.F =ᶠ[𝓝 x] W.L i := by
      filter_upwards [isOpen_interior.mem_nhds hint] with y hy
      exact W.F_eq (interior_subset hy)
    unfold jacobian2
    rw [heq.fderiv_eq, (W.L i).fderiv]
    exact W.rank i

end VertexStar

end

end BenBelgacemBennequin
