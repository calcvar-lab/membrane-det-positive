import BenBelgacemBennequin.VertexWindows

/-!
# Injectivity of the smoothed vertex cone (Step 6 of the repaired edge proof)

For `c` small enough, the vertex cone after edge smoothing with homogeneous
width `c x₁` is injective.
-/

namespace BenBelgacemBennequin

open Set Metric Real
open scoped RealInnerProductSpace

noncomputable section

theorem inner_cross_left_self (u v : E3) : ⟪cross u v, u⟫ = 0 := by
  have h := dot_self_cross (WithLp.ofLp u) (WithLp.ofLp v)
  simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simpa [dotProduct_comm] using h

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le_all {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : ∀ e, 0 < q e) :
    ∃ m > 0, ∀ e, m ≤ q e := by
  have hs : 0 ≤ ∑ e, (q e)⁻¹ := Finset.sum_nonneg fun e _ => (inv_pos.mpr (hq e)).le
  have hs1 : 0 < ∑ e, (q e)⁻¹ + 1 := by linarith
  refine ⟨(∑ e, (q e)⁻¹ + 1)⁻¹, inv_pos.mpr hs1, fun e => ?_⟩
  have h1 : (q e)⁻¹ ≤ ∑ e, (q e)⁻¹ :=
    Finset.single_le_sum (fun e _ => (inv_pos.mpr (hq e)).le) (Finset.mem_univ e)
  rw [inv_le_comm₀ hs1 (hq e)]
  linarith

theorem angleDirection_injOn_Ico : InjOn angleDirection (Ico 0 (2 * π)) := by
  intro a ha b hb h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp ((angleDirection_eq_iff_exp_eq a b).mp h)
  have hlo : (-1 : ℝ) < k := by
    by_contra hc; push Not at hc; nlinarith [ha.1, ha.2, hb.1, hb.2, pi_pos]
  have hhi : (k : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith [ha.1, ha.2, hb.1, hb.2, pi_pos]
  have hk0 : k = 0 := by
    have h1 : -1 < k := by exact_mod_cast hlo
    have h2 : k < 1 := by exact_mod_cast hhi
    omega
  rw [hk, hk0]; simp

namespace VertexConeData

variable {ι : Type*} [Fintype ι] (V : VertexConeData ι)

/-- The smoothed edge cone on the line `x₁ = 1`. -/
def slopeCurve (c : ℝ) (e : ι) (u : ℝ) : E3 := V.edgeMap c e (1, u)

theorem hasDerivAt_slopeCurve {c : ℝ} (hc : 0 < c) (e : ι) (u : ℝ) :
    HasDerivAt (V.slopeCurve c e) (edgeProfileDeriv (V.a e) (V.b e) (u / c)) u := by
  have h := hasDerivAt_edgeSmooth_snd (V.ξ e) (V.a e) (V.b e) (f := fun s => c * s)
    (x₁ := 1) (x₂ := u) (by simpa using hc)
  unfold slopeCurve edgeMap
  convert h using 1 <;> first | rfl | simp

theorem slopeCurve_eq (c : ℝ) (e : ι) (u : ℝ) :
    V.slopeCurve c e u = V.ξ e + c • edgeProfile (V.a e) (V.b e) (u / c) := by
  simp [slopeCurve, edgeMap, edgeSmooth]

theorem norm_brokenLine_le (a b : E3) (u : ℝ) : ‖brokenLine a b u‖ ≤ |u| * (‖a‖ + ‖b‖) := by
  unfold brokenLine
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left 0 u), abs_of_nonneg (le_max_left 0 (-u))]
  have h1 : max 0 u ≤ |u| := max_le (abs_nonneg u) (le_abs_self u)
  have h2 : max 0 (-u) ≤ |u| := max_le (abs_nonneg u) (neg_le_abs u)
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem norm_slopeCurve_sub_le {c : ℝ} (hc : 0 < c) (e : ι) (u : ℝ) :
    ‖V.slopeCurve c e u - V.ξ e‖ ≤ (c / 4 + |u|) * (‖V.a e‖ + ‖V.b e‖) := by
  rw [slopeCurve_eq, add_sub_cancel_left]
  have hsplit : c • edgeProfile (V.a e) (V.b e) (u / c) =
      c • (edgeProfile (V.a e) (V.b e) (u / c) - brokenLine (V.a e) (V.b e) (u / c)) +
        brokenLine (V.a e) (V.b e) u := by
    rw [smul_sub, ← brokenLine_smul hc, mul_div_cancel₀ _ hc.ne']; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have h1 := norm_edgeProfile_sub_brokenLine_le (V.a e) (V.b e) (u / c)
  have h2 := norm_brokenLine_le (V.a e) (V.b e) u
  nlinarith [norm_nonneg (V.a e), norm_nonneg (V.b e)]

/-- The normal used in the window of edge `e`. -/
def edgeNu (e : ι) : E3 :=
  unitDirection (cross (V.ξ e) (V.a e)) + unitDirection (cross (V.ξ e) (V.b e))

/-- The positivity constant of edge `e`. -/
def edgeMu (e : ι) : ℝ :=
  min ⟪cross (V.ξ e) (V.a e), V.edgeNu e⟫ ⟪cross (V.ξ e) (V.b e), V.edgeNu e⟫

theorem edgeMu_pos (e : ι) : 0 < V.edgeMu e := by
  obtain ⟨-, h1, h2⟩ := foldNormal_pos (V.nplus_ne e) (V.nminus_ne e) (V.no_fold e)
  exact lt_min h1 h2

theorem edgeNu_orth (e : ι) : ⟪V.edgeNu e, V.ξ e⟫ = 0 := by
  simp only [edgeNu, unitDirection, inner_add_left, inner_smul_left, inner_cross_left_self,
    mul_zero, add_zero]

theorem cross_slopeCurve_ge {c : ℝ} (hc : 0 < c) (e : ι)
    (hcK : c * ((‖V.a e‖ + ‖V.b e‖) / 4 * (‖V.a e‖ + ‖V.b e‖) * ‖V.edgeNu e‖) ≤
      V.edgeMu e / 2) (u : ℝ) :
    V.edgeMu e / 2 ≤ ⟪cross (V.slopeCurve c e u)
      (edgeProfileDeriv (V.a e) (V.b e) (u / c)), V.edgeNu e⟫ := by
  have h := inner_cross_edgeSmooth_ge (V.ξ e) (V.a e) (V.b e) (V.edgeNu e)
    (min_le_left _ _) (min_le_right _ _) c (u / c)
  have heq : cross (V.ξ e + c • (edgeProfile (V.a e) (V.b e) (u / c) -
      (u / c) • edgeProfileDeriv (V.a e) (V.b e) (u / c)))
        (edgeProfileDeriv (V.a e) (V.b e) (u / c)) =
      cross (V.slopeCurve c e u) (edgeProfileDeriv (V.a e) (V.b e) (u / c)) := by
    rw [slopeCurve_eq, smul_sub, smul_smul, sub_eq_add_neg, ← add_assoc, cross_add_left,
      ← neg_smul, cross_smul_left, cross_self, smul_zero, add_zero]
  rw [heq, abs_of_pos hc] at h
  change V.edgeMu e - _ ≤ _ at h
  linarith

theorem smoothed_window {c : ℝ} (hc : 0 < c) (hcτ : c ≤ V.τ) {β : ℝ} (hβ1 : β ≤ 1 / 2)
    (hβτ : β ≤ V.τ / 4) (e : ι) {p : E2} (hp : ‖p‖ = 1) (hpt : ‖p - V.t e‖ ≤ β) :
    V.smoothed c p = ⟪p, V.t e⟫ • V.slopeCurve c e (⟪p, V.n e⟫ / ⟪p, V.t e⟫) := by
  obtain ⟨h1, h2⟩ := window_coords (V.t_unit e) (V.n_unit e) (V.tn_orth e) hp hβ1 hpt
  have hx1 : 0 < ⟪p, V.t e⟫ := by linarith
  have hsec : |⟪p, V.n e⟫| < V.τ * ⟪p, V.t e⟫ := by nlinarith [V.τ_pos]
  rw [V.smoothed_eq_on_sector hc hcτ hx1 hsec, slopeCurve]
  have hv : vcoord (V.t e) (V.n e) p =
      (⟪p, V.t e⟫ * (1, ⟪p, V.n e⟫ / ⟪p, V.t e⟫).1,
        ⟪p, V.t e⟫ * (1, ⟪p, V.n e⟫ / ⟪p, V.t e⟫).2) := by
    simp only [vcoord, mul_one]; congr 1; field_simp
  rw [hv, V.edgeMap_smul hc e hx1 (by norm_num : (0 : ℝ) < (1, ⟪p, V.n e⟫ / ⟪p, V.t e⟫).1)]

theorem window_injOn {c : ℝ} (hc : 0 < c) (hcτ : c ≤ V.τ) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) (hβτ : β ≤ V.τ / 4) (e : ι)
    (hξ : (c / 4 + 2 * β) * (‖V.a e‖ + ‖V.b e‖) < ‖V.ξ e‖)
    (hcK : c * ((‖V.a e‖ + ‖V.b e‖) / 4 * (‖V.a e‖ + ‖V.b e‖) * ‖V.edgeNu e‖) ≤
      V.edgeMu e / 2) :
    InjOn (fun p => unitDirection (V.smoothed c p)) (sphere 0 1 ∩ closedBall (V.t e) β) := by
  have hξ0 : V.ξ e ≠ 0 := fun h => V.nplus_ne e (by rw [h]; simp [cross])
  have hwin := injOn_direction_of_window (Γ := V.slopeCurve c e)
    (Γ' := fun u => edgeProfileDeriv (V.a e) (V.b e) (u / c)) (ν := V.edgeNu e)
    (α := -(2 * β)) (β := 2 * β) hξ0 (V.edgeNu_orth e)
    (fun u _ => V.hasDerivAt_slopeCurve hc e u)
    (fun u hu => by
      have hb := V.norm_slopeCurve_sub_le hc e u
      have hu' : |u| ≤ 2 * β := abs_le.mpr ⟨hu.1, hu.2⟩
      have hle : ‖V.slopeCurve c e u - V.ξ e‖ < ‖V.ξ e‖ := by
        refine hb.trans_lt (lt_of_le_of_lt ?_ hξ)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hin : ⟪V.slopeCurve c e u, V.ξ e⟫ =
          ‖V.ξ e‖ ^ 2 + ⟪V.slopeCurve c e u - V.ξ e, V.ξ e⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have hcs := real_inner_le_norm (V.slopeCurve c e u - V.ξ e) (V.ξ e)
      have hcs' := neg_le_of_abs_le (abs_real_inner_le_norm (V.slopeCurve c e u - V.ξ e) (V.ξ e))
      have hn := norm_pos_iff.mpr hξ0
      rw [hin]; nlinarith)
    (fun u _ => lt_of_lt_of_le (by linarith [V.edgeMu_pos e]) (V.cross_slopeCurve_ge hc e hcK u))
  intro p hp q hq hpq
  have hp1 : ‖p‖ = 1 := by simpa using hp.1
  have hq1 : ‖q‖ = 1 := by simpa using hq.1
  have hpt : ‖p - V.t e‖ ≤ β := by simpa [dist_eq_norm] using hp.2
  have hqt : ‖q - V.t e‖ ≤ β := by simpa [dist_eq_norm] using hq.2
  obtain ⟨hp1', hp2'⟩ := window_coords (V.t_unit e) (V.n_unit e) (V.tn_orth e) hp1 hβ1 hpt
  obtain ⟨hq1', hq2'⟩ := window_coords (V.t_unit e) (V.n_unit e) (V.tn_orth e) hq1 hβ1 hqt
  have hxp : 0 < ⟪p, V.t e⟫ := by linarith
  have hxq : 0 < ⟪q, V.t e⟫ := by linarith
  simp only at hpq
  rw [V.smoothed_window hc hcτ hβ1 hβτ e hp1 hpt, V.smoothed_window hc hcτ hβ1 hβτ e hq1 hqt,
    unitDirection_smul_pos _ hxp, unitDirection_smul_pos _ hxq] at hpq
  have hslope : ∀ {r : E2} (h1 : 7 / 8 ≤ ⟪r, V.t e⟫) (h2 : |⟪r, V.n e⟫| ≤ β),
      ⟪r, V.n e⟫ / ⟪r, V.t e⟫ ∈ Icc (-(2 * β)) (2 * β) := by
    intro r h1 h2
    have hr : 0 < ⟪r, V.t e⟫ := by linarith
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    nlinarith
  have hu := hwin (hslope hp1' hp2') (hslope hq1' hq2') hpq
  -- recover the points from their slopes
  have hsp := norm_sq_orthonormal (V.t_unit e) (V.n_unit e) (V.tn_orth e) p
  have hsq := norm_sq_orthonormal (V.t_unit e) (V.n_unit e) (V.tn_orth e) q
  rw [hp1] at hsp; rw [hq1] at hsq
  set up := ⟪p, V.n e⟫ / ⟪p, V.t e⟫
  have hp2 : ⟪p, V.n e⟫ = up * ⟪p, V.t e⟫ := by simp only [up]; field_simp
  have hq2 : ⟪q, V.n e⟫ = up * ⟪q, V.t e⟫ := by rw [hu]; field_simp
  have hx : ⟪p, V.t e⟫ = ⟪q, V.t e⟫ := by
    rw [hp2] at hsp; rw [hq2] at hsq
    have h : ⟪p, V.t e⟫ ^ 2 = ⟪q, V.t e⟫ ^ 2 := by nlinarith [sq_nonneg up]
    exact (pow_left_inj₀ hxp.le hxq.le two_ne_zero).mp h
  have hy : ⟪p, V.n e⟫ = ⟪q, V.n e⟫ := by rw [hp2, hq2, hx]
  rw [plane_orthonormal_expansion (V.t_unit e) (V.n_unit e) (V.tn_orth e) p,
    plane_orthonormal_expansion (V.t_unit e) (V.n_unit e) (V.tn_orth e) q, hx, hy]

theorem smoothed_eq_far {c : ℝ} (hc : 0 < c) {p : E2} (hp : ‖p‖ = 1)
    (hfar : ∀ e, 2 * c ≤ ‖p - V.t e‖) : V.smoothed c p = V.F p := by
  unfold smoothed
  rw [Finset.sum_eq_zero fun e _ => V.corr_eq_zero_of_not_band hc fun hb =>
    absurd (norm_sub_lt_of_band (V.t_unit e) (V.n_unit e) (V.tn_orth e) hp hc hb.1 hb.2)
      (not_lt.mpr (hfar e)), add_zero]

theorem F_zero : V.F 0 = 0 := by
  have := V.hom 2 two_pos 0
  rw [smul_zero] at this
  have h2 : (2 : ℝ) • V.F 0 - V.F 0 = 0 := by rw [← this]; simp
  rw [two_smul, add_sub_cancel_right] at h2; exact h2

/-- **Injectivity of the smoothed vertex cone.** -/
theorem exists_smoothed_injective :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → Function.Injective (V.smoothed c) := by
  set A := fun e => ‖V.a e‖ + ‖V.b e‖
  have hA : ∀ e, 0 ≤ A e := fun e => by positivity
  have hξn : ∀ e, 0 < ‖V.ξ e‖ := fun e =>
    norm_pos_iff.mpr fun h => V.nplus_ne e (by rw [h]; simp [cross])
  obtain ⟨β₁, hβ₁, hβ₁le⟩ := exists_pos_le_all (fun e => ‖V.ξ e‖ / (8 * A e + 1))
    (fun e => div_pos (hξn e) (by linarith [hA e]))
  set β := min (min (1 / 2) (V.τ / 4)) β₁
  have hβ0 : 0 < β := lt_min (lt_min (by norm_num) (by linarith [V.τ_pos])) hβ₁
  have hβ1 : β ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hβτ : β ≤ V.τ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hββ : ∀ e, β ≤ ‖V.ξ e‖ / (8 * A e + 1) := fun e => (min_le_right _ _).trans (hβ₁le e)
  -- the unsmoothed cone on the circle
  have hG0 : ∀ p ∈ sphere (0 : E2) 1, V.F p ≠ 0 := by
    intro p hp h
    rw [← V.F_zero] at h
    have := V.inj h
    rw [this] at hp; simp at hp
  have hGinj : InjOn (fun p => unitDirection (V.F p)) (sphere 0 1) := by
    intro p hp q hq h
    simp only at h
    have hp1 : ‖p‖ = 1 := by simpa using hp
    have hq1 : ‖q‖ = 1 := by simpa using hq
    have hFq := norm_pos_iff.mpr (hG0 q hq)
    have hFp := norm_pos_iff.mpr (hG0 p hp)
    set l := ‖V.F p‖ / ‖V.F q‖
    have hl : 0 < l := div_pos hFp hFq
    have hFpq : V.F p = V.F (l • q) := by
      rw [V.hom l hl]
      have e1 : V.F p = ‖V.F p‖ • unitDirection (V.F p) := by
        simp [unitDirection, smul_smul, mul_inv_cancel₀ hFp.ne']
      have e2 : V.F q = ‖V.F q‖ • unitDirection (V.F q) := by
        simp [unitDirection, smul_smul, mul_inv_cancel₀ hFq.ne']
      rw [e1, h]; conv_rhs => rw [e2]
      rw [smul_smul]; congr 1; exact (div_mul_cancel₀ _ hFq.ne').symm
    have hpq := V.inj hFpq
    have : l = 1 := by
      have := congrArg norm hpq
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl, hp1, hq1, mul_one] at this
      exact this.symm
    rw [hpq, this, one_smul]
  obtain ⟨δ₀, hδ₀, hglue⟩ := exists_window_gluing hβ0 V.cont.continuousOn hG0 hGinj
  set C₁ := ∑ e, A e / 4
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun e _ => by positivity
  obtain ⟨c₁, hc₁, hc₁le⟩ := exists_pos_le_all
    (fun e => min (‖V.ξ e‖ / (A e + 1))
      (V.edgeMu e / (2 * (A e / 4 * A e * ‖V.edgeNu e‖) + 1)))
    (fun e => lt_min (div_pos (hξn e) (by linarith [hA e]))
      (div_pos (V.edgeMu_pos e) (by positivity)))
  refine ⟨min (min (min 1 V.τ) (β / 4)) (min (δ₀ / (C₁ + 1)) c₁),
    lt_min (lt_min (lt_min one_pos V.τ_pos) (by linarith))
      (lt_min (div_pos hδ₀ (by linarith)) hc₁), ?_⟩
  intro c hc hcle
  have hc1 : c ≤ 1 := hcle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hcτ : c ≤ V.τ := hcle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hcβ : c ≤ β / 4 := hcle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcδ : c ≤ δ₀ / (C₁ + 1) := hcle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcc : c ≤ c₁ := hcle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcξ : ∀ e, c ≤ ‖V.ξ e‖ / (A e + 1) := fun e => hcc.trans ((hc₁le e).trans (min_le_left _ _))
  have hcμ : ∀ e, c ≤ V.edgeMu e / (2 * (A e / 4 * A e * ‖V.edgeNu e‖) + 1) :=
    fun e => hcc.trans ((hc₁le e).trans (min_le_right _ _))
  have hcK : ∀ e, c * (A e / 4 * A e * ‖V.edgeNu e‖) ≤ V.edgeMu e / 2 := by
    intro e
    have h := hcμ e
    have hK : 0 ≤ A e / 4 * A e * ‖V.edgeNu e‖ := by have := hA e; positivity
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [V.edgeMu_pos e]
  have hξc : ∀ e, (c / 4 + 2 * β) * A e < ‖V.ξ e‖ := by
    intro e
    have h1 := hcξ e
    have h2 := hββ e
    rw [le_div_iff₀ (by linarith [hA e])] at h1 h2
    nlinarith [hA e, hξn e]
  have hclose : ∀ p ∈ sphere (0 : E2) 1, ‖V.smoothed c p - V.F p‖ < δ₀ := by
    intro p hp
    have hp1 : ‖p‖ ≤ 1 := by simp at hp; rw [hp]
    have hb : ‖V.smoothed c p - V.F p‖ ≤ c * C₁ := by
      rw [smoothed, add_sub_cancel_left, Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => V.norm_corr_le hc e hp1)
    refine hb.trans_lt ?_
    rw [le_div_iff₀ (by linarith)] at hcδ
    nlinarith
  obtain ⟨hne, hinj⟩ := hglue (V.smoothed c) (Finset.univ.image V.t) (2 * c) (by linarith)
    hclose
    (fun p hp hfar => V.smoothed_eq_far hc (by simpa using hp)
      (fun e => hfar (V.t e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))))
    (fun z hz => by
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hz
      exact V.window_injOn hc hcτ hβ0 hβ1 hβτ e (hξc e) (hcK e))
  have hS : ∀ ω, angleDirection ω ∈ sphere (0 : E2) 1 := fun ω => by
    simp [norm_angleDirection]
  exact injective_of_homogeneous (fun r hr x => V.smoothed_smul hc hr x)
    (fun ω => hne _ (hS ω))
    (fun a ha b hb h => angleDirection_injOn_Ico ha hb (hinj (hS a) (hS b) h))

end VertexConeData

end

end BenBelgacemBennequin
