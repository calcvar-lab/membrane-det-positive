import BenBelgacemBennequin.SphericalCurveBridge
import BenBelgacemBennequin.EdgeModel
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Injectivity through directions: homogeneous maps and windows

* A positively homogeneous map of degree one is injective as soon as it does
  not vanish on the unit circle and its direction map `ω ↦ F(e(ω))/|F(e(ω))|`
  is injective on one turn.
* **Windows.** If a C¹ curve `Γ` stays in the open half-space `⟨·, ξ⟩ > 0`
  and `⟨Γ × Γ', ν⟩` has a fixed sign with `ν ⊥ ξ`, then its direction is
  injective: the slope `⟨Γ, ν × ξ⟩ / ⟨Γ, ξ⟩` is strictly monotone, its
  derivative being `|ξ|² ⟨Γ × Γ', ν⟩ / ⟨Γ, ξ⟩²` (Binet–Cauchy).
-/

namespace BenBelgacemBennequin

open Set Real
open scoped RealInnerProductSpace

noncomputable section

/-- Binet–Cauchy identity. -/
theorem inner_cross_cross (u v w x : E3) :
    ⟪cross u v, cross w x⟫ = ⟪u, w⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, w⟫ := by
  simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [_root_.cross_dot_cross]
  simp only [dotProduct_comm]
  ring

/-- Vector triple product. -/
theorem cross_cross_right (u v w : E3) :
    cross u (cross v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  apply WithLp.ofLp_injective 2
  simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_smul]
  rw [cross_cross_eq_smul_sub_smul']
  simp only [dotProduct_comm]

/-! ### Homogeneous maps -/

/-- Injectivity of a positively homogeneous map from its directions. -/
theorem injective_of_homogeneous {F : E2 → E3}
    (hF : ∀ a : ℝ, 0 < a → ∀ x, F (a • x) = a • F x)
    (hne : ∀ ω, F (angleDirection ω) ≠ 0)
    (hinj : InjOn (fun ω => unitDirection (F (angleDirection ω))) (Ico 0 (2 * π))) :
    Function.Injective F := by
  have h0 : F 0 = 0 := by
    have := hF 2 two_pos 0
    rw [smul_zero] at this
    have h2 : (2 : ℝ) • F 0 - F 0 = 0 := by rw [← this]; simp
    rw [two_smul, add_sub_cancel_right] at h2; exact h2
  have hpolar : ∀ x : E2, x ≠ 0 → x = ‖x‖ • angleDirection (angleOf x) := by
    intro x hx
    rw [angleDirection_angleOf hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
      one_smul]
  have hFx : ∀ x : E2, x ≠ 0 → F x = ‖x‖ • F (angleDirection (angleOf x)) := by
    intro x hx
    conv_lhs => rw [hpolar x hx]
    exact hF _ (norm_pos_iff.mpr hx) _
  have hτ : (0 : ℝ) < 2 * π := by positivity
  have hper : ∀ θ, angleDirection θ = angleDirection (toIcoMod hτ 0 θ) := by
    intro θ
    apply (angleDirection_eq_iff_exp_eq _ _).mpr
    apply Circle.exp_eq_exp.mpr
    refine ⟨toIcoDiv hτ 0 θ, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul hτ 0 θ
    rw [zsmul_eq_mul] at this
    linarith
  intro x y hxy
  by_cases hx : x = 0
  · subst hx
    by_contra hy
    rw [h0, hFx y (Ne.symm hy)] at hxy
    exact smul_ne_zero (norm_ne_zero_iff.mpr (Ne.symm hy)) (hne _) hxy.symm
  by_cases hy : y = 0
  · subst hy
    rw [h0, hFx x hx] at hxy
    exact absurd hxy (smul_ne_zero (norm_ne_zero_iff.mpr hx) (hne _))
  rw [hFx x hx, hFx y hy] at hxy
  set a := angleOf x
  set b := angleOf y
  have hu : unitDirection (F (angleDirection a)) = unitDirection (F (angleDirection b)) := by
    rw [← unitDirection_smul_pos _ (norm_pos_iff.mpr hx), hxy,
      unitDirection_smul_pos _ (norm_pos_iff.mpr hy)]
  rw [hper a, hper b] at hu
  have hab := hinj (toIcoMod_mem_Ico hτ 0 a |> fun h => by simpa using h)
    (toIcoMod_mem_Ico hτ 0 b |> fun h => by simpa using h) hu
  have hea : angleDirection a = angleDirection b := by rw [hper a, hper b, hab]
  rw [hea] at hxy
  have hn : ‖x‖ = ‖y‖ := by
    by_contra hne'
    have : (‖x‖ - ‖y‖) • F (angleDirection b) = 0 := by rw [sub_smul, hxy, sub_self]
    exact (smul_ne_zero (sub_ne_zero.mpr hne') (hne b)) this
  rw [hpolar x hx, hpolar y hy, hn]
  change ‖y‖ • angleDirection a = ‖y‖ • angleDirection b
  rw [hea]

/-! ### Windows -/

/-- Slope of a vector with respect to `ξ` in the plane orthogonal to `ν`. -/
def windowSlope (ξ ν v : E3) : ℝ := ⟪v, cross ν ξ⟫ / ⟪v, ξ⟫

theorem windowSlope_smul {ξ ν v : E3} {r : ℝ} (hr : 0 < r) :
    windowSlope ξ ν (r • v) = windowSlope ξ ν v := by
  simp only [windowSlope, inner_smul_left, conj_trivial]
  by_cases h : ⟪v, ξ⟫ = 0
  · simp [h]
  · field_simp

/-- **Window lemma.** -/
theorem injOn_direction_of_window {Γ Γ' : ℝ → E3} {ξ ν : E3} {α β : ℝ}
    (hξ : ξ ≠ 0) (hνξ : ⟪ν, ξ⟫ = 0)
    (hd : ∀ ω ∈ Icc α β, HasDerivAt Γ (Γ' ω) ω)
    (hpos : ∀ ω ∈ Icc α β, 0 < ⟪Γ ω, ξ⟫)
    (hdet : ∀ ω ∈ Icc α β, 0 < ⟪cross (Γ ω) (Γ' ω), ν⟫) :
    InjOn (fun ω => unitDirection (Γ ω)) (Icc α β) := by
  set η := cross ν ξ
  have hξη : cross ξ η = ‖ξ‖ ^ 2 • ν := by
    have h' : ⟪ξ, ν⟫ = 0 := by rw [real_inner_comm]; exact hνξ
    rw [cross_cross_right, h', zero_smul, sub_zero, real_inner_self_eq_norm_sq]
  set s := fun ω => windowSlope ξ ν (Γ ω)
  have hs : ∀ ω ∈ Icc α β, HasDerivAt s
      ((⟪Γ' ω, η⟫ * ⟪Γ ω, ξ⟫ - ⟪Γ ω, η⟫ * ⟪Γ' ω, ξ⟫) / ⟪Γ ω, ξ⟫ ^ 2) ω := by
    intro ω hω
    have h1 : HasDerivAt (fun ω => ⟪Γ ω, η⟫) ⟪Γ' ω, η⟫ ω :=
      (hd ω hω).inner ℝ (hasDerivAt_const ω η) |>.congr_deriv (by simp)
    have h2 : HasDerivAt (fun ω => ⟪Γ ω, ξ⟫) ⟪Γ' ω, ξ⟫ ω :=
      (hd ω hω).inner ℝ (hasDerivAt_const ω ξ) |>.congr_deriv (by simp)
    exact h1.div h2 (hpos ω hω).ne'
  have hnum : ∀ ω, ⟪Γ' ω, η⟫ * ⟪Γ ω, ξ⟫ - ⟪Γ ω, η⟫ * ⟪Γ' ω, ξ⟫ =
      ‖ξ‖ ^ 2 * ⟪cross (Γ ω) (Γ' ω), ν⟫ := by
    intro ω
    have := inner_cross_cross (Γ ω) (Γ' ω) ξ η
    rw [hξη, inner_smul_right] at this
    linarith
  have hmono : StrictMonoOn s (Icc α β) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc α β)
    · exact fun ω hω => (hs ω hω).continuousAt.continuousWithinAt
    · intro ω hω
      have hω' : ω ∈ Icc α β := Ioo_subset_Icc_self (by simpa using hω)
      rw [(hs ω hω').deriv, hnum]
      have := hdet ω hω'
      have := hpos ω hω'
      have : 0 < ‖ξ‖ ^ 2 := by positivity
      positivity
  intro ω hω ω' hω' h
  have hΓ : ∀ ω ∈ Icc α β, Γ ω ≠ 0 := fun ω hω h0 => by
    have := hpos ω hω; rw [h0, inner_zero_left] at this; exact lt_irrefl _ this
  have hsame : s ω = s ω' := by
    have h' : ‖Γ ω‖⁻¹ • Γ ω = ‖Γ ω'‖⁻¹ • Γ ω' := h
    have e1 : Γ ω = (‖Γ ω‖ / ‖Γ ω'‖) • Γ ω' := by
      calc Γ ω = ‖Γ ω‖ • (‖Γ ω‖⁻¹ • Γ ω) := by
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hΓ ω hω)), one_smul]
        _ = ‖Γ ω‖ • (‖Γ ω'‖⁻¹ • Γ ω') := by rw [h']
        _ = _ := by rw [smul_smul, div_eq_mul_inv]
    show windowSlope ξ ν (Γ ω) = windowSlope ξ ν (Γ ω')
    rw [e1, windowSlope_smul (div_pos (norm_pos_iff.mpr (hΓ ω hω))
      (norm_pos_iff.mpr (hΓ ω' hω')))]
  exact hmono.injOn hω hω' hsame

end

end BenBelgacemBennequin
