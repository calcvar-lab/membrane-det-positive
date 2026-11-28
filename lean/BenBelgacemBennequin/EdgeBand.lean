import BenBelgacemBennequin.EdgeModel
import BenBelgacemBennequin.EdgeWidth

/-!
# The smoothed band along one edge

Step 1 of the repaired edge proof (no fold, from local injectivity of the
cone) and the uniform estimates of Steps 4–5 for the band map
`Φ_ε = edgeSmooth ξ a b (edgeWidth c ε ℓ)` on the open strip `0 < x₁ < ℓ`.
-/

namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

noncomputable section

/-- A vector with vanishing cross product with a nonzero `ξ` is parallel to `ξ`. -/
theorem eq_smul_of_cross_eq_zero {ξ v : E3} (hξ : ξ ≠ 0) (h : cross ξ v = 0) :
    v = (⟪ξ, v⟫ / ‖ξ‖ ^ 2) • ξ := by
  set w := v - (⟪ξ, v⟫ / ‖ξ‖ ^ 2) • ξ with hw
  have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := by positivity
  have horth : ⟪ξ, w⟫ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  have hcw : cross ξ w = 0 := by
    rw [hw, sub_eq_add_neg, ← neg_smul, cross_add_right, h, cross_smul_right, cross_self,
      smul_zero, add_zero]
  by_contra hne
  have hw0 : w ≠ 0 := fun h0 => hne (by rw [← sub_eq_zero, ← hw, h0])
  exact cross_ne_zero_of_orthogonal hξ hw0 horth hcw

/-- **No fold.** If the cone near the edge is injective on a neighbourhood of a
point of the edge, then `n⁻ = ξ × b` is not a negative multiple of
`n⁺ = ξ × a`. -/
theorem no_fold_of_injOn {ξ a b : E3} (hξ : ξ ≠ 0) {x₁ r : ℝ} (hr : 0 < r)
    (hinj : Set.InjOn (edgeCone ξ a b) (Metric.ball (x₁, 0) r)) :
    ∀ κ : ℝ, 0 < κ → cross ξ b ≠ -(κ • cross ξ a) := by
  intro κ hκ h
  have hc : cross ξ (b + κ • a) = 0 := by
    rw [cross_add_right, cross_smul_right, h, neg_add_cancel]
  set α := ⟪ξ, b + κ • a⟫ / ‖ξ‖ ^ 2
  have hb : b = α • ξ - κ • a := by
    have := eq_smul_of_cross_eq_zero hξ hc
    rw [← this]; abel
  -- two distinct nearby points with the same image
  set s := r / (2 * (1 + |α| + κ)) with hs
  have hden : 0 < 2 * (1 + |α| + κ) := by positivity
  have hs0 : 0 < s := div_pos hr hden
  have hsα : |α| * s < r / 2 := by
    rw [hs, mul_div_assoc']; rw [div_lt_div_iff₀ hden (by norm_num)]
    nlinarith [abs_nonneg α]
  have hsκ : κ * s < r / 2 := by
    rw [hs, mul_div_assoc']; rw [div_lt_div_iff₀ hden (by norm_num)]
    nlinarith [abs_nonneg α]
  have hs1 : s < r / 2 := by
    rw [hs, div_lt_div_iff₀ hden (by norm_num)]; nlinarith [abs_nonneg α]
  clear_value s α
  have hp : ((x₁, -s) : ℝ × ℝ) ∈ Metric.ball (x₁, 0) r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos hs0]
    exact max_lt hr (by linarith)
  have hq : ((x₁ - α * s, κ * s) : ℝ × ℝ) ∈ Metric.ball (x₁, 0) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg, sub_zero, abs_mul,
      abs_of_pos hs0, abs_of_pos hκ]
    exact max_lt (by linarith) (by linarith)
  have himg : edgeCone ξ a b (x₁, -s) = edgeCone ξ a b (x₁ - α * s, κ * s) := by
    simp only [edgeCone, brokenLine, max_eq_left (by linarith : -s ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) ≤ -(-s)), neg_neg, max_eq_right hs0.le,
      max_eq_right (by positivity : (0 : ℝ) ≤ κ * s),
      max_eq_left (by nlinarith : -(κ * s) ≤ 0), zero_smul, zero_sub, sub_zero, hb]
    simp only [smul_sub, smul_smul, sub_smul]
    module
  have := hinj hp hq himg
  have h2 := congrArg Prod.snd this
  simp only at h2
  nlinarith

/-- **Band estimates.** -/
theorem edgeBand_estimates {ξ a b ν : E3} {μ c : ℝ} (hμa : μ ≤ ⟪cross ξ a, ν⟫)
    (hμb : μ ≤ ⟪cross ξ b, ν⟫) (hc : 0 < c)
    (hcK : c * ((‖a‖ + ‖b‖) / 4 * (‖a‖ + ‖b‖) * ‖ν‖) ≤ μ / 2)
    {ε ℓ : ℝ} (hε : 0 < ε) (hεℓ : 4 * ε < ℓ) {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : x.1 < ℓ) :
    let f := edgeWidth c ε ℓ
    let Φ := edgeSmooth ξ a b f
    ContDiffAt ℝ 1 Φ x ∧
    ∃ d₁ d₂ : E3, HasDerivAt (fun s => Φ (s, x.2)) d₁ x.1 ∧
      HasDerivAt (fun s => Φ (x.1, s)) d₂ x.2 ∧
      μ / 2 ≤ ⟪cross d₁ d₂, ν⟫ ∧
      ‖d₁‖ ≤ ‖ξ‖ + c * ((‖a‖ + ‖b‖) / 4) ∧ ‖d₂‖ ≤ ‖a‖ + ‖b‖ ∧
      ‖Φ x - edgeCone ξ a b x‖ ≤ 3 / 2 * c * ε * ((‖a‖ + ‖b‖) / 4) := by
  intro f Φ
  have hfpos : 0 < f x.1 := edgeWidth_pos hc hε hx1 hx2
  obtain ⟨f', hf', hf'c, hfC⟩ := exists_hasDerivAt_edgeWidth hc.le hε hεℓ x.1
  set t := x.2 / f x.1
  refine ⟨?_, ξ + f' • (edgeProfile a b t - t • edgeProfileDeriv a b t),
    edgeProfileDeriv a b t, hasDerivAt_edgeSmooth_fst ξ a b hfpos hf',
    hasDerivAt_edgeSmooth_snd ξ a b hfpos, ?_, ?_, norm_edgeProfileDeriv_le a b t, ?_⟩
  · -- joint C¹
    have hf1 : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => f y.1) x := hfC.comp x contDiffAt_fst
    have hq : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => y.2 / f y.1) x :=
      contDiffAt_snd.div hf1 hfpos.ne'
    exact (contDiffAt_fst.smul contDiffAt_const).add
      (hf1.smul ((contDiff_edgeProfile a b).contDiffAt.comp x hq))
  · have := inner_cross_edgeSmooth_ge ξ a b ν hμa hμb f' t
    have hK : 0 ≤ (‖a‖ + ‖b‖) / 4 * (‖a‖ + ‖b‖) * ‖ν‖ := by positivity
    have : |f'| * ((‖a‖ + ‖b‖) / 4 * (‖a‖ + ‖b‖) * ‖ν‖) ≤ μ / 2 :=
      (mul_le_mul_of_nonneg_right hf'c hK).trans hcK
    linarith
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hf'c (norm_edgeProfile_sub_mul_deriv_le a b t) (norm_nonneg _) hc.le
  · refine (norm_edgeSmooth_sub_edgeCone_le hfpos).trans ?_
    exact mul_le_mul_of_nonneg_right (edgeWidth_le hc.le hε) (by positivity)

end

end BenBelgacemBennequin
