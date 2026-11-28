import BenBelgacemBennequin.LayoutStage

/-!
# Uniform estimates of the bands on a layout

On the rhombus of each edge, the band map has Jacobian at least `μ/4`, a
derivative bounded independently of the width, and differs from `φ` by
`O(η)`.
-/

namespace BenBelgacemBennequin

open Set Filter Metric
open scoped RealInnerProductSpace Topology

noncomputable section

namespace SmoothingLayout

variable {ε κ : Type*} [Fintype ε] [Fintype κ] (L : SmoothingLayout ε κ)

/-- Partial derivatives of the band in edge coordinates. -/
theorem band_partials {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hηℓ : ∀ e, 4 * η < L.ℓ e)
    (e : ε) {x : E2} (hx : x ∈ L.rhombus e) :
    ∃ f' : ℝ, |f'| ≤ c ∧
      HasDerivAt (fun s => edgeSmooth (L.ξ e) (L.a e) (L.b e) (edgeWidth c η (L.ℓ e))
          (s, (L.chart e x).2))
        (L.ξ e + f' • (edgeProfile (L.a e) (L.b e)
            ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1) -
          ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1) •
            edgeProfileDeriv (L.a e) (L.b e)
              ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1)))
        (L.chart e x).1 ∧
      HasDerivAt (fun s => edgeSmooth (L.ξ e) (L.a e) (L.b e) (edgeWidth c η (L.ℓ e))
          ((L.chart e x).1, s))
        (edgeProfileDeriv (L.a e) (L.b e)
          ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1)) (L.chart e x).2 := by
  obtain ⟨f', hf', hf'c, -⟩ := exists_hasDerivAt_edgeWidth hc.le hη (hηℓ e) (L.chart e x).1
  have hpos := edgeWidth_pos hc hη hx.1 hx.2.1
  exact ⟨f', hf'c, hasDerivAt_edgeSmooth_fst _ _ _ hpos hf',
    hasDerivAt_edgeSmooth_snd _ _ _ hpos⟩

/-- **Jacobian of a band.** -/
theorem band_jacobian {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hηℓ : ∀ e, 4 * η < L.ℓ e)
    (e : ε) {ν : E3} {μ : ℝ} (hν : ‖ν‖ ≤ 2) (hμ : 0 < μ)
    (hμa : μ ≤ ⟪cross (L.ξ e) (L.a e), ν⟫) (hμb : μ ≤ ⟪cross (L.ξ e) (L.b e), ν⟫)
    (hcK : c * ((‖L.a e‖ + ‖L.b e‖) / 4 * (‖L.a e‖ + ‖L.b e‖) * ‖ν‖) ≤ μ / 2)
    {x : E2} (hx : x ∈ L.rhombus e) : μ / 4 ≤ jacobian2 (L.band c η e) x := by
  obtain ⟨f', hf'c, hd1, hd2⟩ := L.band_partials hc hη hηℓ e hx
  have hpos := edgeWidth_pos hc hη hx.1 hx.2.1
  obtain ⟨-, -, -, hC⟩ := exists_hasDerivAt_edgeWidth hc.le hη (hηℓ e) (L.chart e x).1
  have hdiff : DifferentiableAt ℝ (edgeSmooth (L.ξ e) (L.a e) (L.b e)
      (edgeWidth c η (L.ℓ e))) (edgeChart (L.s e) (L.t e) (L.n e) x) :=
    (contDiffAt_edgeSmooth _ _ _ hC hpos).differentiableAt one_ne_zero
  have hj := jacobian2_edgeChart (P := L.φ (L.s e)) (L.t_unit e) (L.n_unit e) (L.tn_orth e)
    hdiff hd1 hd2
  have hb := inner_cross_edgeSmooth_ge (L.ξ e) (L.a e) (L.b e) ν hμa hμb f'
    ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1)
  have hK : 0 ≤ (‖L.a e‖ + ‖L.b e‖) / 4 * (‖L.a e‖ + ‖L.b e‖) * ‖ν‖ := by positivity
  have herr : |f'| * ((‖L.a e‖ + ‖L.b e‖) / 4 * (‖L.a e‖ + ‖L.b e‖) * ‖ν‖) ≤ μ / 2 :=
    (mul_le_mul_of_nonneg_right hf'c hK).trans hcK
  unfold band
  change μ / 4 ≤ jacobian2 (fun y => L.φ (L.s e) + edgeSmooth (L.ξ e) (L.a e) (L.b e)
    (edgeWidth c η (L.ℓ e)) (edgeChart (L.s e) (L.t e) (L.n e) y)) x
  rw [hj]
  set w := cross (L.ξ e + f' • (edgeProfile (L.a e) (L.b e)
      ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1) -
      ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1) •
        edgeProfileDeriv (L.a e) (L.b e)
          ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1)))
    (edgeProfileDeriv (L.a e) (L.b e)
      ((L.chart e x).2 / edgeWidth c η (L.ℓ e) (L.chart e x).1))
  have hw : μ / 2 ≤ ⟪w, ν⟫ := by linarith
  have hcs := real_inner_le_norm w ν
  have : μ / 2 ≤ ‖w‖ * 2 := hw.trans (hcs.trans (mul_le_mul_of_nonneg_left hν (norm_nonneg _)))
  linarith

/-- **Values of a band.** -/
theorem norm_band_sub_phi_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (e : ε) {x : E2}
    (hx : x ∈ L.rhombus e) :
    ‖L.band c η e x - L.φ x‖ ≤ 3 / 2 * c * η * ((‖L.a e‖ + ‖L.b e‖) / 4) := by
  have hpos := edgeWidth_pos hc hη hx.1 hx.2.1
  have h := norm_edgeSmooth_sub_edgeCone_le (ξ := L.ξ e) (a := L.a e) (b := L.b e)
    (f := edgeWidth c η (L.ℓ e)) (x := L.chart e x) hpos
  rw [L.edge_form e x hx.1 hx.2.1 hx.2.2]
  unfold band
  rw [show L.φ (L.s e) + edgeSmooth (L.ξ e) (L.a e) (L.b e) (edgeWidth c η (L.ℓ e))
      (L.chart e x) - (L.φ (L.s e) + edgeCone (L.ξ e) (L.a e) (L.b e)
        (edgeChart (L.s e) (L.t e) (L.n e) x)) =
      edgeSmooth (L.ξ e) (L.a e) (L.b e) (edgeWidth c η (L.ℓ e)) (L.chart e x) -
        edgeCone (L.ξ e) (L.a e) (L.b e) (L.chart e x) by rw [add_sub_add_left_eq_sub]; rfl]
  refine h.trans (mul_le_mul_of_nonneg_right (edgeWidth_le hc.le hη) (by positivity))

/-- **Derivative of a band.** -/
theorem norm_fderiv_band_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hηℓ : ∀ e, 4 * η < L.ℓ e)
    (e : ε) {x : E2} (hx : x ∈ L.rhombus e) :
    ‖fderiv ℝ (L.band c η e) x‖ ≤
      ‖L.ξ e‖ + c * ((‖L.a e‖ + ‖L.b e‖) / 4) + (‖L.a e‖ + ‖L.b e‖) := by
  obtain ⟨f', hf'c, hd1, hd2⟩ := L.band_partials hc hη hηℓ e hx
  have hpos := edgeWidth_pos hc hη hx.1 hx.2.1
  obtain ⟨-, -, -, hC⟩ := exists_hasDerivAt_edgeWidth hc.le hη (hηℓ e) (L.chart e x).1
  set Φ := edgeSmooth (L.ξ e) (L.a e) (L.b e) (edgeWidth c η (L.ℓ e))
  set y := L.chart e x
  have hdiff : DifferentiableAt ℝ Φ y :=
    (contDiffAt_edgeSmooth _ _ _ hC hpos).differentiableAt one_ne_zero
  set d₁ := L.ξ e + f' • (edgeProfile (L.a e) (L.b e) (y.2 / edgeWidth c η (L.ℓ e) y.1) -
      (y.2 / edgeWidth c η (L.ℓ e) y.1) •
        edgeProfileDeriv (L.a e) (L.b e) (y.2 / edgeWidth c η (L.ℓ e) y.1))
  set d₂ := edgeProfileDeriv (L.a e) (L.b e) (y.2 / edgeWidth c η (L.ℓ e) y.1)
  have hl1 : fderiv ℝ Φ y (1, 0) = d₁ := by
    have h := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq y.1
      (HasDerivAt.prodMk (hasDerivAt_id y.1) (hasDerivAt_const y.1 y.2)) rfl
    simp only [Function.comp_def, id] at h
    exact h.unique hd1
  have hl2 : fderiv ℝ Φ y (0, 1) = d₂ := by
    have h := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq y.2
      (HasDerivAt.prodMk (hasDerivAt_const y.2 y.1) (hasDerivAt_id y.2)) rfl
    simp only [Function.comp_def, id] at h
    exact h.unique hd2
  have hb1 : ‖d₁‖ ≤ ‖L.ξ e‖ + c * ((‖L.a e‖ + ‖L.b e‖) / 4) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hf'c (norm_edgeProfile_sub_mul_deriv_le _ _ _) (norm_nonneg _) hc.le
  have hb2 : ‖d₂‖ ≤ ‖L.a e‖ + ‖L.b e‖ := norm_edgeProfileDeriv_le _ _ _
  have hcomp : HasFDerivAt (L.band c η e)
      ((fderiv ℝ Φ y).comp (edgeChartLinear (L.t e) (L.n e))) x :=
    (hdiff.hasFDerivAt.comp x (hasFDerivAt_edgeChart (L.s e) (L.t e) (L.n e) x)).const_add _
  rw [hcomp.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hlin : (fderiv ℝ Φ y) (edgeChartLinear (L.t e) (L.n e) h) =
      ⟪h, L.t e⟫ • d₁ + ⟪h, L.n e⟫ • d₂ := by
    have : edgeChartLinear (L.t e) (L.n e) h = ⟪h, L.t e⟫ • ((1 : ℝ), (0 : ℝ)) +
        ⟪h, L.n e⟫ • ((0 : ℝ), (1 : ℝ)) := by
      simp [edgeChartLinear, real_inner_comm]
    rw [this, map_add, map_smul, map_smul, hl1, hl2]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hlin]
  have h1 := abs_inner_le_of_unit (y := h) (L.t_unit e)
  have h2 := abs_inner_le_of_unit (y := h) (L.n_unit e)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_nonneg d₁, norm_nonneg d₂, abs_nonneg ⟪h, L.t e⟫, abs_nonneg ⟪h, L.n e⟫,
    norm_nonneg h]

end SmoothingLayout

end

end BenBelgacemBennequin
