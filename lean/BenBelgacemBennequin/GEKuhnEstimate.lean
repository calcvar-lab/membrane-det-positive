import Homogenization.PwAffineInterp

/-! Estimates for the Kuhn interpolant used in the finite-element step of
Gromov--Eliashberg.  They apply away from the null skeleton of the Kuhn
triangulation. -/

namespace BenBelgacemBennequin

open Homogenization
open scoped NNReal

noncomputable section

/-- Uniform value error for a Kuhn interpolant of a Lipschitz map. -/
theorem norm_pwInterp_sub_le_of_lipschitz {N m : ℕ}
    {f : Sp N → Tgt m} {K : ℝ≥0} (hf : LipschitzWith K f)
    {h : ℝ} (hh : 0 < h) (x : Sp N) :
    ‖pwInterp h f x - f x‖ ≤ (K : ℝ) * h := by
  exact norm_pwInterp_sub_le hf hh x

/-- Derivative error for the Kuhn interpolant on each open simplex, controlled
by the modulus of continuity of the derivative. -/
theorem norm_fderiv_pwInterp_sub_le_of_uniformContinuous
    {N m : ℕ} (hN : 0 < N) {f : Sp N → Tgt m}
    (hf : Differentiable ℝ f)
    (hD : UniformContinuous (fderiv ℝ f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ x,
      x ∉ kuhnBad h →
        ‖fderiv ℝ (pwInterp h f) x - fderiv ℝ f x‖ ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := (Metric.uniformContinuous_iff.mp hD) (ε / N)
    (div_pos hε (Nat.cast_pos.mpr hN))
  refine ⟨δ, hδ, ?_⟩
  intro h hh hsmall x hx
  obtain ⟨k, σ, hxP⟩ := exists_mem_kuhnPiece hh hx
  have hω : ∀ z, ‖z - x‖ ≤ h →
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε / N := by
    intro z hzx
    have hdist : dist z x < δ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hzx hsmall
    have hcont := hmod hdist
    rw [dist_eq_norm] at hcont
    exact le_of_lt hcont
  have hgrad := norm_kuhnGrad_sub_fderiv_le hf hh hxP hω
  have hderiv : fderiv ℝ (pwInterp h f) x = kuhnGrad h f k σ :=
    (hasFDerivAt_pwInterp_of_mem_kuhnPiece hxP).fderiv
  rw [hderiv]
  calc
    ‖kuhnGrad h f k σ - fderiv ℝ f x‖ ≤ (N : ℝ) * (ε / N) := hgrad
    _ = ε := by field_simp

/-- On compactly supported smooth data the Kuhn interpolants converge uniformly
in value, while their derivatives converge uniformly off the triangulation
skeleton. -/
theorem exists_pwInterp_value_and_good_derivative_bounds
    {N m : ℕ} (hN : 0 < N) {f : Sp N → Tgt m}
    {K : ℝ≥0} (hf : LipschitzWith K f)
    (hfD : Differentiable ℝ f) (hD : UniformContinuous (fderiv ℝ f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ x,
      ‖pwInterp h f x - f x‖ ≤ ε ∧
      (x ∉ kuhnBad h →
        ‖fderiv ℝ (pwInterp h f) x - fderiv ℝ f x‖ ≤ ε) := by
  obtain ⟨δD, hδD, hDerr⟩ :=
    norm_fderiv_pwInterp_sub_le_of_uniformContinuous hN hfD hD hε
  let δV := ε / (K + 1)
  have hδV : 0 < δV := div_pos hε (by positivity)
  refine ⟨min δD δV, lt_min hδD hδV, ?_⟩
  intro h hh hsmall x
  have hsmallD : h < δD := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hsmallV : h < δV := lt_of_lt_of_le hsmall (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · calc
      ‖pwInterp h f x - f x‖ ≤ (K : ℝ) * h := norm_pwInterp_sub_le hf hh x
      _ ≤ (K : ℝ) * δV := mul_le_mul_of_nonneg_left hsmallV.le K.coe_nonneg
      _ ≤ ε := by
        dsimp [δV]
        have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
        have hden : 0 < (K : ℝ) + 1 := by positivity
        calc
          (K : ℝ) * (ε / ((K : ℝ) + 1)) ≤
              ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε := by field_simp
  · intro hx
    exact hDerr h hh hsmallD x hx

/-- Package Homogenization's finite-cell Kuhn construction as an affine
approximation of a smooth compactly supported map. The conclusion is in its
piecewise-affine class `Aff0`; the conversion of its finite simplex family to
the stronger `RegularPlaneMesh` interface is a separate geometric step. -/
theorem exists_kUhn_Aff0_approx_of_contDiff
    {N m : ℕ} {U : Set (Sp N)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ (Aff0 U : Set (Sp N → Tgt m)),
      (∀ x, ‖ψ x - f x‖ ≤ ε) ∧
      ∀ᵐ x, ‖fderiv ℝ ψ x - fderiv ℝ f x‖ ≤ ε := by
  exact exists_Aff0_approx_of_contDiff hUo hUb hf hfs hfU hε

end

end BenBelgacemBennequin
