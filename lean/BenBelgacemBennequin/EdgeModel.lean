import BenBelgacemBennequin.EdgeProfile
import BenBelgacemBennequin.SeparatingNormal
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Local model of the edge smoothing

In orthonormal edge coordinates `(x₁, x₂)`, the cone near an edge is
`φ(x) = x₁ ξ¹ + η(x₂)` with the broken line `η = brokenLine a b`. Its
smoothing is `Φ(x) = x₁ ξ¹ + f(x₁) G(x₂ / f(x₁))` with the transverse profile
`G = edgeProfile a b` and a positive C¹ width `f`. We prove that `Φ = φ` off
the band `|x₂| < f(x₁)`, compute the partial derivatives, and bound the
Jacobian from below in the direction `ν = n⁺/|n⁺| + n⁻/|n⁻|`, which is
nonzero exactly when the two faces do not fold onto each other.
-/

namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

noncomputable section

/-- The broken line is positively homogeneous. -/
theorem brokenLine_smul {a b : E3} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    brokenLine a b (r * t) = r • brokenLine a b t := by
  simp only [brokenLine, smul_sub, smul_smul]
  rw [show -(r * t) = r * -t by ring, mul_max_of_nonneg _ _ hr.le,
    mul_max_of_nonneg _ _ hr.le, mul_zero]

/-- The cone near the edge. -/
def edgeCone (ξ a b : E3) (x : ℝ × ℝ) : E3 := x.1 • ξ + brokenLine a b x.2

/-- Its smoothing with width `f`. -/
def edgeSmooth (ξ a b : E3) (f : ℝ → ℝ) (x : ℝ × ℝ) : E3 :=
  x.1 • ξ + f x.1 • edgeProfile a b (x.2 / f x.1)

theorem edgeSmooth_eq_edgeCone {ξ a b : E3} {f : ℝ → ℝ} {x : ℝ × ℝ} (hf : 0 < f x.1)
    (hx : f x.1 ≤ |x.2|) : edgeSmooth ξ a b f x = edgeCone ξ a b x := by
  have ht : 1 ≤ |x.2 / f x.1| := by
    rw [abs_div, abs_of_pos hf, le_div_iff₀ hf, one_mul]; exact hx
  simp only [edgeSmooth, edgeCone]
  rw [edgeProfile_eq_brokenLine ht, ← brokenLine_smul hf, mul_div_cancel₀ _ hf.ne']

theorem norm_edgeSmooth_sub_edgeCone_le {ξ a b : E3} {f : ℝ → ℝ} {x : ℝ × ℝ}
    (hf : 0 < f x.1) :
    ‖edgeSmooth ξ a b f x - edgeCone ξ a b x‖ ≤ f x.1 * ((‖a‖ + ‖b‖) / 4) := by
  have e : edgeSmooth ξ a b f x - edgeCone ξ a b x =
      f x.1 • (edgeProfile a b (x.2 / f x.1) - brokenLine a b (x.2 / f x.1)) := by
    simp only [edgeSmooth, edgeCone, smul_sub]
    rw [← brokenLine_smul hf, mul_div_cancel₀ _ hf.ne']; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hf]
  exact mul_le_mul_of_nonneg_left (norm_edgeProfile_sub_brokenLine_le a b _) hf.le

/-- Transverse partial derivative. -/
theorem hasDerivAt_edgeSmooth_snd (ξ a b : E3) {f : ℝ → ℝ} {x₁ x₂ : ℝ} (hf : 0 < f x₁) :
    HasDerivAt (fun s => edgeSmooth ξ a b f (x₁, s))
      (edgeProfileDeriv a b (x₂ / f x₁)) x₂ := by
  have hl : HasDerivAt (fun s => s / f x₁) (1 / f x₁) x₂ := by
    simpa using (hasDerivAt_id x₂).div_const (f x₁)
  have h := ((hasDerivAt_edgeProfile a b (x₂ / f x₁)).scomp x₂ hl).const_smul (f x₁)
  have h2 := h.const_add (x₁ • ξ)
  convert h2 using 1 <;> first | rfl | rw [one_div, smul_smul, mul_inv_cancel₀ hf.ne', one_smul]

/-- Longitudinal partial derivative. -/
theorem hasDerivAt_edgeSmooth_fst (ξ a b : E3) {f : ℝ → ℝ} {f' : ℝ} {x₁ x₂ : ℝ}
    (hf : 0 < f x₁) (hd : HasDerivAt f f' x₁) :
    HasDerivAt (fun s => edgeSmooth ξ a b f (s, x₂))
      (ξ + f' • (edgeProfile a b (x₂ / f x₁) -
        (x₂ / f x₁) • edgeProfileDeriv a b (x₂ / f x₁))) x₁ := by
  have hq : HasDerivAt (fun s => x₂ / f s) (-(x₂ * f') / f x₁ ^ 2) x₁ := by
    have := HasDerivAt.div (hasDerivAt_const x₁ x₂) hd hf.ne'
    convert this using 1 <;> first | rfl | ring
  have hG := (hasDerivAt_edgeProfile a b (x₂ / f x₁)).scomp x₁ hq
  have hprod := hd.smul hG
  have hlin := (hasDerivAt_id x₁).smul_const ξ
  have hsum := hlin.add hprod
  have hscal : f x₁ * (-(x₂ * f') / f x₁ ^ 2) = -(f' * (x₂ / f x₁)) := by
    field_simp
  convert hsum using 1 <;> first | rfl |
    (rw [smul_smul, hscal]; simp only [id, one_smul, Function.comp_def]; module)

/-- Cross product of the partial derivatives. -/
theorem cross_edgeSmooth_derivs (ξ a b : E3) (s t : ℝ) :
    cross (ξ + s • (edgeProfile a b t - t • edgeProfileDeriv a b t)) (edgeProfileDeriv a b t) =
      edgeH t • cross ξ a + edgeH (-t) • cross ξ b +
        s • cross (edgeProfile a b t - t • edgeProfileDeriv a b t) (edgeProfileDeriv a b t) := by
  generalize edgeProfile a b t - t • edgeProfileDeriv a b t = w
  simp only [edgeProfileDeriv, cross_add_left, cross_add_right, cross_smul_left,
    cross_smul_right]
  module

/-- **Jacobian lower bound in the band.** -/
theorem inner_cross_edgeSmooth_ge (ξ a b ν : E3) {μ : ℝ} (ha : μ ≤ ⟪cross ξ a, ν⟫)
    (hb : μ ≤ ⟪cross ξ b, ν⟫) (s t : ℝ) :
    μ - |s| * ((‖a‖ + ‖b‖) / 4 * (‖a‖ + ‖b‖) * ‖ν‖) ≤
      ⟪cross (ξ + s • (edgeProfile a b t - t • edgeProfileDeriv a b t))
        (edgeProfileDeriv a b t), ν⟫ := by
  rw [cross_edgeSmooth_derivs, inner_add_left, inner_add_left, inner_smul_left,
    inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hh := edgeH_add_edgeH_neg t
  have h0 := edgeH_nonneg t
  have h1 := edgeH_nonneg (-t)
  have hmain : μ ≤ edgeH t * ⟪cross ξ a, ν⟫ + edgeH (-t) * ⟪cross ξ b, ν⟫ := by
    have e : μ = edgeH t * μ + edgeH (-t) * μ := by rw [← add_mul, hh, one_mul]
    have := mul_le_mul_of_nonneg_left ha h0
    have := mul_le_mul_of_nonneg_left hb h1
    linarith
  have herr : |s * ⟪cross (edgeProfile a b t - t • edgeProfileDeriv a b t)
      (edgeProfileDeriv a b t), ν⟫| ≤ |s| * ((‖a‖ + ‖b‖) / 4 * (‖a‖ + ‖b‖) * ‖ν‖) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
    refine (abs_real_inner_le_norm _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_cross_le _ _).trans ?_
    exact mul_le_mul (norm_edgeProfile_sub_mul_deriv_le a b t)
      (norm_edgeProfileDeriv_le a b t) (norm_nonneg _) (by positivity)
  have := neg_abs_le (s * ⟪cross (edgeProfile a b t - t • edgeProfileDeriv a b t)
      (edgeProfileDeriv a b t), ν⟫)
  linarith

/-! ### Absence of folds -/

/-- With `ν = n⁺/|n⁺| + n⁻/|n⁻|`, `⟨n⁺, ν⟩ = |n⁺| |ν|² / 2`. -/
theorem inner_foldNormal_left {n p : E3} (hn : n ≠ 0) (hp : p ≠ 0) :
    ⟪n, unitDirection n + unitDirection p⟫ =
      ‖n‖ * ‖unitDirection n + unitDirection p‖ ^ 2 / 2 := by
  set u := unitDirection n with hu_def
  set v := unitDirection p with hv_def
  have hu : ‖u‖ = 1 := norm_unitDirection hn
  have hv : ‖v‖ = 1 := norm_unitDirection hp
  have hnu : ‖n‖ • u = n := by
    simp [hu_def, unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have e1 : ⟪‖n‖ • u, u + v⟫ = ‖n‖ * (1 + ⟪u, v⟫) := by
    rw [inner_smul_left, inner_add_right, real_inner_self_eq_norm_sq, hu]; simp
  have e2 : ‖u + v‖ ^ 2 = 2 + 2 * ⟪u, v⟫ := by
    rw [norm_add_sq_real, hu, hv]; ring
  calc ⟪n, u + v⟫ = ⟪‖n‖ • u, u + v⟫ := by rw [hnu]
    _ = ‖n‖ * (1 + ⟪u, v⟫) := e1
    _ = ‖n‖ * ‖u + v‖ ^ 2 / 2 := by rw [e2]; ring

/-- **No fold.** If `n⁻` is not a negative multiple of `n⁺`, then
`ν = n⁺/|n⁺| + n⁻/|n⁻| ≠ 0` and both normals have positive inner product
with `ν`. -/
theorem foldNormal_pos {n p : E3} (hn : n ≠ 0) (hp : p ≠ 0)
    (hfold : ∀ κ : ℝ, 0 < κ → p ≠ -(κ • n)) :
    unitDirection n + unitDirection p ≠ 0 ∧
      0 < ⟪n, unitDirection n + unitDirection p⟫ ∧
      0 < ⟪p, unitDirection n + unitDirection p⟫ := by
  have hν : unitDirection n + unitDirection p ≠ 0 := by
    intro h
    apply hfold (‖p‖ / ‖n‖) (div_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hn))
    have h' : unitDirection p = -unitDirection n := eq_neg_of_add_eq_zero_right h
    have hpu : p = ‖p‖ • unitDirection p := by
      simp [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp)]
    calc p = ‖p‖ • unitDirection p := hpu
      _ = ‖p‖ • (-(‖n‖⁻¹ • n)) := by rw [h']; rfl
      _ = -((‖p‖ / ‖n‖) • n) := by rw [smul_neg, smul_smul, div_eq_mul_inv]
  have hpos : 0 < ‖unitDirection n + unitDirection p‖ ^ 2 := by
    have := norm_pos_iff.mpr hν; positivity
  refine ⟨hν, ?_, ?_⟩
  · rw [inner_foldNormal_left hn hp]
    have := norm_pos_iff.mpr hn; positivity
  · rw [add_comm, inner_foldNormal_left hp hn, add_comm]
    have := norm_pos_iff.mpr hp; positivity

end

end BenBelgacemBennequin
