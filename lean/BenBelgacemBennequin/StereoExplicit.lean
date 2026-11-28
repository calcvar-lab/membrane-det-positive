import BenBelgacemBennequin.RotationPaths
import BenBelgacemBennequin.EuclideanPlane
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Explicit stereographic projection from the north pole

`stereo x = (x₀, x₁) / (1 - x₂)` and its inverse
`stereoInv w = (2w₀, 2w₁, |w|² - 1) / (|w|² + 1)`. The inverse is smooth,
lands on the unit sphere away from the north pole, maps the unit circle to the
equator and is a right inverse of `stereo` everywhere and a left inverse on
the punctured sphere. Both maps transport regular curves to regular curves.
-/

namespace BenBelgacemBennequin

open Set

noncomputable section

/-- Stereographic projection from the north pole. -/
def stereo (x : E3) : E2 := (1 - x 2)⁻¹ • WithLp.toLp 2 ![x 0, x 1]

/-- Inverse stereographic projection. -/
def stereoInv (w : E2) : E3 :=
  (w 0 ^ 2 + w 1 ^ 2 + 1)⁻¹ • WithLp.toLp 2 ![2 * w 0, 2 * w 1, w 0 ^ 2 + w 1 ^ 2 - 1]

theorem stereoInv_den_pos (w : E2) : 0 < w 0 ^ 2 + w 1 ^ 2 + 1 := by positivity

@[simp] theorem stereoInv_apply_zero (w : E2) :
    stereoInv w 0 = 2 * w 0 / (w 0 ^ 2 + w 1 ^ 2 + 1) := by
  simp [stereoInv]; ring
@[simp] theorem stereoInv_apply_one (w : E2) :
    stereoInv w 1 = 2 * w 1 / (w 0 ^ 2 + w 1 ^ 2 + 1) := by
  simp [stereoInv]; ring
@[simp] theorem stereoInv_apply_two (w : E2) :
    stereoInv w 2 = (w 0 ^ 2 + w 1 ^ 2 - 1) / (w 0 ^ 2 + w 1 ^ 2 + 1) := by
  simp [stereoInv]; ring
@[simp] theorem stereo_apply_zero (x : E3) : stereo x 0 = x 0 / (1 - x 2) := by
  simp [stereo]; ring
@[simp] theorem stereo_apply_one (x : E3) : stereo x 1 = x 1 / (1 - x 2) := by
  simp [stereo]; ring

theorem stereoInv_two_lt_one (w : E2) : stereoInv w 2 < 1 := by
  rw [stereoInv_apply_two, div_lt_one (stereoInv_den_pos w)]; linarith

theorem norm_stereoInv (w : E2) : ‖stereoInv w‖ = 1 := by
  have h := norm_sq_E3 (stereoInv w)
  simp only [stereoInv_apply_zero, stereoInv_apply_one, stereoInv_apply_two] at h
  have hd := stereoInv_den_pos w
  have : ‖stereoInv w‖ ^ 2 = 1 := by
    rw [h]; field_simp; ring
  nlinarith [norm_nonneg (stereoInv w)]

theorem stereo_stereoInv (w : E2) : stereo (stereoInv w) = w := by
  have hd := stereoInv_den_pos w
  have h1 : 1 - stereoInv w 2 = 2 / (w 0 ^ 2 + w 1 ^ 2 + 1) := by
    rw [stereoInv_apply_two]; field_simp; ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, stereo_apply_zero, h1, stereoInv_apply_zero]
    field_simp
  · simp only [Fin.mk_one, stereo_apply_one, h1, stereoInv_apply_one]
    field_simp

theorem stereoInv_stereo {x : E3} (hx : ‖x‖ = 1) (hN : x 2 ≠ 1) :
    stereoInv (stereo x) = x := by
  have hs := norm_sq_E3 x
  rw [hx] at hs
  have h1 : 1 - x 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hN)
  have hsum : stereo x 0 ^ 2 + stereo x 1 ^ 2 = (1 + x 2) / (1 - x 2) := by
    rw [stereo_apply_zero, stereo_apply_one]
    field_simp
    nlinarith
  have hden : stereo x 0 ^ 2 + stereo x 1 ^ 2 + 1 = 2 / (1 - x 2) := by
    rw [hsum]; field_simp; ring
  ext i
  fin_cases i
  · show stereoInv (stereo x) 0 = x 0
    rw [stereoInv_apply_zero, hden, stereo_apply_zero]
    field_simp
  · show stereoInv (stereo x) 1 = x 1
    rw [stereoInv_apply_one, hden, stereo_apply_one]
    field_simp
  · show stereoInv (stereo x) 2 = x 2
    rw [stereoInv_apply_two, hden, hsum]
    field_simp
    ring

/-- On the unit circle, the inverse projection is the equator. -/
theorem stereoInv_of_norm_one {w : E2} (hw : w 0 ^ 2 + w 1 ^ 2 = 1) :
    stereoInv w = WithLp.toLp 2 ![w 0, w 1, 0] := by
  ext i
  fin_cases i
  · simp [stereoInv_apply_zero, hw]; ring
  · simp [stereoInv_apply_one, hw]; ring
  · simp [stereoInv_apply_two, hw]

theorem contDiff_stereoInv {n : WithTop ℕ∞} : ContDiff ℝ n stereoInv := by
  have h0 : ContDiff ℝ n (fun w : E2 => w 0) := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ n (fun w : E2 => w 1) := contDiff_piLp_apply 2
  have hden : ContDiff ℝ n (fun w : E2 => (w 0 ^ 2 + w 1 ^ 2 + 1)⁻¹) :=
    ((h0.pow 2).add (h1.pow 2) |>.add contDiff_const).inv
      (fun w => (stereoInv_den_pos w).ne')
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, stereoInv_apply_zero, div_eq_mul_inv]
    exact (contDiff_const.mul h0).mul hden
  · simp only [Fin.mk_one, stereoInv_apply_one, div_eq_mul_inv]
    exact (contDiff_const.mul h1).mul hden
  · simp only [Fin.reduceFinMk, stereoInv_apply_two, div_eq_mul_inv]
    exact (((h0.pow 2).add (h1.pow 2)).sub contDiff_const).mul hden

theorem contDiffAt_stereo {n : WithTop ℕ∞} {x : E3} (hx : x 2 ≠ 1) :
    ContDiffAt ℝ n stereo x := by
  have hp : ∀ i : Fin 3, ContDiff ℝ n (fun x : E3 => x i) :=
    fun i => contDiff_piLp_apply 2
  have hinv : ContDiffAt ℝ n (fun x : E3 => (1 - x 2)⁻¹) x :=
    (contDiff_const.sub (hp 2)).contDiffAt.inv (sub_ne_zero.mpr (Ne.symm hx))
  rw [show stereo = fun x : E3 => WithLp.toLp 2 ![x 0 / (1 - x 2), x 1 / (1 - x 2)] by
    funext x; ext i; fin_cases i <;> simp]
  rw [contDiffAt_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.toLp_apply, Matrix.cons_val_zero, div_eq_mul_inv]
    exact (hp 0).contDiffAt.mul hinv
  · simp only [Fin.mk_one, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      div_eq_mul_inv]
    exact (hp 1).contDiffAt.mul hinv

/-- A map with a differentiable left inverse along a regular curve keeps
the curve regular. -/
theorem deriv_comp_ne_zero_of_leftInverse {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : F → G} {g : G → F} {c : ℝ → F} {θ : ℝ}
    (hh : DifferentiableAt ℝ h (c θ)) (hg : DifferentiableAt ℝ g (h (c θ)))
    (hgh : ∀ t, g (h (c t)) = c t) (hc : DifferentiableAt ℝ c θ)
    (hreg : deriv c θ ≠ 0) : deriv (fun t => h (c t)) θ ≠ 0 := by
  have H1 : HasDerivAt (fun t => h (c t)) (fderiv ℝ h (c θ) (deriv c θ)) θ :=
    hh.hasFDerivAt.comp_hasDerivAt θ hc.hasDerivAt
  have H2 : HasDerivAt (fun t => g (h (c t)))
      (fderiv ℝ g (h (c θ)) (fderiv ℝ h (c θ) (deriv c θ))) θ :=
    hg.hasFDerivAt.comp_hasDerivAt θ H1
  rw [show (fun t => g (h (c t))) = c from funext hgh] at H2
  rw [H1.deriv]
  intro h0
  rw [h0, map_zero] at H2
  exact hreg H2.deriv

/-- The inverse projection transports regular curves to regular curves. -/
theorem stereoInv_curve_regular {c : ℝ → E2} {θ : ℝ} (hc : DifferentiableAt ℝ c θ)
    (hreg : deriv c θ ≠ 0) : deriv (fun t => stereoInv (c t)) θ ≠ 0 :=
  deriv_comp_ne_zero_of_leftInverse
    ((contDiff_stereoInv (n := 1)).differentiable one_ne_zero (c θ))
    ((contDiffAt_stereo (n := 1) (stereoInv_two_lt_one (c θ)).ne).differentiableAt
      one_ne_zero)
    (fun t => stereo_stereoInv _) hc hreg

/-- Stereographic projection transports regular curves on the punctured
sphere to regular plane curves. -/
theorem stereo_curve_regular {γ : ℝ → E3} {θ : ℝ} (hγ : DifferentiableAt ℝ γ θ)
    (hS : ∀ t, ‖γ t‖ = 1) (hN : ∀ t, γ t 2 ≠ 1) (hreg : deriv γ θ ≠ 0) :
    deriv (fun t => stereo (γ t)) θ ≠ 0 :=
  deriv_comp_ne_zero_of_leftInverse
    ((contDiffAt_stereo (n := 1) (hN θ)).differentiableAt one_ne_zero)
    ((contDiff_stereoInv (n := 1)).differentiable one_ne_zero _)
    (fun t => stereoInv_stereo (hS t) (hN t)) hγ hreg

theorem stereo_injOn {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxN : x 2 ≠ 1)
    (hyN : y 2 ≠ 1) (h : stereo x = stereo y) : x = y := by
  rw [← stereoInv_stereo hx hxN, ← stereoInv_stereo hy hyN, h]

end

end BenBelgacemBennequin
