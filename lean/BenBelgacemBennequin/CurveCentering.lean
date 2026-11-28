import BenBelgacemBennequin.RegularPrimitive
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Centering homotopy for closed regular curves

The normalized velocity of a closed regular C¹ curve cannot be constant.
The straight interpolation to the primitive of its centered unit velocity
is a regular homotopy. This is one step toward the plane classification;
it does not establish the turning theorem or Whitney–Graustein.
-/

namespace BenBelgacemBennequin

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def normalizedVelocity (f : ℝ → E) (θ : ℝ) : E :=
  unitDirection (deriv f θ)

omit [CompleteSpace E] in
theorem continuous_normalizedVelocity {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ θ, deriv f θ ≠ 0) : Continuous (normalizedVelocity f) := by
  have hd := hf.continuous_deriv_one
  exact (hd.norm.inv₀ (fun θ => norm_ne_zero_iff.mpr (hreg θ))).smul hd

omit [CompleteSpace E] in
theorem norm_normalizedVelocity {f : ℝ → E} (hreg : ∀ θ, deriv f θ ≠ 0) (θ : ℝ) :
    ‖normalizedVelocity f θ‖ = 1 := norm_unitDirection (hreg θ)

omit [CompleteSpace E] in
theorem deriv_eq_speed_smul_direction {f : ℝ → E} (hreg : ∀ θ, deriv f θ ≠ 0) (θ : ℝ) :
    deriv f θ = ‖deriv f θ‖ • normalizedVelocity f θ := by
  simp [normalizedVelocity, unitDirection, smul_smul, norm_ne_zero_iff.mpr (hreg θ)]

omit [CompleteSpace E] in
theorem periodic_deriv_of_periodic {f : ℝ → E} {P : ℝ} (hp : Function.Periodic f P) :
    Function.Periodic (deriv f) P := by
  intro θ
  rw [← deriv_comp_add_const f P θ]
  have heq : (fun x => f (x + P)) = f := funext hp
  rw [heq]

omit [CompleteSpace E] in
theorem periodic_normalizedVelocity {f : ℝ → E} {P : ℝ} (hp : Function.Periodic f P) :
    Function.Periodic (normalizedVelocity f) P := by
  intro θ
  simp only [normalizedVelocity, periodic_deriv_of_periodic hp θ]

/-- Closedness rules out a constant unit tangent direction. -/
theorem normalizedVelocity_nonconstant {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ θ, deriv f θ ≠ 0) {P : ℝ} (hP : 0 < P) (hp : Function.Periodic f P) :
    ∃ s ∈ Icc (0 : ℝ) P, ∃ t ∈ Icc (0 : ℝ) P,
      normalizedVelocity f s ≠ normalizedVelocity f t := by
  by_contra hn
  push Not at hn
  let u := normalizedVelocity f 0
  have hu : ‖u‖ = 1 := norm_normalizedVelocity hreg 0
  have hdirection : ∀ θ ∈ Icc (0 : ℝ) P, normalizedVelocity f θ = u := by
    intro θ hθ
    exact hn θ hθ 0 ⟨le_rfl, hP.le⟩
  have hinner : ∀ θ ∈ Icc (0 : ℝ) P, ⟪u, deriv f θ⟫ = ‖deriv f θ‖ := by
    intro θ hθ
    conv_lhs => rw [deriv_eq_speed_smul_direction hreg θ, hdirection θ hθ]
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hpositive : 0 < ∫ θ in (0 : ℝ)..P, ⟪u, deriv f θ⟫ := by
    apply intervalIntegral.integral_pos hP
      (continuous_const.inner hf.continuous_deriv_one).continuousOn
    · intro θ hθ
      rw [hinner θ ⟨hθ.1.le, hθ.2⟩]
      exact norm_nonneg _
    · refine ⟨0, ⟨le_rfl, hP.le⟩, ?_⟩
      rw [hinner 0 ⟨le_rfl, hP.le⟩]
      exact norm_pos_iff.mpr (hreg 0)
  have hmap := (innerSL ℝ u).intervalIntegral_comp_comm
    (hf.continuous_deriv_one.intervalIntegrable (μ := volume) 0 P)
  simp only [innerSL_apply_apply] at hmap
  rw [hmap, intervalIntegral.integral_deriv_of_contDiffOn_Icc hf.contDiffOn hP.le] at hpositive
  have hp0 : f P = f 0 := by simpa only [zero_add] using hp 0
  simp only [hp0, sub_self, inner_zero_right, lt_self_iff_false] at hpositive

/-- An explicit homotopy, with the base point removed at the initial time. -/
noncomputable def curveCentering (f : ℝ → E) (P : ℝ) (p : ℝ × ℝ) : E :=
  (1 - p.1) • (f p.2 - f 0) +
    p.1 • centeredPrimitive (normalizedVelocity f) P p.2

theorem contDiff_curveCentering {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ θ, deriv f θ ≠ 0) (P : ℝ) : ContDiff ℝ 1 (curveCentering f P) := by
  exact ((contDiff_const.sub contDiff_fst).smul
    ((hf.comp contDiff_snd).sub contDiff_const)).add
    (contDiff_fst.smul ((contDiff_centeredPrimitive
      (continuous_normalizedVelocity hf hreg) P).comp contDiff_snd))

theorem hasDerivAt_curveCentering {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ θ, deriv f θ ≠ 0) (P s θ : ℝ) :
    HasDerivAt (fun t => curveCentering f P (s, t))
      ((1 - s) • deriv f θ + s •
        (normalizedVelocity f θ - intervalMean (normalizedVelocity f) 0 P)) θ := by
  exact ((HasDerivAt.sub_const (f 0)
    ((hf.differentiable (by norm_num) θ).hasDerivAt)).const_smul (1 - s)).add
    ((hasDerivAt_centeredPrimitive (continuous_normalizedVelocity hf hreg) P θ).const_smul s)

theorem curveCentering_regular {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ θ, deriv f θ ≠ 0) {P : ℝ} (hP : 0 < P) (hp : Function.Periodic f P)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    deriv (fun t => curveCentering f P (s, t)) θ ≠ 0 := by
  rw [(hasDerivAt_curveCentering hf hreg P s θ).deriv]
  have hm := norm_intervalMean_lt_one hP
    (continuous_normalizedVelocity hf hreg).continuousOn
    (fun t _ => norm_normalizedVelocity hreg t)
    (normalizedVelocity_nonconstant hf hreg hP hp)
  conv_lhs => rw [deriv_eq_speed_smul_direction hreg θ]
  exact speed_to_centered_direction_ne_zero (norm_normalizedVelocity hreg θ) hm
    (norm_pos_iff.mpr (hreg θ)) hs

omit [CompleteSpace E] in
@[simp] theorem curveCentering_start (f : ℝ → E) (P θ : ℝ) :
    curveCentering f P (0, θ) = f θ - f 0 := by simp [curveCentering]

omit [CompleteSpace E] in
@[simp] theorem curveCentering_end (f : ℝ → E) (P θ : ℝ) :
    curveCentering f P (1, θ) = centeredPrimitive (normalizedVelocity f) P θ := by
  simp [curveCentering]

theorem periodic_curveCentering {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ θ, deriv f θ ≠ 0) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic f P) (s : ℝ) :
    Function.Periodic (fun θ => curveCentering f P (s, θ)) P := by
  have hc := periodic_centeredPrimitive (continuous_normalizedVelocity hf hreg)
    hP (periodic_normalizedVelocity hp)
  intro θ
  simp only [curveCentering, hp θ, hc θ]

/-- Restoring the base point turns the initial endpoint of the centered
homotopy back into the original curve. -/
noncomputable def translatedCurveCentering (f : ℝ → E) (P : ℝ) (p : ℝ × ℝ) : E :=
  curveCentering f P p + f 0

/-- Restoring the base point preserves joint C¹ regularity of the centered
family, so the translated homotopy has the same regularity as its source. -/
theorem contDiff_translatedCurveCentering {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ θ, deriv f θ ≠ 0) (P : ℝ) :
    ContDiff ℝ 1 (translatedCurveCentering f P) := by
  exact (contDiff_curveCentering hf hreg P).add contDiff_const

theorem translatedCurveCentering_start (f : ℝ → E) (P θ : ℝ) :
    translatedCurveCentering f P (0, θ) = f θ := by
  simp [translatedCurveCentering, curveCentering_start]

theorem translatedCurveCentering_end (f : ℝ → E) (P θ : ℝ) :
    translatedCurveCentering f P (1, θ) =
      centeredPrimitive (normalizedVelocity f) P θ + f 0 := by
  simp [translatedCurveCentering, curveCentering_end]

theorem translatedCurveCentering_regular {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hreg : ∀ θ, deriv f θ ≠ 0)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic f P)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    deriv (fun t => translatedCurveCentering f P (s, t)) θ ≠ 0 := by
  change deriv (fun t => curveCentering f P (s, t) + f 0) θ ≠ 0
  rw [deriv_add_const]
  exact curveCentering_regular hf hreg hP hp hs θ

/-- Translation preserves periodicity of every spatial slice. -/
theorem periodic_translatedCurveCentering {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hreg : ∀ θ, deriv f θ ≠ 0)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic f P) (s : ℝ) :
    Function.Periodic (fun θ => translatedCurveCentering f P (s, θ)) P := by
  intro θ
  simp only [translatedCurveCentering, periodic_curveCentering hf hreg hP hp s θ]

/-- Explicit spatial derivative after restoring the base point. -/
theorem deriv_translatedCurveCentering {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hreg : ∀ θ, deriv f θ ≠ 0) (P s θ : ℝ) :
    deriv (fun t => translatedCurveCentering f P (s, t)) θ =
      (1 - s) • deriv f θ + s •
        (normalizedVelocity f θ - intervalMean (normalizedVelocity f) 0 P) := by
  rw [show (fun t => translatedCurveCentering f P (s, t)) =
      (fun t => curveCentering f P (s, t) + f 0) by rfl, deriv_add_const]
  exact (hasDerivAt_curveCentering hf hreg P s θ).deriv


end BenBelgacemBennequin
