import BenBelgacemBennequin.PlaneAngles
import BenBelgacemBennequin.RegularPrimitive
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interpolating angle lifts with a common nonzero increment

Linear interpolation of real angle lifts preserves their common integer
increment. Integrating the centered directions produces closed regular C¹
curves, continuously depending on the interpolation parameter together with
their spatial derivatives. Joint C¹ regularity is not asserted here.
-/

namespace BenBelgacemBennequin

open Set MeasureTheory

@[simp] theorem angleDirection_add_pi (a : ℝ) :
    angleDirection (a + Real.pi) = -angleDirection a := by
  simp only [angleDirection, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_add]

@[simp] theorem angleDirection_sub_pi (a : ℝ) :
    angleDirection (a - Real.pi) = -angleDirection a := by
  simp only [angleDirection, Real.cos_sub_pi, Real.sin_sub_pi, neg_smul, neg_add]

theorem neg_angleDirection_ne (a : ℝ) : -angleDirection a ≠ angleDirection a := by
  intro h
  have hzero : (2 : ℝ) • angleDirection a = 0 := by
    rw [two_smul]
    nth_rw 2 [← h]
    exact add_neg_cancel _
  have hn : angleDirection a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_angleDirection]; norm_num)
  exact smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn hzero

/-- A nonzero integer angle increment forces a nonconstant unit field. -/
theorem angleDirection_nonconstant {φ : ℝ → ℝ} (hφ : Continuous φ)
    {P : ℝ} (hP : 0 < P) {k : ℤ} (hk : k ≠ 0)
    (hinc : ∀ t, φ (t + P) = φ t + (k : ℝ) * (2 * Real.pi)) :
    ∃ s ∈ Icc (0 : ℝ) P, ∃ t ∈ Icc (0 : ℝ) P,
      angleDirection (φ s) ≠ angleDirection (φ t) := by
  have he : φ P = φ 0 + (k : ℝ) * (2 * Real.pi) := by
    simpa only [zero_add] using hinc 0
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hmem : φ 0 - Real.pi ∈ Icc (φ P) (φ 0) := by
      rw [he]
      constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨t, ht, hv⟩ := intermediate_value_Icc' hP.le hφ.continuousOn hmem
    refine ⟨t, ht, 0, ⟨le_rfl, hP.le⟩, ?_⟩
    rw [hv, angleDirection_sub_pi]
    exact neg_angleDirection_ne _
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hmem : φ 0 + Real.pi ∈ Icc (φ 0) (φ P) := by
      rw [he]
      constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨t, ht, hv⟩ := intermediate_value_Icc hP.le hφ.continuousOn hmem
    refine ⟨t, ht, 0, ⟨le_rfl, hP.le⟩, ?_⟩
    rw [hv, angleDirection_add_pi]
    exact neg_angleDirection_ne _

noncomputable def interpolatedAngle (φ₀ φ₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - p.1) * φ₀ p.2 + p.1 * φ₁ p.2

theorem continuous_interpolatedAngle {φ₀ φ₁ : ℝ → ℝ}
    (h₀ : Continuous φ₀) (h₁ : Continuous φ₁) : Continuous (interpolatedAngle φ₀ φ₁) :=
  ((continuous_const.sub continuous_fst).mul (h₀.comp continuous_snd)).add
    (continuous_fst.mul (h₁.comp continuous_snd))

theorem interpolatedAngle_increment {φ₀ φ₁ : ℝ → ℝ} {P : ℝ} {k : ℤ}
    (h₀ : ∀ t, φ₀ (t + P) = φ₀ t + (k : ℝ) * (2 * Real.pi))
    (h₁ : ∀ t, φ₁ (t + P) = φ₁ t + (k : ℝ) * (2 * Real.pi)) (s t : ℝ) :
    interpolatedAngle φ₀ φ₁ (s, t + P) =
      interpolatedAngle φ₀ φ₁ (s, t) + (k : ℝ) * (2 * Real.pi) := by
  simp only [interpolatedAngle, h₀, h₁]
  ring

noncomputable def interpolatedDirections (φ₀ φ₁ : ℝ → ℝ) (p : ℝ × ℝ) : E2 :=
  angleDirection (interpolatedAngle φ₀ φ₁ p)

theorem continuous_interpolatedDirections {φ₀ φ₁ : ℝ → ℝ}
    (h₀ : Continuous φ₀) (h₁ : Continuous φ₁) : Continuous (interpolatedDirections φ₀ φ₁) :=
  continuous_angleDirection.comp (continuous_interpolatedAngle h₀ h₁)

theorem periodic_interpolatedDirections {φ₀ φ₁ : ℝ → ℝ} {P : ℝ} {k : ℤ}
    (h₀ : ∀ t, φ₀ (t + P) = φ₀ t + (k : ℝ) * (2 * Real.pi))
    (h₁ : ∀ t, φ₁ (t + P) = φ₁ t + (k : ℝ) * (2 * Real.pi)) (s : ℝ) :
    Function.Periodic (fun t => interpolatedDirections φ₀ φ₁ (s, t)) P := by
  intro t
  apply (angleDirection_eq_iff_exp_eq _ _).mpr
  apply Circle.exp_eq_exp.mpr
  exact ⟨k, interpolatedAngle_increment h₀ h₁ s t⟩

theorem nonconstant_interpolatedDirections {φ₀ φ₁ : ℝ → ℝ}
    (hc₀ : Continuous φ₀) (hc₁ : Continuous φ₁) {P : ℝ} (hP : 0 < P)
    {k : ℤ} (hk : k ≠ 0)
    (h₀ : ∀ t, φ₀ (t + P) = φ₀ t + (k : ℝ) * (2 * Real.pi))
    (h₁ : ∀ t, φ₁ (t + P) = φ₁ t + (k : ℝ) * (2 * Real.pi)) (s : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) P, ∃ v ∈ Icc (0 : ℝ) P,
      interpolatedDirections φ₀ φ₁ (s, u) ≠ interpolatedDirections φ₀ φ₁ (s, v) :=
  angleDirection_nonconstant
    ((continuous_interpolatedAngle hc₀ hc₁).comp (continuous_const.prodMk continuous_id))
    hP hk (interpolatedAngle_increment h₀ h₁ s)

@[simp] theorem interpolatedDirections_start (φ₀ φ₁ : ℝ → ℝ) (t : ℝ) :
    interpolatedDirections φ₀ φ₁ (0, t) = angleDirection (φ₀ t) := by
  simp [interpolatedDirections, interpolatedAngle]

@[simp] theorem interpolatedDirections_end (φ₀ φ₁ : ℝ → ℝ) (t : ℝ) :
    interpolatedDirections φ₀ φ₁ (1, t) = angleDirection (φ₁ t) := by
  simp [interpolatedDirections, interpolatedAngle]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Integrate and center a continuous family of vector fields. -/
noncomputable def centeredFamily (q : ℝ × ℝ → E) (P : ℝ) (p : ℝ × ℝ) : E :=
  centeredPrimitive (fun t => q (p.1, t)) P p.2

omit [CompleteSpace E] in
theorem continuous_family_mean {q : ℝ × ℝ → E} (hq : Continuous q) (P : ℝ) :
    Continuous (fun s => intervalMean (fun t => q (s, t)) 0 P) := by
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (s : ℝ) (t : ℝ) => q (s, t)) hq 0 P).const_smul ((P - 0)⁻¹)

omit [CompleteSpace E] in
theorem continuous_centeredFamily {q : ℝ × ℝ → E} (hq : Continuous q) (P : ℝ) :
    Continuous (centeredFamily q P) := by
  have hm : Continuous (fun p : ℝ × ℝ => intervalMean (fun t => q (p.1, t)) 0 P) :=
    (continuous_family_mean hq P).comp continuous_fst
  exact intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0)
    (f := fun s t => q (s, t) - intervalMean (fun θ => q (s, θ)) 0 P) (hq.sub hm)

theorem deriv_centeredFamily {q : ℝ × ℝ → E} (hq : Continuous q) (P s t : ℝ) :
    deriv (fun θ => centeredFamily q P (s, θ)) t =
      q (s, t) - intervalMean (fun θ => q (s, θ)) 0 P :=
  deriv_centeredPrimitive (hq.comp (continuous_const.prodMk continuous_id)) P t

theorem continuous_deriv_centeredFamily {q : ℝ × ℝ → E} (hq : Continuous q) (P : ℝ) :
    Continuous (fun p : ℝ × ℝ => deriv (fun θ => centeredFamily q P (p.1, θ)) p.2) := by
  simp_rw [deriv_centeredFamily hq]
  exact hq.sub ((continuous_family_mean hq P).comp continuous_fst)

/-- The centered angle interpolation gives closed regular curves at every
parameter, continuously together with their spatial derivatives. -/
theorem centeredAngleFamily_regular {φ₀ φ₁ : ℝ → ℝ}
    (hc₀ : Continuous φ₀) (hc₁ : Continuous φ₁) {P : ℝ} (hP : 0 < P)
    {k : ℤ} (hk : k ≠ 0)
    (h₀ : ∀ t, φ₀ (t + P) = φ₀ t + (k : ℝ) * (2 * Real.pi))
    (h₁ : ∀ t, φ₁ (t + P) = φ₁ t + (k : ℝ) * (2 * Real.pi)) (s : ℝ) :
    ContDiff ℝ 1 (fun θ => centeredFamily (interpolatedDirections φ₀ φ₁) P (s, θ)) ∧
    Function.Periodic (fun θ => centeredFamily (interpolatedDirections φ₀ φ₁) P (s, θ)) P ∧
    (∀ θ, deriv (fun t => centeredFamily (interpolatedDirections φ₀ φ₁) P (s, t)) θ ≠ 0) :=
  centeredPrimitive_regular_closed
    ((continuous_interpolatedDirections hc₀ hc₁).comp (continuous_const.prodMk continuous_id))
    hP (periodic_interpolatedDirections h₀ h₁ s)
    (fun _ => norm_angleDirection _)
    (nonconstant_interpolatedDirections hc₀ hc₁ hP hk h₀ h₁ s)

@[simp] theorem centeredAngleFamily_start (φ₀ φ₁ : ℝ → ℝ) (P t : ℝ) :
    centeredFamily (interpolatedDirections φ₀ φ₁) P (0, t) =
      centeredPrimitive (fun θ => angleDirection (φ₀ θ)) P t := by
  simp only [centeredFamily, interpolatedDirections_start]

@[simp] theorem centeredAngleFamily_end (φ₀ φ₁ : ℝ → ℝ) (P t : ℝ) :
    centeredFamily (interpolatedDirections φ₀ φ₁) P (1, t) =
      centeredPrimitive (fun θ => angleDirection (φ₁ θ)) P t := by
  simp only [centeredFamily, interpolatedDirections_end]

end BenBelgacemBennequin
