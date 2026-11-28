import BenBelgacemBennequin.SeparatingNormal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Centering a nonconstant field of unit directions

The mean of a nonconstant continuous unit-vector field on a nontrivial
interval lies strictly inside the unit ball. Subtracting that mean
therefore produces a nowhere-zero field with zero integral. This is a
key analytic ingredient of the regular-homotopy construction.
-/

namespace BenBelgacemBennequin

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Average of a continuous vector field over a real interval. -/
noncomputable def intervalMean (q : ℝ → E) (a b : ℝ) : E :=
  (b - a)⁻¹ • ∫ t in a..b, q t

omit [CompleteSpace E] in
theorem norm_intervalMean_le_one {q : ℝ → E} {a b : ℝ} (hab : a < b)
    (hnorm : ∀ t ∈ Icc a b, ‖q t‖ = 1) : ‖intervalMean q a b‖ ≤ 1 := by
  have hT : 0 < b - a := sub_pos.mpr hab
  have hI : ‖∫ t in a..b, q t‖ ≤ b - a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := q) (by
        intro t ht
        rw [uIoc_of_le hab.le] at ht
        exact (hnorm t ⟨ht.1.le, ht.2⟩).le)
    simpa only [one_mul, abs_of_pos hT] using h
  unfold intervalMean
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hT.le)]
  calc
    (b - a)⁻¹ * ‖∫ t in a..b, q t‖ ≤ (b - a)⁻¹ * (b - a) :=
      mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hT.le)
    _ = 1 := inv_mul_cancel₀ hT.ne'

set_option maxHeartbeats 1000000 in
/-- Strict interior of the mean for a nonconstant continuous unit field.
This supplies the nonvanishing condition after centering a tangent field. -/
theorem norm_intervalMean_lt_one {q : ℝ → E} {a b : ℝ} (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hnorm : ∀ t ∈ Icc a b, ‖q t‖ = 1)
    (hnonconstant : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, q s ≠ q t) :
    ‖intervalMean q a b‖ < 1 := by
  let c := intervalMean q a b
  have hle : ‖c‖ ≤ 1 := norm_intervalMean_le_one hab hnorm
  by_contra hnot
  have hc : ‖c‖ = 1 := le_antisymm hle (le_of_not_gt hnot)
  have hex : ∃ z ∈ Icc a b, c ≠ q z := by
    obtain ⟨s, hs, t, ht, hst⟩ := hnonconstant
    by_cases hcs : c = q s
    · refine ⟨t, ht, ?_⟩
      intro hct
      exact hst (hcs.symm.trans hct)
    · exact ⟨s, hs, hcs⟩
  have hi : IntervalIntegrable q volume a b := hq.intervalIntegrable_of_Icc hab.le
  have hstrict : (∫ t in a..b, ⟪c, q t⟫) < b - a := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuousOn_const.inner hq) continuousOn_const (by
        intro t ht
        have hb := real_inner_le_norm c (q t)
        simpa only [hc, hnorm t ⟨ht.1.le, ht.2⟩, one_mul] using hb) (by
        obtain ⟨z, hz, hneq⟩ := hex
        exact ⟨z, hz, (inner_lt_one_iff_real_of_norm_eq_one hc (hnorm z hz)).mpr hneq⟩)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using h
  have hI : (∫ t in a..b, q t) = (b - a) • c := by
    simp only [c, intervalMean, smul_smul]
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul]
  have hmap := (innerSL ℝ c).intervalIntegral_comp_comm hi
  have heq : (∫ t in a..b, ⟪c, q t⟫) = b - a := by
    simp only [innerSL_apply_apply] at hmap
    rw [hmap, hI]
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, hc,
      one_pow, mul_one]
  linarith

/-- Centering a nonconstant unit field does not create a zero. -/
theorem centered_unit_field_ne_zero {q : ℝ → E} {a b : ℝ} (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hnorm : ∀ t ∈ Icc a b, ‖q t‖ = 1)
    (hnonconstant : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, q s ≠ q t)
    {t : ℝ} (ht : t ∈ Icc a b) : q t - intervalMean q a b ≠ 0 := by
  intro hz
  have heq := sub_eq_zero.mp hz
  have hc := norm_intervalMean_lt_one hab hq hnorm hnonconstant
  rw [← heq, hnorm t ht] at hc
  exact (lt_irrefl 1) hc

/-- The centered field has integral zero, so its primitive closes up. -/
theorem integral_centered_field {q : ℝ → E} {a b : ℝ} (hab : a < b)
    (hq : IntervalIntegrable q volume a b) :
    (∫ t in a..b, q t - intervalMean q a b) = 0 := by
  rw [intervalIntegral.integral_sub hq intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [intervalMean, smul_smul]
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul, sub_self]

omit [CompleteSpace E] in
/-- Interpolating an arbitrary positive speed times a unit direction
with its centered unit direction preserves nonvanishing. This avoids
the need to reparametrize a curve by arc length. -/
theorem speed_to_centered_direction_ne_zero {u c : E} {a s : ℝ}
    (hu : ‖u‖ = 1) (hc : ‖c‖ < 1) (ha : 0 < a) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • (a • u) + s • (u - c) ≠ 0 := by
  by_cases hs0 : s = 0
  · simp only [hs0, sub_zero, one_smul, zero_smul, add_zero]
    exact smul_ne_zero ha.ne' (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  let d := (1 - s) * a + s
  have hd : 0 ≤ d := by
    exact add_nonneg (mul_nonneg (by linarith [hs.2]) ha.le) hs.1
  have heq : (1 - s) • (a • u) + s • (u - c) = d • u - s • c := by
    dsimp [d]
    module
  rw [heq]
  have hreverse := norm_sub_norm_le (d • u) (s • c)
  rw [norm_smul_of_nonneg hd, hu, mul_one, norm_smul_of_nonneg hs.1] at hreverse
  have hpositive : 0 < d - s * ‖c‖ := by
    have hp : 0 < s * (1 - ‖c‖) := mul_pos hspos (by linarith)
    have hp' : 0 ≤ (1 - s) * a := mul_nonneg (by linarith [hs.2]) ha.le
    dsimp [d]
    nlinarith
  exact norm_pos_iff.mp (lt_of_lt_of_le hpositive hreverse)

end BenBelgacemBennequin
