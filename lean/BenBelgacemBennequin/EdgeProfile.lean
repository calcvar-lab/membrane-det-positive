import BenBelgacemBennequin.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The transverse profile of the edge smoothing

`edgeG t = ¼ (t+1)₊² - ¼ (t-1)₊²` vanishes for `t ≤ -1`, equals `t` for
`t ≥ 1`, is C¹ with derivative `edgeH t = ½ ((t+1)₊ - (t-1)₊) ∈ [0,1]`, and
`edgeH t + edgeH (-t) = 1`. This replaces the exponential profile of the
note by a piecewise quadratic one with the same properties (and the better
constant `1` instead of `4e⁻²`). The vector profile
`edgeProfile a b t = edgeG t • a - edgeG (-t) • b` equals `t • a` for `t ≥ 1`
and `t • b` for `t ≤ -1`, with derivative `edgeH t • a + edgeH (-t) • b`.
-/

namespace BenBelgacemBennequin

open Filter Asymptotics
open scoped Topology

/-- Squared positive part. -/
noncomputable def sqPos (u : ℝ) : ℝ := (max 0 u) ^ 2

theorem hasDerivAt_sqPos (u : ℝ) : HasDerivAt sqPos (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h : sqPos =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp [sqPos, max_eq_left (show v < 0 from hv).le]
    rw [max_eq_left hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq h
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h : ℝ => sqPos (0 + h) - sqPos 0 - h • (0 : ℝ)) =O[𝓝 0]
        fun h => h ^ 2 := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      simp only [zero_add, sqPos, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_zero, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      rcases le_total h 0 with hh | hh
      · rw [max_eq_left hh]; nlinarith [sq_nonneg h]
      · rw [max_eq_right hh]
    exact hbig.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 2))
  · have h : sqPos =ᶠ[𝓝 u] fun v => v ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      simp [sqPos, max_eq_right (show 0 < v from hv).le]
    rw [max_eq_right hu.le]
    have := hasDerivAt_pow 2 u
    norm_num at this
    exact this.congr_of_eventuallyEq h

/-- The scalar transverse profile. -/
noncomputable def edgeG (t : ℝ) : ℝ := sqPos (t + 1) / 4 - sqPos (t - 1) / 4

/-- Its derivative. -/
noncomputable def edgeH (t : ℝ) : ℝ := (max 0 (t + 1) - max 0 (t - 1)) / 2

theorem hasDerivAt_edgeG (t : ℝ) : HasDerivAt edgeG (edgeH t) t := by
  have h1 := (hasDerivAt_sqPos (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
  have h2 := (hasDerivAt_sqPos (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)
  have := (h1.div_const 4).sub (h2.div_const 4)
  unfold edgeG
  convert this using 1 <;> first | rfl | (unfold edgeH; ring)

theorem continuous_edgeH : Continuous edgeH := by
  unfold edgeH; fun_prop

theorem contDiff_edgeG : ContDiff ℝ 1 edgeG := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_edgeG t).differentiableAt, ?_⟩
  rw [show deriv edgeG = edgeH from funext fun t => (hasDerivAt_edgeG t).deriv]
  exact continuous_edgeH

theorem edgeG_of_le {t : ℝ} (ht : t ≤ -1) : edgeG t = 0 := by
  simp [edgeG, sqPos, max_eq_left (by linarith : t + 1 ≤ 0),
    max_eq_left (by linarith : t - 1 ≤ 0)]

theorem edgeG_of_ge {t : ℝ} (ht : 1 ≤ t) : edgeG t = t := by
  simp only [edgeG, sqPos, max_eq_right (by linarith : (0 : ℝ) ≤ t + 1),
    max_eq_right (by linarith : (0 : ℝ) ≤ t - 1)]
  ring

theorem edgeH_nonneg (t : ℝ) : 0 ≤ edgeH t := by
  unfold edgeH
  have : max 0 (t - 1) ≤ max 0 (t + 1) := max_le_max le_rfl (by linarith)
  linarith

theorem edgeH_le_one (t : ℝ) : edgeH t ≤ 1 := by
  unfold edgeH
  rcases le_total (t + 1) 0 with h | h <;> rcases le_total (t - 1) 0 with h' | h' <;>
    simp [max_eq_left, max_eq_right, *] <;> linarith

theorem max_zero_sub_max_zero_neg (a : ℝ) : max 0 a - max 0 (-a) = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem edgeH_add_edgeH_neg (t : ℝ) : edgeH t + edgeH (-t) = 1 := by
  have h1 := max_zero_sub_max_zero_neg (t + 1)
  have h2 := max_zero_sub_max_zero_neg (1 - t)
  simp only [edgeH]
  rw [show -(t + 1) = -t - 1 by ring] at h1
  rw [show -(1 - t) = t - 1 by ring] at h2
  rw [show -t + 1 = 1 - t by ring]
  linarith

theorem edgeH_of_ge {t : ℝ} (ht : 1 ≤ t) : edgeH t = 1 := by
  simp only [edgeH, max_eq_right (by linarith : (0 : ℝ) ≤ t + 1),
    max_eq_right (by linarith : (0 : ℝ) ≤ t - 1)]; ring

theorem edgeH_of_le {t : ℝ} (ht : t ≤ -1) : edgeH t = 0 := by
  simp [edgeH, max_eq_left (by linarith : t + 1 ≤ 0), max_eq_left (by linarith : t - 1 ≤ 0)]

/-- `|g(t) - t h(t)| ≤ 1/4`. -/
theorem abs_edgeG_sub_mul_edgeH_le (t : ℝ) : |edgeG t - t * edgeH t| ≤ 1 / 4 := by
  rcases le_total t (-1) with h | h
  · rw [edgeG_of_le h, edgeH_of_le h]; norm_num
  rcases le_total 1 t with h' | h'
  · rw [edgeG_of_ge h', edgeH_of_ge h']; norm_num
  have e1 : edgeG t = (t + 1) ^ 2 / 4 := by
    simp [edgeG, sqPos, max_eq_right (by linarith : (0 : ℝ) ≤ t + 1),
      max_eq_left (by linarith : t - 1 ≤ 0)]
  have e2 : edgeH t = (t + 1) / 2 := by
    simp [edgeH, max_eq_right (by linarith : (0 : ℝ) ≤ t + 1),
      max_eq_left (by linarith : t - 1 ≤ 0)]
  rw [e1, e2, abs_le]
  constructor <;> nlinarith [sq_nonneg t]

/-- `|g(t) - t₊| ≤ 1/4`. -/
theorem abs_edgeG_sub_posPart_le (t : ℝ) : |edgeG t - max 0 t| ≤ 1 / 4 := by
  rcases le_total t (-1) with h | h
  · rw [edgeG_of_le h, max_eq_left (by linarith)]; norm_num
  rcases le_total 1 t with h' | h'
  · rw [edgeG_of_ge h', max_eq_right (by linarith)]; norm_num
  have e1 : edgeG t = (t + 1) ^ 2 / 4 := by
    simp [edgeG, sqPos, max_eq_right (by linarith : (0 : ℝ) ≤ t + 1),
      max_eq_left (by linarith : t - 1 ≤ 0)]
  rw [e1, abs_le]
  rcases le_total t 0 with h0 | h0
  · rw [max_eq_left h0]; constructor <;> nlinarith
  · rw [max_eq_right h0]; constructor <;> nlinarith

/-! ### The vector profile -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transverse profile `G(t) = g(t) a - g(-t) b`. -/
noncomputable def edgeProfile (a b : F) (t : ℝ) : F := edgeG t • a - edgeG (-t) • b

/-- Its derivative `G'(t) = h(t) a + h(-t) b`. -/
noncomputable def edgeProfileDeriv (a b : F) (t : ℝ) : F := edgeH t • a + edgeH (-t) • b

theorem hasDerivAt_edgeProfile (a b : F) (t : ℝ) :
    HasDerivAt (edgeProfile a b) (edgeProfileDeriv a b t) t := by
  have h1 := (hasDerivAt_edgeG t).smul_const a
  have h2 := ((hasDerivAt_edgeG (-t)).comp t (hasDerivAt_neg t)).smul_const b
  unfold edgeProfile
  convert h1.sub h2 using 1 <;> first | rfl |
    (simp only [edgeProfileDeriv, mul_neg, mul_one, neg_smul, sub_neg_eq_add]) |
    (funext y; simp [Function.comp_def])

theorem contDiff_edgeProfile (a b : F) : ContDiff ℝ 1 (edgeProfile a b) :=
  (contDiff_edgeG.smul contDiff_const).sub ((contDiff_edgeG.comp contDiff_neg).smul contDiff_const)

/-- The broken line `η(t) = t a` for `t ≥ 0`, `t b` for `t ≤ 0`. -/
noncomputable def brokenLine (a b : F) (t : ℝ) : F := max 0 t • a - max 0 (-t) • b

theorem edgeProfile_of_ge {a b : F} {t : ℝ} (ht : 1 ≤ t) : edgeProfile a b t = t • a := by
  simp [edgeProfile, edgeG_of_ge ht, edgeG_of_le (by linarith : -t ≤ -1)]

theorem edgeProfile_of_le {a b : F} {t : ℝ} (ht : t ≤ -1) : edgeProfile a b t = t • b := by
  simp [edgeProfile, edgeG_of_le ht, edgeG_of_ge (by linarith : 1 ≤ -t), neg_smul]

theorem edgeProfile_eq_brokenLine {a b : F} {t : ℝ} (ht : 1 ≤ |t|) :
    edgeProfile a b t = brokenLine a b t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rw [edgeProfile_of_ge ht]
    simp [brokenLine, max_eq_right h, max_eq_left (by linarith : -t ≤ 0)]
  · rw [abs_of_nonpos h] at ht
    rw [edgeProfile_of_le (by linarith)]
    simp [brokenLine, max_eq_left h, max_eq_right (by linarith : 0 ≤ -t), neg_smul]

theorem norm_edgeProfileDeriv_le (a b : F) (t : ℝ) :
    ‖edgeProfileDeriv a b t‖ ≤ ‖a‖ + ‖b‖ := by
  unfold edgeProfileDeriv
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [norm_smul, Real.norm_eq_abs] <;>
    [rw [abs_of_nonneg (edgeH_nonneg t)]; rw [abs_of_nonneg (edgeH_nonneg (-t))]] <;>
    [exact mul_le_of_le_one_left (norm_nonneg _) (edgeH_le_one t);
     exact mul_le_of_le_one_left (norm_nonneg _) (edgeH_le_one (-t))]

theorem norm_edgeProfile_sub_mul_deriv_le (a b : F) (t : ℝ) :
    ‖edgeProfile a b t - t • edgeProfileDeriv a b t‖ ≤ (‖a‖ + ‖b‖) / 4 := by
  have e : edgeProfile a b t - t • edgeProfileDeriv a b t =
      (edgeG t - t * edgeH t) • a - (edgeG (-t) - (-t) * edgeH (-t)) • b := by
    simp only [edgeProfile, edgeProfileDeriv, smul_add, smul_smul, sub_smul]; module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_edgeG_sub_mul_edgeH_le t
  have h2 := abs_edgeG_sub_mul_edgeH_le (-t)
  nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg (edgeG t - t * edgeH t),
    abs_nonneg (edgeG (-t) - -t * edgeH (-t))]

theorem norm_edgeProfile_sub_brokenLine_le (a b : F) (t : ℝ) :
    ‖edgeProfile a b t - brokenLine a b t‖ ≤ (‖a‖ + ‖b‖) / 4 := by
  have e : edgeProfile a b t - brokenLine a b t =
      (edgeG t - max 0 t) • a - (edgeG (-t) - max 0 (-t)) • b := by
    simp only [edgeProfile, brokenLine, sub_smul]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_edgeG_sub_posPart_le t
  have h2 := abs_edgeG_sub_posPart_le (-t)
  nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg (edgeG t - max 0 t),
    abs_nonneg (edgeG (-t) - max 0 (-t))]

end BenBelgacemBennequin
