import BenBelgacemBennequin.CompactBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A radial cutoff with small logarithmic derivative

The transition takes place between `R * exp (-L)` and `R`. Increasing `L`
makes `r * τ'(r)` uniformly small without changing the outer radius.
The interpolation of the vector-valued map itself is not yet proved here.
-/

namespace BenBelgacemBennequin

open Filter Set
open scoped Topology

/-- The fixed smooth transition has a globally bounded derivative. -/
theorem exists_smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨C, hC, hb⟩ := exists_norm_upper_bound
    (K := Icc (0 : ℝ) 1) isCompact_Icc ⟨0, by simp⟩ hc.continuousOn
  refine ⟨C, hC, fun t => ?_⟩
  by_cases ht0 : t < 0
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds ht0] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [heq.deriv_eq, deriv_const, abs_zero]
    exact hC
  by_cases ht1 : 1 < t
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [lt_mem_nhds ht1] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [heq.deriv_eq, deriv_const, abs_zero]
    exact hC
  simpa only [Real.norm_eq_abs] using hb t ⟨le_of_not_gt ht0, le_of_not_gt ht1⟩

/-- The logarithmic radial transition, viewed as a total real function.
Only positive radii are used in the smoothing construction. -/
noncomputable def logarithmicCutoff (R L r : ℝ) : ℝ :=
  Real.smoothTransition ((Real.log r - Real.log R + L) / L)

theorem logarithmicCutoff_mem_Icc (R L r : ℝ) :
    logarithmicCutoff R L r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem logarithmicCutoff_eq_one {R L r : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hr : R ≤ r) : logarithmicCutoff R L r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hL).mpr
  have hlog := Real.log_le_log hR hr
  linarith

theorem logarithmicCutoff_eq_zero {R L r : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hr : 0 < r) (hsmall : r ≤ R * Real.exp (-L)) :
    logarithmicCutoff R L r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg ?_ hL.le
  have hlog := Real.log_le_log hr hsmall
  rw [Real.log_mul hR.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  linarith

theorem hasDerivAt_logarithmicCutoff {R L r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (logarithmicCutoff R L)
      (deriv Real.smoothTransition ((Real.log r - Real.log R + L) / L) * (r⁻¹ / L)) r := by
  have hχ : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hlog := (((Real.hasDerivAt_log hr).sub_const (Real.log R)).add_const L).div_const L
  change HasDerivAt (Real.smoothTransition ∘ (fun y => (Real.log y - Real.log R + L) / L)) _ r
  exact (hχ _).hasDerivAt.comp r hlog

theorem contDiffOn_logarithmicCutoff (R L : ℝ) :
    ContDiffOn ℝ 1 (logarithmicCutoff R L) (Ioi 0) := by
  intro r hr
  have hlog : ContDiffAt ℝ 1 Real.log r := Real.contDiffAt_log.mpr (ne_of_gt hr)
  exact (Real.smoothTransition.contDiffAt.comp r
    (((hlog.sub contDiffAt_const).add contDiffAt_const).div_const L)).contDiffWithinAt

/-- The weighted radial derivative is bounded by the transition
derivative bound divided by the logarithmic width. -/
theorem logarithmicCutoff_deriv_bound {C R L r : ℝ}
    (hC : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C)
    (hL : 0 < L) (hr : 0 < r) :
    |r * deriv (logarithmicCutoff R L) r| ≤ C / L := by
  rw [(hasDerivAt_logarithmicCutoff hr.ne').deriv]
  have heq (d : ℝ) : r * (d * (r⁻¹ / L)) = d / L := by
    field_simp
  rw [heq, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (hC _) hL.le

/-- A complete scalar cutoff for the conical construction, including
the exact smallness condition used to preserve the Jacobian. -/
theorem exists_radial_cutoff {m M R : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ τ : ℝ → ℝ, ∃ r₀ : ℝ,
      0 < r₀ ∧ r₀ < R ∧ ContDiffOn ℝ 1 τ (Ioi 0) ∧
      (∀ r, τ r ∈ Icc (0 : ℝ) 1) ∧
      (∀ r, 0 < r → r ≤ r₀ → τ r = 0) ∧
      (∀ r, R ≤ r → τ r = 1) ∧
      (∀ r, 0 < r → |r * deriv τ r| * M ≤ m / 2) := by
  obtain ⟨C, hC, hCb⟩ := exists_smoothTransition_deriv_bound
  let L := 1 + 2 * C * M / m
  have hratio : 0 ≤ 2 * C * M / m := div_nonneg (by positivity) hm.le
  have hL : 0 < L := by dsimp [L]; linarith
  have hscale : C * M / L ≤ m / 2 := by
    apply (div_le_iff₀ hL).mpr
    dsimp [L]
    field_simp
    nlinarith
  refine ⟨logarithmicCutoff R L, R * Real.exp (-L),
    mul_pos hR (Real.exp_pos _), ?_, contDiffOn_logarithmicCutoff R L,
    logarithmicCutoff_mem_Icc R L, ?_, ?_, ?_⟩
  · exact (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL)) hR).trans_eq
      (mul_one R)
  · intro r hr hsmall
    exact logarithmicCutoff_eq_zero hR hL hr hsmall
  · intro r hr
    exact logarithmicCutoff_eq_one hR hL hr
  · intro r hr
    have hb := mul_le_mul_of_nonneg_right (logarithmicCutoff_deriv_bound (R := R) hCb hL hr) hM
    calc
      |r * deriv (logarithmicCutoff R L) r| * M ≤ C / L * M := hb
      _ = C * M / L := by ring
      _ ≤ m / 2 := hscale

end BenBelgacemBennequin
