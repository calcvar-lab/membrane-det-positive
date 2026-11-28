import BenBelgacemBennequin.SecantTriangle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Joint diagonal limit of the secant map

For a C¹ curve with nonzero velocity at `a`, the chord direction from `f s`
to `f t` converges to the unit tangent direction at `a` when `(s, t) → (a, a)`
with `s < t`, both endpoints moving. This is the continuity of the secant map
up to the diagonal needed in Hopf's triangle argument.
-/

namespace BenBelgacemBennequin

open scoped Topology
open Filter Set

/-- Uniform slope estimate near `a`: difference quotients over short
intervals around `a` are close to `deriv f a`. -/
theorem slope_close_deriv {f : ℝ → E2} (hf : ContDiff ℝ 1 f) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t : ℝ, s < t → |s - a| < δ → |t - a| < δ →
      ‖(t - s)⁻¹ • (f t - f s) - deriv f a‖ ≤ ε := by
  have hcont : ContinuousAt (deriv f) a := hf.continuous_deriv_one.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, fun s t hst hs ht => ?_⟩
  set v := deriv f a
  let g : ℝ → E2 := fun x => f x - x • v
  have hg : ∀ x ∈ Icc s t, HasDerivWithinAt g (deriv f x - v) (Icc s t) x := by
    intro x _
    have hfx : HasDerivAt f (deriv f x) x :=
      (hf.differentiable one_ne_zero x).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => y • v) v x := by
      simpa using (hasDerivAt_id x).smul_const v
    exact (hfx.sub hlin).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico s t, ‖deriv f x - v‖ ≤ ε := by
    intro x hx
    have hxa : dist x a < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := (abs_lt.mp hs).1; linarith [hx.1]
      · have := (abs_lt.mp ht).2; linarith [hx.2]
    have := hball hxa
    rw [dist_eq_norm] at this
    exact this.le
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hg hbound t
    ⟨hst.le, le_rfl⟩
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrew : (t - s)⁻¹ • (f t - f s) - v = (t - s)⁻¹ • (g t - g s) := by
    have hgd : g t - g s = (f t - f s) - (t - s) • v := by
      simp only [g, sub_smul]; abel
    rw [hgd, smul_sub (t - s)⁻¹ (f t - f s), smul_smul, inv_mul_cancel₀ hts.ne', one_smul]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hts)]
  calc (t - s)⁻¹ * ‖g t - g s‖ ≤ (t - s)⁻¹ * (ε * (t - s)) :=
        mul_le_mul_of_nonneg_left hmv (inv_pos.mpr hts).le
    _ = ε := by field_simp

/-- Difference quotients converge to the derivative when both endpoints
tend to `a` with `s < t`. -/
theorem tendsto_slope_diagonal {f : ℝ → E2} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (p.2 - p.1)⁻¹ • (f p.2 - f p.1))
      (𝓝[{p : ℝ × ℝ | p.1 < p.2}] (a, a)) (𝓝 (deriv f a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := slope_close_deriv hf a (half_pos hε)
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, a), dist p (a, a) < δ :=
    Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun _ h => h⟩
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with p hp hlt
  have h1 : |p.1 - a| < δ := by
    have := (Prod.dist_eq (x := p) (y := (a, a))) ▸ hp
    exact lt_of_le_of_lt (by rw [← Real.dist_eq]; exact le_max_left _ _) this
  have h2 : |p.2 - a| < δ := by
    have := (Prod.dist_eq (x := p) (y := (a, a))) ▸ hp
    exact lt_of_le_of_lt (by rw [← Real.dist_eq]; exact le_max_right _ _) this
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hclose p.1 p.2 hlt h1 h2) (half_lt_self hε)

/-- The secant map extends continuously to the diagonal of the ordered
triangle: as `(s, t) → (a, a)` with `s < t`, the chord direction converges to
the unit tangent direction at `a`. -/
theorem tendsto_secantDirection_diagonal {f : ℝ → E2} (hf : ContDiff ℝ 1 f)
    {a : ℝ} (hv : deriv f a ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => secantDirection f p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.1 < p.2}] (a, a)) (𝓝 (unitDirection (deriv f a))) := by
  have hlim := (continuousAt_unitDirection hv).tendsto.comp (tendsto_slope_diagonal hf a)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hpos : 0 < p.2 - p.1 := sub_pos.mpr hp
  change unitDirection ((p.2 - p.1)⁻¹ • (f p.2 - f p.1)) = unitDirection (f p.2 - f p.1)
  exact secant_unitDirection_smul_pos (inv_pos.mpr hpos)

end BenBelgacemBennequin
