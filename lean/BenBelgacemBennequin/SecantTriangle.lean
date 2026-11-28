import BenBelgacemBennequin.EuclideanPlane
import BenBelgacemBennequin.SeparatingNormal
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Secant directions away from the diagonal

The first ingredient for Hopf's turning theorem: on the strict triangle,
embeddedness makes the chord direction well-defined and unit length. The
extension to the diagonal by the tangent, and the boundary degree argument,
remain separate obligations.
-/

namespace BenBelgacemBennequin

open scoped Topology
open Filter

/-- Unit direction of the chord from `f s` to `f t`; defined when the chord
is nonzero. -/
noncomputable def secantDirection (f : ℝ → E2) (s t : ℝ) : E2 :=
  (‖f t - f s‖⁻¹) • (f t - f s)

theorem continuousAt_unitDirection {u : E2} (hu : u ≠ 0) :
    ContinuousAt unitDirection u := by
  change ContinuousAt (fun x : E2 => ‖x‖⁻¹ • x) u
  exact (ContinuousAt.inv₀ continuousAt_id.norm (norm_ne_zero_iff.mpr hu)).smul
    continuousAt_id

/-- The secant direction varies continuously with its endpoint as long as
the chord stays nonzero. -/
theorem continuousAt_secantDirection {f : ℝ → E2} (hf : Continuous f)
    {s t : ℝ} (h : f t ≠ f s) :
    ContinuousAt (fun x => secantDirection f s x) t := by
  have hmap : ContinuousAt (fun x : ℝ => f x - f s) t :=
    hf.continuousAt.sub continuousAt_const
  have hnorm : f t - f s ≠ 0 := sub_ne_zero.mpr h
  change ContinuousAt (fun x : ℝ => unitDirection (f x - f s)) t

  exact ContinuousAt.comp' (f := fun x : ℝ => f x - f s)
    (continuousAt_unitDirection hnorm) hmap

/-- Joint continuity of the secant map at every point off the diagonal. -/
theorem continuousAt_secantDirection_pair {f : ℝ → E2} (hf : Continuous f)
    {s t : ℝ} (h : f t ≠ f s) :
    ContinuousAt (fun p : ℝ × ℝ => secantDirection f p.1 p.2) (s, t) := by
  have hmap : ContinuousAt (fun p : ℝ × ℝ => f p.2 - f p.1) (s, t) := by
    exact (hf.continuousAt.comp continuousAt_snd).sub
      (hf.continuousAt.comp continuousAt_fst)
  have hnorm : f t - f s ≠ 0 := sub_ne_zero.mpr h
  exact ContinuousAt.comp' (f := fun p : ℝ × ℝ => f p.2 - f p.1)
    (continuousAt_unitDirection hnorm) hmap

theorem secant_unitDirection_smul_pos {u : E2} {c : ℝ} (hc : 0 < c) :
    unitDirection (c • u) = unitDirection u := by
  by_cases hu : u = 0
  · simp [hu, unitDirection]
  · simp only [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    rw [smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hu]

theorem secant_unitDirection_smul_neg {u : E2} {c : ℝ} (hc : c < 0) :
    unitDirection (c • u) = -unitDirection u := by
  rw [show c • u = (-c) • (-u) by simp]
  rw [secant_unitDirection_smul_pos (neg_pos.mpr hc)]
  simp [unitDirection]

/-- As the right endpoint approaches its left endpoint, the chord direction
converges to the direction of the nonzero tangent. This is the diagonal
boundary value needed for the secant map in Hopf's triangle argument. -/
theorem tendsto_secantDirection_right {f : ℝ → E2} {a : ℝ} {v : E2}
    (hderiv : HasDerivAt f v a) (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => secantDirection f a (a + t)) (𝓝[>] (0 : ℝ))
      (𝓝 (unitDirection v)) := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (f (a + t) - f a))
      (𝓝[>] (0 : ℝ)) (𝓝 v) := hderiv.tendsto_slope_zero_right
  have hnorm := (continuousAt_unitDirection hv).tendsto.comp hslope
  apply hnorm.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  change unitDirection (t⁻¹ • (f (a + t) - f a)) =
    unitDirection (f (a + t) - f a)
  rw [secant_unitDirection_smul_pos (inv_pos.mpr htpos)]

/-- From the left, the chord direction converges to the reversed tangent. -/
theorem tendsto_secantDirection_left {f : ℝ → E2} {a : ℝ} {v : E2}
    (hderiv : HasDerivAt f v a) (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => secantDirection f a (a + t)) (𝓝[<] (0 : ℝ))
      (𝓝 (-unitDirection v)) := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (f (a + t) - f a))
      (𝓝[<] (0 : ℝ)) (𝓝 v) := hderiv.tendsto_slope_zero_left
  have hlim := (continuousAt_unitDirection (neg_ne_zero.mpr hv)).tendsto.comp hslope.neg
  have hresult : Tendsto (fun t : ℝ => secantDirection f a (a + t))
      (𝓝[<] (0 : ℝ)) (𝓝 (unitDirection (-v))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htneg : t < 0 := ht
    change unitDirection (-(t⁻¹ • (f (a + t) - f a))) =
      unitDirection (f (a + t) - f a)
    have hchord : f (a + t) - f a = t • (t⁻¹ • (f (a + t) - f a)) := by
      calc
        f (a + t) - f a = (1 : ℝ) • (f (a + t) - f a) := by simp
        _ = (t * t⁻¹) • (f (a + t) - f a) := by rw [mul_inv_cancel₀ (ne_of_lt htneg)]
        _ = t • (t⁻¹ • (f (a + t) - f a)) := by rw [smul_smul]
    conv_rhs => rw [hchord]
    rw [secant_unitDirection_smul_neg htneg]
    simp [unitDirection]
  simpa [unitDirection] using hresult


theorem secantDirection_norm {f : ℝ → E2} {s t : ℝ}
    (h : f t ≠ f s) : ‖secantDirection f s t‖ = 1 := by
  have hnorm : 0 < ‖f t - f s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [secantDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
  field_simp

theorem secantDirection_ne_zero {f : ℝ → E2} {s t : ℝ}
    (h : f t ≠ f s) : secantDirection f s t ≠ 0 := by
  rw [← norm_pos_iff, secantDirection_norm h]
  norm_num

/-- Injectivity on one half-open period gives nonzero chords on the closed
ordered triangle, except at the identified periodic corner. -/
theorem secantDirection_norm_of_injectiveOn {f : ℝ → E2} {P : ℝ}
    (hinj : Set.InjOn f (Set.Ico (0 : ℝ) P)) (hclosed : f P = f 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ P)
    (hcorner : (s, t) ≠ (0, P)) :
    ‖secantDirection f s t‖ = 1 := by
  apply secantDirection_norm
  intro hEq
  by_cases htP : t < P
  · have hsI : s ∈ Set.Ico (0 : ℝ) P := ⟨hs, hst.trans htP⟩
    have htI : t ∈ Set.Ico (0 : ℝ) P := ⟨le_of_lt (hs.trans_lt hst), htP⟩
    have heq := hinj hsI htI hEq.symm
    linarith
  · have htEq : t = P := le_antisymm ht (le_of_not_gt htP)
    have hsNe : s ≠ 0 := by
      intro hs0
      apply hcorner
      simp [hs0, htEq]
    have hsPos : 0 < s := lt_of_le_of_ne hs hsNe.symm
    have hsI : s ∈ Set.Ico (0 : ℝ) P := ⟨hs, lt_of_lt_of_eq hst htEq⟩
    have h0I : (0 : ℝ) ∈ Set.Ico (0 : ℝ) P :=
      ⟨le_rfl, lt_of_le_of_lt hs hsI.2⟩
    have heq : f s = f 0 := hEq.symm.trans ((congrArg f htEq).trans hclosed)
    have hparam := hinj hsI h0I heq
    exact hsNe hparam

end BenBelgacemBennequin
