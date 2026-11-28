import BenBelgacemBennequin.GEWhitneyTypical
import BenBelgacemBennequin.GEWhitneyFamily

/-!
# Whitney's density theorem: assembly

If, for every smooth `h`, almost every parameter `a` makes `h + pert a` satisfy
the three genericity conditions, then typical maps are `C¹`-dense on compacts:
parameters in a small ball give `C¹`-small perturbations on `K`, and a ball has
positive measure, so it contains a generic parameter.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory

noncomputable section

/-- The three genericity conditions of `isTypical_of_conditions`. -/
def WhitneyConditions (g : E2 → E2) : Prop :=
  (∀ x, fderiv ℝ g x ≠ 0) ∧
  (∀ x, planeJac g x = 0 → fderiv ℝ (planeJac g) x ≠ 0) ∧
  (∀ i x, rowForm (fderiv ℝ g x) i ≠ 0 → cuspFun g i x = 0 →
    det22 (fderiv ℝ (cuspFun g i) x) ≠ 0)

/-- Almost every polynomial perturbation is generic (target of `GEWhitneySurj`). -/
def WhitneyGenericAE : Prop :=
  ∀ h : E2 → E2, ContDiff ℝ (⊤ : ℕ∞) h →
    ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      WhitneyConditions (fun x => h x + whitneyPerturbation a x)

theorem whitneyPerturbation_zero (x : E2) : whitneyPerturbation 0 x = 0 := by
  have := whitneyPerturbation_smul 0 0 x
  simpa using this

/-- **Whitney's density theorem**, from the almost-sure genericity. -/
theorem whitneyTypicalDensity_of_genericAE (hG : WhitneyGenericAE) : WhitneyTypicalDensity := by
  intro h hh K hK ε hε
  -- joint continuity of the perturbation and of its derivative
  have hjoint := contDiff_whitneyPerturbation_joint
  have hc1 : Continuous fun q : WhitneyParameter × E2 => whitneyPerturbation q.1 q.2 :=
    hjoint.continuous.comp continuous_swap
  have hc2 : Continuous fun q : WhitneyParameter × E2 => fderiv ℝ (whitneyPerturbation q.1) q.2 := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry
        fun (q : WhitneyParameter × E2) (y : E2) => whitneyPerturbation q.1 y) := by
      exact hjoint.comp ((contDiff_snd).prodMk (contDiff_fst.comp contDiff_fst))
    exact (ContDiff.fderiv (m := (⊤ : ℕ∞)) (n := 0) hf contDiff_snd
      (by exact_mod_cast le_top)).continuous
  have h0 : ∀ y : E2, fderiv ℝ (whitneyPerturbation 0) y = 0 := by
    intro y
    have : whitneyPerturbation 0 = fun _ => 0 := funext whitneyPerturbation_zero
    rw [this]; simp
  -- uniform smallness on `K` for small parameters
  have hev : ∀ᶠ a in 𝓝 (0 : WhitneyParameter), ∀ y ∈ K,
      ‖whitneyPerturbation a y‖ < ε ∧ ‖fderiv ℝ (whitneyPerturbation a) y‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have hval0 : ‖whitneyPerturbation 0 y‖ < ε := by
      rw [whitneyPerturbation_zero]
      simpa using hε
    have hder0 : ‖fderiv ℝ (whitneyPerturbation 0) y‖ < ε := by
      rw [h0 y]
      simpa using hε
    have e1 := (continuous_norm.comp hc1).continuousAt
        (x := ((0 : WhitneyParameter), y)) |>.eventually
      (gt_mem_nhds (a := ε) (b := ‖whitneyPerturbation 0 y‖) hval0)
    have e2 := (continuous_norm.comp hc2).continuousAt
        (x := ((0 : WhitneyParameter), y)) |>.eventually
      (gt_mem_nhds (a := ε) (b := ‖fderiv ℝ (whitneyPerturbation 0) y‖) hder0)
    exact e1.and e2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  -- a generic parameter in the ball
  obtain ⟨a, ha, hgen⟩ : ∃ a ∈ ball (0 : WhitneyParameter) δ,
      WhitneyConditions (fun x => h x + whitneyPerturbation a x) := by
    by_contra hcon
    push Not at hcon
    have hnull := ae_iff.mp (hG h hh)
    have : volume (ball (0 : WhitneyParameter) δ) = 0 :=
      measure_mono_null (fun a ha => hcon a ha) hnull
    exact (measure_ball_pos volume (0 : WhitneyParameter) hδ).ne' this
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x => h x + whitneyPerturbation a x) :=
    hh.add (contDiff_whitneyPerturbation a)
  refine ⟨fun x => h x + whitneyPerturbation a x,
    isTypical_of_conditions hsm hgen.1 hgen.2.1 hgen.2.2, fun x hx => ⟨?_, ?_⟩⟩
  · simpa using (hball a ha x hx).1.le
  · have hd : fderiv ℝ (fun x => h x + whitneyPerturbation a x) x =
        fderiv ℝ h x + fderiv ℝ (whitneyPerturbation a) x :=
      fderiv_fun_add ((hh.differentiable (by simp)) x)
        ((contDiff_whitneyPerturbation a).differentiable (by simp) x)
    rw [hd, add_sub_cancel_left]
    exact (hball a ha x hx).2.le

end

end BenBelgacemBennequin
