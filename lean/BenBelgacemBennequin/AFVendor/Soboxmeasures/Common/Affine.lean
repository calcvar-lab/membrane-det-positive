import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Mollification

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/


















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}


theorem LipschitzWith.hasWeakGrad {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (U : Set (Sp N)) : HasWeakGrad U φ (fderiv ℝ φ) := by
  intro ψ hψ hcs _ v
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hψ (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  -- integrability of both sides
  have hφc : Continuous φ := hK.continuous
  have hF1 : Integrable (fun y => fderiv ℝ ψ y v • φ y) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hφc
    · refine (hcs.fderiv (𝕜 := ℝ)).mono fun y hy => ?_
      rw [mem_support] at hy ⊢
      intro h; apply hy; rw [h]; simp
  have hF2 : Integrable (fun y => ψ y • fderiv ℝ φ y v) := by
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hcs
    rw [← memLp_one_iff_integrable]
    refine (hcs.smul_right (f' := fun y => fderiv ℝ φ y v)).memLp_of_bound ?_ (Cψ * (K * ‖v‖)) ?_
    · exact hψ.continuous.aestronglyMeasurable.smul
        ((measurable_fderiv_apply_const ℝ φ v).aestronglyMeasurable)
    · refine Eventually.of_forall fun y => ?_
      change ‖ψ y • fderiv ℝ φ y v‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul (hCψ y) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _)))
        (norm_nonneg _) ((norm_nonneg _).trans (hCψ y))
  funext k
  have e1 : (∫ y, fderiv ℝ ψ y v • φ y) k = ∫ y, fderiv ℝ ψ y v * φ y k :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm
      hF1).symm
  have e2 : (∫ y, ψ y • fderiv ℝ φ y v) k = ∫ y, ψ y * fderiv ℝ φ y v k :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm
      hF2).symm
  rw [Pi.neg_apply, e1, e2]
  -- Rademacher's integration by parts for the component `φ_k`
  have hfk : LipschitzWith K (fun y => φ y k) :=
    LipschitzWith.of_dist_le_mul fun x y => (dist_le_pi_dist (φ x) (φ y) k).trans
      (hK.dist_le_mul x y)
  have hIBP := hfk.integral_lineDeriv_mul_eq (μ := volume) hC hcs v
  have hL : (fun y => lineDeriv ℝ (fun y => φ y k) y v * ψ y) =ᵐ[volume]
      fun y => ψ y * fderiv ℝ φ y v k := by
    filter_upwards [hK.ae_differentiableAt (μ := volume)] with y hy
    have hd : HasFDerivAt (fun y => φ y k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp (fderiv ℝ φ y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt.comp y
        hy.hasFDerivAt
    rw [(hd.hasLineDerivAt v).lineDeriv, mul_comm]
    rfl
  have hR : (fun y => lineDeriv ℝ ψ y (-v) * φ y k) = fun y => -(fderiv ℝ ψ y v * φ y k) := by
    funext y
    rw [(hψd y).lineDeriv_eq_fderiv, map_neg, neg_mul]
  rw [integral_congr_ae hL, hR, integral_neg] at hIBP
  rw [hIBP, neg_neg]

end Soboxmeasures



open MeasureTheory Filter Topology Set Function Metric

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}

variable {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)

theorem contDiff_cutoff (ρ : ℝ) (x : Sp N) : ContDiff ℝ (⊤ : ℕ∞) (cutoff hs ρ x) :=
  (cutBump hs).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)

theorem cutoff_nonneg (ρ : ℝ) (x y : Sp N) : 0 ≤ cutoff hs ρ x y := (cutBump hs).nonneg

theorem cutoff_le_one (ρ : ℝ) (x y : Sp N) : cutoff hs ρ x y ≤ 1 := (cutBump hs).le_one

section ProductRule

variable {p : ℝ} [hP : Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}

omit [Fact (1 ≤ ENNReal.ofReal p)] in

theorem memLp_of_restrict_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    (hΩm : MeasurableSet Ω) {q : ℝ≥0∞} {F : Sp N → E} (hF : MemLp F q (volume.restrict Ω))
    (hF0 : ∀ y ∉ Ω, F y = 0) : MemLp F q volume := by
  have h := (memLp_indicator_iff_restrict hΩm).2 hF
  have heq : Ω.indicator F = F := by
    funext y
    by_cases hy : y ∈ Ω
    · exact indicator_of_mem hy F
    · rw [indicator_of_notMem hy, hF0 y hy]
  rwa [heq] at h





theorem cutoff_mem_W1p0 (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω)) (hwg : HasWeakGrad Ω w g)
    {φ : Sp N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφs : tsupport φ ⊆ Ω)
    {U : Set (Sp N)} (hφU : ∀ y ∉ U, φ y = 0)
    (hφ1 : ∀ y, |φ y| ≤ 1) {C : ℝ} (hC : 0 ≤ C) (hdC : ∀ y, ‖fderiv ℝ φ y‖ ≤ C) :
    ((fun y => φ y • w y), (fun y => φ y • g y + (fderiv ℝ φ y).smulRight (w y))) ∈
      W1p0 (ENNReal.ofReal p) U := by
  have hΩm := hΩo.measurableSet
  have hφ0 : ∀ y ∉ Ω, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hφs h)
  have hdφ0 : ∀ y ∉ Ω, fderiv ℝ φ y = 0 := fun y hy =>
    fderiv_of_notMem_tsupport ℝ fun h => hy (hφs h)
  have hφcont : Continuous φ := hφ.continuous
  have hdcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hf : MemLp (fun y => φ y • w y) (ENNReal.ofReal p) (volume.restrict Ω) :=
    hw.of_le (hφcont.aestronglyMeasurable.smul hw.1) (ae_of_all _ fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 y))
  have hg1 : MemLp (fun y => φ y • g y) (ENNReal.ofReal p) (volume.restrict Ω) :=
    hg.of_le (hφcont.aestronglyMeasurable.smul hg.1) (ae_of_all _ fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 y))
  have hg2 : MemLp (fun y => (fderiv ℝ φ y).smulRight (w y)) (ENNReal.ofReal p)
      (volume.restrict Ω) := by
    refine (hw.const_smul C).of_le ?_ (ae_of_all _ fun y => ?_)
    · exact (ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).aestronglyMeasurable_comp₂
        hdcont.aestronglyMeasurable hw.1
    · rw [ContinuousLinearMap.norm_smulRight_apply, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hdC y) (norm_nonneg _)
  have h1 : ∀ y ∉ U, φ y • w y = 0 := fun y hy => by rw [hφU y hy, zero_smul]
  have h2 : MemLp (fun y => φ y • w y) (ENNReal.ofReal p) volume :=
    memLp_of_restrict_of_eq_zero hΩm hf fun y hy => by
      change φ y • w y = 0
      rw [hφ0 y hy, zero_smul]
  have h3 : MemLp (fun y => φ y • g y + (fderiv ℝ φ y).smulRight (w y)) (ENNReal.ofReal p)
      volume :=
    memLp_of_restrict_of_eq_zero hΩm (memLp_add' hg1 hg2) fun y hy => by
      change φ y • g y + (fderiv ℝ φ y).smulRight (w y) = 0
      rw [hφ0 y hy, hdφ0 y hy, zero_smul, zero_add]
      exact ContinuousLinearMap.ext fun z => by
        rw [ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul,
          zero_apply]
  have h4 := HasWeakGrad.smul_contDiff_univ hΩo hΩb hw hg hwg hφ hφs
  exact ⟨h1, h2, h3, h4⟩


def affineMap (a : Tgt m) (A : Mat m N) (x₀ : Sp N) (y : Sp N) : Tgt m := a + A (y - x₀)

theorem hasFDerivAt_affineMap (a : Tgt m) (A : Mat m N) (x₀ y : Sp N) :
    HasFDerivAt (affineMap a A x₀) A y := by
  have h := (A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).const_add a
  simpa [affineMap, Function.comp_def] using h

theorem lipschitzWith_affineMap (a : Tgt m) (A : Mat m N) (x₀ : Sp N) :
    LipschitzWith ‖A‖₊ (affineMap a A x₀) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [dist_eq_norm, dist_eq_norm, affineMap, affineMap, add_sub_add_left_eq_sub, ← map_sub,
    sub_sub_sub_cancel_right]
  exact A.le_opNorm _

omit [Fact (1 ≤ ENNReal.ofReal p)] in

theorem memLp_affineMap (hΩb : Bornology.IsBounded Ω) (a : Tgt m) (A : Mat m N) (x₀ : Sp N)
    (q : ℝ≥0∞) : MemLp (affineMap a A x₀) q (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
    (lipschitzWith_affineMap a A x₀).continuous.continuousOn
  refine MemLp.of_bound (lipschitzWith_affineMap a A x₀).continuous.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_closure |>.2 (ae_of_all _ fun y hy => hC y hy)).filter_mono
    (Measure.restrict_mono subset_closure le_rfl |> ae_mono)

theorem hasWeakGrad_affineMap (U : Set (Sp N)) (a : Tgt m) (A : Mat m N) (x₀ : Sp N) :
    HasWeakGrad U (affineMap a A x₀) (fun _ => A) :=
  (LipschitzWith.hasWeakGrad (lipschitzWith_affineMap a A x₀) U).congr_grad_ae
    (ae_of_all _ fun y => (hasFDerivAt_affineMap a A x₀ y).fderiv)





theorem cutoff_sub_affine_mem_W1p0 (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) (a : Tgt m) (A : Mat m N) (x₀ : Sp N)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N)
    (hΩx : closedBall x (ρ / 2) ⊆ Ω) :
    ((fun y => cutoff hs ρ x y • (u.toFun y - affineMap a A x₀ y)),
      (fun y => cutoff hs ρ x y • (u.grad y - A) +
        (fderiv ℝ (cutoff hs ρ x) y).smulRight (u.toFun y - affineMap a A x₀ y))) ∈
      W1p0 (ENNReal.ofReal p) (cube ρ x) := by
  have hw : MemLp (fun y => u.toFun y - affineMap a A x₀ y) (ENNReal.ofReal p)
      (volume.restrict Ω) := u.memLp.sub (memLp_affineMap hΩb a A x₀ _)
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hg : MemLp (fun y => u.grad y - A) (ENNReal.ofReal p) (volume.restrict Ω) :=
    u.memLp_grad.sub (memLp_const A)
  have hwg : HasWeakGrad Ω (fun y => u.toFun y - affineMap a A x₀ y) (fun y => u.grad y - A) := by
    have hneg : HasWeakGrad Ω (affineMap (-a) (-A) x₀) (fun _ => -A) :=
      hasWeakGrad_affineMap Ω (-a) (-A) x₀
    have h := HasWeakGrad.add hΩo hΩb u.memLp u.memLp_grad (memLp_affineMap hΩb (-a) (-A) x₀ _)
      (memLp_const (-A)) u.weak hneg
    have e1 : (u.toFun + affineMap (-a) (-A) x₀) = fun y => u.toFun y - affineMap a A x₀ y := by
      funext y
      simp only [Pi.add_apply, affineMap, neg_apply]
      abel
    have e2 : (u.grad + fun _ => -A) = fun y => u.grad y - A := by
      funext y
      simp only [Pi.add_apply, sub_eq_add_neg]
    rwa [e1, e2] at h
  obtain ⟨C, hC0, hC⟩ := exists_cutoff_fderiv_bound (N := N) hs
  exact cutoff_mem_W1p0 hΩo hΩb hw hg hwg (contDiff_cutoff hs ρ x)
    ((tsupport_cutoff_subset hs hρ x).trans hΩx) (fun y hy => cutoff_eq_zero hs hρ x hy)
    (fun y => by rw [abs_of_nonneg (cutoff_nonneg hs ρ x y)]; exact cutoff_le_one hs ρ x y)
    (div_nonneg hC0 hρ.le) fun y => hC ρ x y hρ

end ProductRule

end Soboxmeasures


end BenBelgacemBennequin
