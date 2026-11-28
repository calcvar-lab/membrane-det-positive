import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.VitaliLebesgue

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

















open MeasureTheory Filter Topology Set Function Metric

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}


noncomputable def cutBump {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ContDiffBump (0 : Sp N) :=
  ⟨s / 2, 1 / 2, by linarith [hs.1], by linarith [hs.2]⟩


noncomputable def cutoff {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ρ : ℝ) (x : Sp N) : Sp N → ℝ :=
  fun y => cutBump hs (ρ⁻¹ • (y - x))

variable {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)

theorem norm_smul_sub_lt_iff {ρ r : ℝ} (hρ : 0 < ρ) (x y : Sp N) :
    ‖ρ⁻¹ • (y - x)‖ < r ↔ ‖y - x‖ < ρ * r := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ]

theorem norm_smul_sub_le_iff {ρ r : ℝ} (hρ : 0 < ρ) (x y : Sp N) :
    ‖ρ⁻¹ • (y - x)‖ ≤ r ↔ ‖y - x‖ ≤ ρ * r := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_le_iff₀ hρ]


theorem cutoff_eq_one {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) {y : Sp N} (hy : y ∈ cube (s * ρ) x) :
    cutoff hs ρ x y = 1 := by
  refine (cutBump hs).one_of_mem_closedBall ?_
  rw [cube_eq_ball (mul_pos hs.1 hρ)] at hy
  rw [mem_closedBall, dist_zero_right]
  change ‖ρ⁻¹ • (y - x)‖ ≤ s / 2
  rw [norm_smul_sub_le_iff hρ]
  have := mem_ball_iff_norm.1 hy
  linarith


theorem cutoff_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) {y : Sp N} (hy : y ∉ cube ρ x) :
    cutoff hs ρ x y = 0 := by
  rw [cube_eq_ball hρ] at hy
  have h : ρ⁻¹ • (y - x) ∉ Function.support (cutBump hs) := by
    rw [(cutBump hs).support_eq]
    intro h
    rw [mem_ball, dist_zero_right, norm_smul_sub_lt_iff hρ] at h
    exact hy (mem_ball_iff_norm.2 (by change ‖y - x‖ < ρ * (1 / 2) at h; linarith))
  exact Function.notMem_support.1 h

theorem support_cutoff_subset {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) :
    Function.support (cutoff hs ρ x) ⊆ cube ρ x := fun y hy => by
  by_contra h
  exact hy (cutoff_eq_zero hs hρ x h)


theorem tsupport_cutoff_subset {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) :
    tsupport (cutoff hs ρ x) ⊆ closedBall x (ρ / 2) := by
  refine closure_minimal ((support_cutoff_subset hs hρ x).trans ?_) isClosed_closedBall
  rw [cube_eq_ball hρ]
  exact ball_subset_closedBall


theorem exists_cutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (x y : Sp N), 0 < ρ → ‖fderiv ℝ (cutoff hs ρ x) y‖ ≤ C / ρ := by
  set θ := cutBump (N := N) hs
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := θ.contDiff
  have hcont : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (θ.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max C 0, le_max_right _ _, fun ρ x y hρ => ?_⟩
  have hd : HasFDerivAt (fun z : Sp N => ρ⁻¹ • (z - x)) (ρ⁻¹ • ContinuousLinearMap.id ℝ (Sp N))
      y := ((hasFDerivAt_id y).sub_const x).const_smul ρ⁻¹
  have hcomp := ((hθ.differentiable (by simp)) (ρ⁻¹ • (y - x))).hasFDerivAt.comp y hd
  change ‖fderiv ℝ (θ ∘ fun z => ρ⁻¹ • (z - x)) y‖ ≤ _
  rw [hcomp.fderiv]
  calc ‖(fderiv ℝ θ (ρ⁻¹ • (y - x))).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ (Sp N))‖
      ≤ ‖fderiv ℝ θ (ρ⁻¹ • (y - x))‖ * ‖ρ⁻¹ • ContinuousLinearMap.id ℝ (Sp N)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max C 0 * ρ⁻¹ := by
        gcongr
        · exact (hC _).trans (le_max_left _ _)
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
          exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    _ = max C 0 / ρ := by rw [div_eq_mul_inv]

section ProductRule

variable {p : ℝ} [hP : Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}

theorem tsupport_fderiv_apply_subset {φ : Sp N → ℝ} (v : Sp N) :
    tsupport (fun y => fderiv ℝ φ y v) ⊆ tsupport φ := by
  refine (closure_mono fun y hy => ?_).trans (tsupport_fderiv_subset ℝ (f := φ))
  intro h
  exact hy (by simp [h])





theorem HasWeakGrad.smul_contDiff_univ (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω)) (hwg : HasWeakGrad Ω w g)
    {φ : Sp N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφs : tsupport φ ⊆ Ω) :
    HasWeakGrad univ (fun y => φ y • w y)
      (fun y => φ y • g y + (fderiv ℝ φ y).smulRight (w y)) := by
  intro ψ hψ hcs _ v
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set χ : Sp N → ℝ := fun y => ψ y * φ y with hχ_def
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := hψ.mul hφ
  have hχc : HasCompactSupport χ := hcs.mul_right
  have hχs : tsupport χ ⊆ Ω := (tsupport_mul_subset_right).trans hφs
  set dφ : Sp N → ℝ := fun y => fderiv ℝ φ y v with hdφ_def
  have hdφ : ContDiff ℝ (⊤ : ℕ∞) dφ :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  set ξ : Sp N → ℝ := fun y => ψ y * dφ y with hξ_def
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := hψ.mul hdφ
  have hξc : HasCompactSupport ξ := hcs.mul_right
  have hξs : tsupport ξ ⊆ Ω :=
    (tsupport_mul_subset_right).trans ((tsupport_fderiv_apply_subset v).trans hφs)
  have hderiv : ∀ y, fderiv ℝ χ y v = ψ y * dφ y + φ y * fderiv ℝ ψ y v := by
    intro y
    have h := fderiv_mul (hψd y) (hφd y)
    change fderiv ℝ (ψ * φ) y v = _
    rw [h]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hdφ_def]
  have hgv : MemLp (fun y => g y v) (ENNReal.ofReal p) (volume.restrict Ω) :=
    hg.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have hi1 := (test_integrable hΩo hΩb hw hχ hχc hχs v).1
  have hi2 := (test_integrable hΩo hΩb hw hξ hξc hξs v).2.1
  have hi3 := (test_integrable hΩo hΩb hgv hχ hχc hχs v).2.1
  change ∫ y, fderiv ℝ ψ y v • (φ y • w y) =
    -∫ y, ψ y • (φ y • g y + (fderiv ℝ φ y).smulRight (w y)) v
  have hL : (fun y => fderiv ℝ ψ y v • (φ y • w y)) =
      fun y => fderiv ℝ χ y v • w y - ξ y • w y := by
    funext y
    rw [hderiv y]
    simp only [hξ_def]
    module
  have hR : (fun y => ψ y • (φ y • g y + (fderiv ℝ φ y).smulRight (w y)) v) =
      fun y => χ y • g y v + ξ y • w y := by
    funext y
    simp only [hχ_def, hξ_def, hdφ_def, add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply]
    module
  rw [hL, hR, integral_sub hi1 hi2, integral_add hi3 hi2, hwg χ hχ hχc hχs v]
  abel

end ProductRule

end Soboxmeasures


end BenBelgacemBennequin
