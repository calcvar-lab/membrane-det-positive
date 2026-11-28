import BenBelgacemBennequin.Deformation
import BenBelgacemBennequin.CompactBounds
import BenBelgacemBennequin.SeparatingNormal

/-!
# Uniform estimates for homogeneous families of immersions

Differentiating positive homogeneity shows that the spatial differential
is constant on each positive ray, whereas the time differential has degree
one. Compactness on the time interval times the unit circle then gives
all quantitative estimates required by radial interpolation.
-/

namespace BenBelgacemBennequin

open Set

/-- Positive homogeneity of the spatial variable, uniformly in time. -/
def SpatiallyHomogeneous (H : ℝ × E2 → E3) : Prop :=
  ∀ (a : ℝ), 0 < a → ∀ t x, H (t, a • x) = a • H (t, x)

theorem SpatiallyHomogeneous.map_zero {H : ℝ × E2 → E3} (hhom : SpatiallyHomogeneous H)
    (t : ℝ) : H (t, 0) = 0 := by
  have h := hhom 2 (by norm_num) t 0
  simp only [smul_zero, two_smul] at h
  exact add_eq_left.mp h.symm

/-- Linear change of spatial scale, leaving time unchanged. -/
def dilateSpace (a : ℝ) : (ℝ × E2) →L[ℝ] (ℝ × E2) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (a • ContinuousLinearMap.id ℝ E2)

@[simp] theorem dilateSpace_apply (a : ℝ) (p : ℝ × E2) :
    dilateSpace a p = (p.1, a • p.2) := rfl

/-- Differential identity obtained by differentiating homogeneity. -/
theorem differential_homogeneity {H : ℝ × E2 → E3} (hhom : SpatiallyHomogeneous H)
    {a t : ℝ} {x : E2} (ha : 0 < a)
    {B Bₐ : (ℝ × E2) →L[ℝ] E3}
    (hB : HasFDerivAt H B (t, x)) (hBₐ : HasFDerivAt H Bₐ (t, a • x)) :
    Bₐ.comp (dilateSpace a) = a • B := by
  have heq : H ∘ dilateSpace a = a • H := by
    funext p
    exact hhom a ha p.1 p.2
  have hchain := hBₐ.comp (f := dilateSpace a) (t, x) (dilateSpace a).hasFDerivAt
  rw [heq] at hchain
  exact hchain.unique (hB.const_smul a)

theorem spatialPart_homogeneity {H : ℝ × E2 → E3} (hhom : SpatiallyHomogeneous H)
    {a t : ℝ} {x : E2} (ha : 0 < a)
    {B Bₐ : (ℝ × E2) →L[ℝ] E3}
    (hB : HasFDerivAt H B (t, x)) (hBₐ : HasFDerivAt H Bₐ (t, a • x)) :
    spatialPart Bₐ = spatialPart B := by
  have heq := differential_homogeneity hhom ha hB hBₐ
  apply ContinuousLinearMap.ext
  intro y
  have hy := congrArg (fun L : (ℝ × E2) →L[ℝ] E3 => L (0, y)) heq
  change Bₐ (0, a • y) = a • B (0, y) at hy
  have hpair : ((0 : ℝ), a • y) = a • ((0 : ℝ), y) := by simp
  rw [hpair, map_smul] at hy
  exact (smul_right_injective E3 ha.ne') hy

theorem timePart_homogeneity {H : ℝ × E2 → E3} (hhom : SpatiallyHomogeneous H)
    {a t : ℝ} {x : E2} (ha : 0 < a)
    {B Bₐ : (ℝ × E2) →L[ℝ] E3}
    (hB : HasFDerivAt H B (t, x)) (hBₐ : HasFDerivAt H Bₐ (t, a • x)) :
    timePart Bₐ = a • timePart B := by
  have heq := differential_homogeneity hhom ha hB hBₐ
  have hy := congrArg (fun L : (ℝ × E2) →L[ℝ] E3 => L (1, 0)) heq
  simpa [timePart] using hy

theorem norm_spatialPart_le (B : (ℝ × E2) →L[ℝ] E3) : ‖spatialPart B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  simpa [spatialPart] using B.le_opNorm (0, y)

theorem norm_timePart_le (B : (ℝ × E2) →L[ℝ] E3) : ‖timePart B‖ ≤ ‖B‖ := by
  simpa [timePart] using B.le_opNorm (1, 0)

/-- Compact parameter set used for all homogeneous-family estimates. -/
def timeUnitCircle : Set (ℝ × E2) := Icc (0 : ℝ) 1 ×ˢ Metric.sphere 0 1

theorem isCompact_timeUnitCircle : IsCompact timeUnitCircle :=
  isCompact_Icc.prod (isCompact_sphere _ _)

theorem timeUnitCircle_nonempty : timeUnitCircle.Nonempty := by
  exact ⟨(0, basisVector 0), ⟨by simp, by simp⟩⟩

set_option maxHeartbeats 1000000 in
/-- Uniform positive area bound, bounded spatial differential and linear
growth of the time differential, deduced from the homogeneous family.
Only the existence of the family is a premise of this intermediate result. -/
theorem homogeneous_deformation_uniform_bounds {H : ℝ × E2 → E3}
    (hhom : SpatiallyHomogeneous H)
    (hC1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 H (t, x))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 →
      0 < jacobian2Linear (spatialPart (fderiv ℝ H (t, x)))) :
    ∃ m C D : ℝ, 0 < m ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, x ≠ 0 →
        m ≤ jacobian2Linear (spatialPart (fderiv ℝ H (t, x))) ∧
        ‖spatialPart (fderiv ℝ H (t, x))‖ ≤ C ∧
        ‖timePart (fderiv ℝ H (t, x))‖ ≤ ‖x‖ * D := by
  have hnz : ∀ p ∈ timeUnitCircle, p.2 ≠ (0 : E2) := by
    intro p hp hz
    have hn := mem_sphere_zero_iff_norm.mp hp.2
    simp [hz] at hn
  have hfd : ContinuousOn (fderiv ℝ H) timeUnitCircle := by
    intro p hp
    exact ((hC1 p.1 hp.1 p.2 (hnz p hp)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have harea : ContinuousOn (fun p => areaVector (spatialPart (fderiv ℝ H p))) timeUnitCircle := by
    have h₀ : ContinuousOn (fun p => fderiv ℝ H p (0, basisVector 0)) timeUnitCircle :=
      hfd.clm_apply continuousOn_const
    have h₁ : ContinuousOn (fun p => fderiv ℝ H p (0, basisVector 1)) timeUnitCircle :=
      hfd.clm_apply continuousOn_const
    change ContinuousOn (fun p => cross (fderiv ℝ H p (0, basisVector 0))
      (fderiv ℝ H p (0, basisVector 1))) timeUnitCircle
    exact continuous_cross.comp_continuousOn (h₀.prodMk h₁)
  obtain ⟨m, hm, hmK⟩ := exists_positive_norm_lower_bound
    isCompact_timeUnitCircle timeUnitCircle_nonempty harea (by
      intro p hp
      exact norm_pos_iff.mp (himm p.1 hp.1 p.2 (hnz p hp)))
  obtain ⟨C, hC, hCK⟩ := exists_norm_upper_bound
    isCompact_timeUnitCircle timeUnitCircle_nonempty hfd
  refine ⟨m, C, C, hm, hC, hC, ?_⟩
  intro t ht x hx
  let y : E2 := unitDirection x
  have hyNorm : ‖y‖ = 1 := norm_unitDirection hx
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hyNorm]; norm_num)
  have hxy : ‖x‖ • y = x := by simp [y, unitDirection, smul_smul, norm_ne_zero_iff.mpr hx]
  have hK : (t, y) ∈ timeUnitCircle := ⟨ht, mem_sphere_zero_iff_norm.mpr hyNorm⟩
  have hBy := (hC1 t ht y hy).differentiableAt one_ne_zero |>.hasFDerivAt
  have hBxy : HasFDerivAt H (fderiv ℝ H (t, x)) (t, ‖x‖ • y) := by
    rw [hxy]
    exact (hC1 t ht x hx).differentiableAt one_ne_zero |>.hasFDerivAt
  have hspace := spatialPart_homogeneity hhom (norm_pos_iff.mpr hx) hBy hBxy
  have htime := timePart_homogeneity hhom (norm_pos_iff.mpr hx) hBy hBxy
  refine ⟨?_, ?_, ?_⟩
  · rw [hspace]
    exact hmK (t, y) hK
  · rw [hspace]
    exact (norm_spatialPart_le _).trans (hCK (t, y) hK)
  · rw [htime, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    exact mul_le_mul_of_nonneg_left
      ((norm_timePart_le _).trans (hCK (t, y) hK)) (norm_nonneg x)

end BenBelgacemBennequin
