import BenBelgacemBennequin.GECapacity

/-!
# `C^∞` maps are `C¹`-dense on compacts

A `C¹` map is approximated, together with its derivative, uniformly on a compact
set by smooth maps: cut off to a compact support, then mollify. This is the
reduction "we can assume `ψ ∈ C^∞`" at the start of the proof of
Theorem GEapproxTheo-bis.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Convolution

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_smooth_C1_approx {ψ : E2 → F} (hψ : ContDiff ℝ 1 ψ) {K : Set E2}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ' : E2 → F, ContDiff ℝ (⊤ : ℕ∞) ψ' ∧
      ∀ x ∈ K, ‖ψ' x - ψ x‖ ≤ ε ∧ ‖fderiv ℝ ψ' x - fderiv ℝ ψ x‖ ≤ ε := by
  -- compact support
  obtain ⟨χ, hχs, -, hχ1, hχsupp, -⟩ := exists_smooth_cutoff hK (r := 2) two_pos
  set ψt : E2 → F := fun x => χ x • ψ x
  have hψt : ContDiff ℝ 1 ψt := (hχs.of_le (by exact_mod_cast le_top)).smul hψ
  have hψtc : HasCompactSupport ψt := by
    apply HasCompactSupport.of_support_subset_isCompact (hK.cthickening (r := 3 * 2))
    intro x hx
    apply hχsupp x
    intro h0; apply hx; simp [ψt, h0]
  have hK1 : ∀ x ∈ K, ψt =ᶠ[𝓝 x] ψ := by
    intro x hx
    filter_upwards [isOpen_thickening.mem_nhds
      (self_subset_thickening (by norm_num : (0:ℝ) < 2 / 2) K hx)] with y hy
    simp [ψt, hχ1 y hy]
  -- uniform continuity
  have huc : UniformContinuous ψt := hψtc.uniformContinuous_of_continuous hψt.continuous
  have hucd : UniformContinuous (fderiv ℝ ψt) :=
    (hψtc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (hψt.continuous_fderiv one_ne_zero)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuous_iff.mp hucd ε hε
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let b : ContDiffBump (0 : E2) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set φ : E2 → ℝ := b.normed volume
  refine ⟨φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψt,
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
      hψt.continuous.locallyIntegrable, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← (hK1 x hx).eq_of_nhds, ← dist_eq_norm]
    refine b.dist_normed_convolution_le hψt.continuous.aestronglyMeasurable fun y hy => ?_
    exact (h1 (lt_of_lt_of_le (mem_ball.mp hy) (by simp [b]; linarith [min_le_left δ₁ δ₂]))).le
  · rw [← (hK1 x hx).fderiv_eq]
    have hd := hψtc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (b.continuous_normed (μ := volume)).locallyIntegrable (μ := volume) hψt x
    rw [hd.fderiv]
    have heq : (φ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E2, volume]
        fderiv ℝ ψt) x = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ ψt) x := by
      simp only [convolution_def]
      congr 1
    rw [heq, ← dist_eq_norm]
    refine b.dist_normed_convolution_le
      (hψt.continuous_fderiv one_ne_zero).aestronglyMeasurable fun y hy => ?_
    exact (h2 (lt_of_lt_of_le (mem_ball.mp hy) (by simp [b]; linarith [min_le_right δ₁ δ₂]))).le

end

end BenBelgacemBennequin
