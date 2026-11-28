import BenBelgacemBennequin.GEEkelandTemam
import BenBelgacemBennequin.GEPiecewiseLipschitz
import BenBelgacemBennequin.GECapacity

/-!
# Proposition ElementsFinisProp

A `C¹` map `ψ` which is an immersion of `Σ̄` (`Σ` bounded open) is a
`W^{1,∞}(Σ)` limit of locally injective maps of `Aff^reg_c`: cut `ψ` off outside
a neighborhood of `Σ̄`, then take its Kuhn interpolant `I_h` for `h` small.

* `I_h` is in `Aff^reg_c` (`exists_kuhn_mesh`);
* `I_h → ψ` uniformly and `∇I_h → ∇ψ` uniformly off the null set `kuhnBad h`;
* local injectivity: near `x₀ ∈ Σ̄`, every mesh triangle meeting the ball
  `B(x₀, ρ)` has linear part within `m/4` of `Dψ(x₀)` (uniform continuity of
  `Dψ`, cells of diameter `≤ 2h`), where `m ‖z‖ ≤ ‖Dψ(x) z‖` uniformly on `Σ̄`;
  the piecewise affine injectivity lemma concludes.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory Homogenization
open scoped ENNReal NNReal

noncomputable section

theorem hasFDerivAt_toModel {G : E2 → E3} {G' : E2 →L[ℝ] E3} {z : E2}
    (hG : HasFDerivAt G G' z) :
    HasFDerivAt (toModel G)
      ((toTgt3 : E3 →L[ℝ] Tgt 3).comp (G'.comp (toSp2.symm : Sp 2 →L[ℝ] E2))) (toSp2 z) := by
  have h1 : HasFDerivAt (fun y : Sp 2 => toSp2.symm y) (toSp2.symm : Sp 2 →L[ℝ] E2)
      (toSp2 z) := toSp2.symm.hasFDerivAt
  have h2 : HasFDerivAt G G' (toSp2.symm (toSp2 z)) := by simpa using hG
  exact (toTgt3 : E3 →L[ℝ] Tgt 3).hasFDerivAt.comp _ (h2.comp _ h1)

/-- A uniform injectivity modulus on a compact set. -/
theorem exists_uniform_injectivity_bound {K : Set E2} (hK : IsCompact K)
    {D : E2 → E2 →L[ℝ] E3} (hD : Continuous D) (hinj : ∀ x ∈ K, Function.Injective (D x)) :
    ∃ m > 0, ∀ x ∈ K, ∀ z, m * ‖z‖ ≤ ‖D x z‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hS : IsCompact (K ×ˢ sphere (0 : E2) 1) := hK.prod (isCompact_sphere 0 1)
  have hb : ‖basisVector 0‖ = 1 := by simp [basisVector]
  have hSne : (K ×ˢ sphere (0 : E2) 1).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x, basisVector 0), hx, by simpa using hb⟩
  have hc : ContinuousOn (fun p : E2 × E2 => ‖D p.1 p.2‖) (K ×ˢ sphere 0 1) :=
    (((hD.comp continuous_fst).clm_apply continuous_snd).norm).continuousOn
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hSne hc
  refine ⟨‖D p.1 p.2‖, ?_, ?_⟩
  · show 0 < _
    rw [norm_pos_iff]
    intro h0
    have hp2 : p.2 ≠ 0 := by
      intro h; have := hp.2; rw [h] at this; simp at this
    exact hp2 (hinj p.1 hp.1 (h0.trans (map_zero _).symm))
  · intro x hx z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu : (x, ‖z‖⁻¹ • z) ∈ K ×ˢ sphere (0 : E2) 1 :=
      ⟨hx, by simp [norm_smul, hzpos.ne']⟩
    have h1 := isMinOn_iff.mp hmin _ hu
    simp only at h1
    rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
    calc ‖D p.1 p.2‖ * ‖z‖ ≤ ‖z‖⁻¹ * ‖D x z‖ * ‖z‖ := by gcongr
      _ = ‖D x z‖ := by
        rw [mul_comm (‖z‖⁻¹) _, mul_assoc, inv_mul_cancel₀ hzpos.ne', mul_one]

/-- **Proposition ElementsFinisProp** (target statement). -/
theorem elementsFinisProp_proof : elementsFinisProp := by
  intro Ω ψ hΩ hΩb hψ hJ
  set μ := volume.restrict Ω
  -- Euclidean form of `ψ`
  set Fe : E2 → E3 := fun y => toTgt3.symm (ψ (toSp2 y))
  have hFe : ContDiff ℝ 1 Fe :=
    (toTgt3.symm : Tgt 3 →L[ℝ] E3).contDiff.comp (hψ.comp (toSp2 : E2 →L[ℝ] Sp 2).contDiff)
  have hFψ : toModel Fe = ψ := by funext y; simp [toModel, Fe]
  set K : Set E2 := toSp2.symm '' closure Ω
  have hK : IsCompact K := hΩb.isCompact_closure.image toSp2.symm.continuous
  have hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ Fe x) := by
    rintro _ ⟨y, hy, rfl⟩
    have := hJ y hy
    unfold modelJacobian jacobian2 at this
    exact injective_of_jacobian2Linear_pos this
  have hDc : Continuous (fderiv ℝ Fe) := hFe.continuous_fderiv one_ne_zero
  obtain ⟨m, hm, hmK⟩ := exists_uniform_injectivity_bound hK hDc hinj
  -- cutoff
  obtain ⟨χ, hχs, -, hχ1, hχsupp, -⟩ := exists_smooth_cutoff hK (r := 4) (by norm_num)
  set Fc : E2 → E3 := fun x => χ x • Fe x
  have hFc : ContDiff ℝ 1 Fc := (hχs.of_le (by exact_mod_cast le_top)).smul hFe
  have hFcK : ∀ x ∈ thickening 2 K, Fc =ᶠ[𝓝 x] Fe := by
    intro x hx
    filter_upwards [isOpen_thickening.mem_nhds hx] with y hy
    have : χ y = 1 := hχ1 y (by norm_num at hy ⊢; exact hy)
    simp [Fc, this]
  have hKthick : K ⊆ thickening 2 K := self_subset_thickening (by norm_num) K
  set f : Sp 2 → Tgt 3 := toModel Fc
  have hf : ContDiff ℝ 1 f := contDiff_toModel hFc
  have hfs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((hK.cthickening (r := 3 * 4)).image toSp2.continuous)
    intro y hy
    refine ⟨toSp2.symm y, hχsupp _ ?_, by simp⟩
    intro h0; apply hy; simp [f, toModel, Fc, h0]
  have hfΩ : ∀ y ∈ Ω, f =ᶠ[𝓝 y] ψ := by
    intro y hy
    have hyK : toSp2.symm y ∈ thickening 2 K := hKthick ⟨y, subset_closure hy, rfl⟩
    have h1 := (hFcK _ hyK).comp_tendsto (toSp2.symm.continuous.tendsto y)
    rw [← hFψ]
    filter_upwards [h1] with z hz
    simp only [f, toModel, Function.comp_apply] at hz ⊢
    rw [hz]
  obtain ⟨Kf, hKf⟩ := hf.lipschitzWith_of_hasCompactSupport hfs one_ne_zero
  have hD : UniformContinuous (fderiv ℝ f) :=
    (hfs.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (hf.continuous_fderiv one_ne_zero)
  -- uniform continuity of `DFe` near `K`
  have hC1 : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨ρ₀, hρ₀, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hC1.uniformContinuousOn_of_continuous hDc.continuousOn) (m / 8) (by positivity)
  set ρ := min ρ₀ 1 / 4
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 4 := by simp only [ρ]; linarith [min_le_right ρ₀ 1]
  have hρ0 : ρ ≤ ρ₀ / 4 := by simp only [ρ]; linarith [min_le_left ρ₀ 1]
  set Cn := ‖(toTgt3.symm : Tgt 3 →L[ℝ] E3)‖ * ‖(toSp2 : E2 →L[ℝ] Sp 2)‖ + 1
  have hCn : 0 < Cn := by positivity
  obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall 0
  have hnull : ∀ h : ℝ, volume (toSp2 ⁻¹' kuhnBad (N := 2) h) = 0 := fun h =>
    (PiLp.volume_preserving_ofLp (Fin 2)).preimage_null (volume_kuhnBad h)
  have hpwΩ : ∀ h : ℝ, toModel (kuhnE h f) = pwInterp h f := fun h => toModel_kuhnE h f
  -- the `ε`-approximant
  have key : ∀ ε > 0, ∃ g : E2 → E3, AffRegC g ∧ LocallyInjectiveOn g K ∧
      (∃ L : ℝ≥0, LipschitzWith L (toModel g)) ∧
      eLpNorm (toModel g - ψ) ⊤ μ ≤ ENNReal.ofReal ε ∧
      eLpNorm (fun x => fderiv ℝ (toModel g) x - fderiv ℝ ψ x) ⊤ μ ≤ ENNReal.ofReal ε := by
    intro ε hε
    set ε' := min ε (m / (8 * Cn))
    have hε' : 0 < ε' := lt_min hε (by positivity)
    obtain ⟨δ, hδ, hb⟩ := exists_pwInterp_value_and_good_derivative_bounds (N := 2) (m := 3)
      two_pos hKf (hf.differentiable one_ne_zero) hD hε'
    set h := min (δ / 2) (ρ / 4)
    have hh : 0 < h := lt_min (half_pos hδ) (by positivity)
    have hhδ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hhρ : h ≤ ρ / 4 := min_le_right _ _
    obtain ⟨n, mm, T, A, b, haff, hcell, hbox, hzero⟩ := exists_kuhn_mesh hKf hfs hh (RK + 1)
    have hgc : Continuous (kuhnE h f) := toTgt3.symm.continuous.comp
      ((lipschitzWith_pwInterp hKf hh).continuous.comp toSp2.continuous)
    refine ⟨kuhnE h f, ⟨hgc, n, mm, T, A, b, haff, hzero⟩, ?_, ?_, ?_, ?_⟩
    · -- local injectivity
      intro x₀ hx₀
      refine ⟨ρ, hρ, ?_⟩
      have hTc : ∀ i, IsClosed (T.triangle i) := fun i => by
        rw [T.triangle_eq_hull i]
        exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ)
          ((Finset.finite_toSet _).image _)).isClosed
      have hTv : ∀ i, Convex ℝ (T.triangle i) := fun i => by
        rw [T.triangle_eq_hull i]; exact convex_convexHull ℝ _
      have hx₀R : ‖x₀‖ ≤ RK := by simpa using hRK hx₀
      refine injOn_of_piecewise_affine hTc hTv (convex_ball x₀ ρ) ?_ hgc haff
        (L := fderiv ℝ Fe x₀) (c := m / 4) ?_ (hmK x₀ hx₀) (by linarith)
      · intro y hy
        have hy' : ‖y - x₀‖ < ρ := by simpa [dist_eq_norm] using hy
        have hyn : ‖y‖ ≤ RK + 1 := by
          have := norm_sub_norm_le y x₀; linarith
        apply hbox
        · exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0 : |y 0| ≤ ‖y‖).trans hyn
        · exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1 : |y 1| ≤ ‖y‖).trans hyn
      · rintro i ⟨w, hwT, hwU⟩
        obtain ⟨k, σ, hsub⟩ := hcell i
        obtain ⟨c₀, r₀, hr₀, hball⟩ := T.triangle_contains_ball i
        obtain ⟨z, hzb, hzbad⟩ : ∃ z ∈ ball c₀ r₀, toSp2 z ∉ kuhnBad (N := 2) h := by
          by_contra hcon
          push Not at hcon
          have : volume (ball c₀ r₀) = 0 := measure_mono_null hcon (hnull h)
          exact (measure_ball_pos volume c₀ hr₀).ne' this
        have hzT : z ∈ T.triangle i := hball hzb
        have hzw : dist z w ≤ 2 * h := dist_le_of_mem_kuhnTriangleCell hh (hsub hzT) (hsub hwT)
        have hwx : dist w x₀ < ρ := hwU
        have hzx : dist z x₀ < ρ₀ := by
          have := dist_triangle z w x₀; linarith [min_le_left ρ₀ 1]
        have hzx1 : dist z x₀ < 1 := by
          have := dist_triangle z w x₀; linarith
        have hzC : z ∈ cthickening 1 K :=
          mem_cthickening_of_dist_le z x₀ 1 K hx₀ hzx1.le
        have hzK2 : z ∈ thickening 2 K :=
          mem_thickening_iff.mpr ⟨x₀, hx₀, by linarith⟩
        have hx₀C : x₀ ∈ cthickening 1 K := self_subset_cthickening K hx₀
        -- derivative of the interpolant at `z`
        have heq : kuhnE h f =ᶠ[𝓝 z] fun x => A i x + b i := by
          filter_upwards [isOpen_ball.mem_nhds hzb] with x hx
          exact haff i x (hball hx)
        have hEz : HasFDerivAt (kuhnE h f) (A i) z :=
          ((A i).hasFDerivAt.add_const (b i)).congr_of_eventuallyEq heq
        have hPz := hasFDerivAt_toModel hEz
        rw [hpwΩ] at hPz
        have hFz : HasFDerivAt Fc (fderiv ℝ Fe z) z :=
          ((hFe.differentiable one_ne_zero) z).hasFDerivAt.congr_of_eventuallyEq (hFcK z hzK2)
        have hfz := hasFDerivAt_toModel hFz
        have hbz := (hb h hh hhδ (toSp2 z)).2 hzbad
        rw [hPz.fderiv, hfz.fderiv] at hbz
        set Δ := (toTgt3 : E3 →L[ℝ] Tgt 3).comp ((A i).comp (toSp2.symm : Sp 2 →L[ℝ] E2)) -
          (toTgt3 : E3 →L[ℝ] Tgt 3).comp ((fderiv ℝ Fe z).comp (toSp2.symm : Sp 2 →L[ℝ] E2))
        have hrep : A i - fderiv ℝ Fe z =
            (toTgt3.symm : Tgt 3 →L[ℝ] E3).comp (Δ.comp (toSp2 : E2 →L[ℝ] Sp 2)) := by
          ext v; simp [Δ]
        have h1 : ‖A i - fderiv ℝ Fe z‖ ≤ m / 8 := by
          rw [hrep]
          calc ‖(toTgt3.symm : Tgt 3 →L[ℝ] E3).comp (Δ.comp (toSp2 : E2 →L[ℝ] Sp 2))‖
              ≤ ‖(toTgt3.symm : Tgt 3 →L[ℝ] E3)‖ * (‖Δ‖ * ‖(toSp2 : E2 →L[ℝ] Sp 2)‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                    (norm_nonneg _))
            _ ≤ ‖(toTgt3.symm : Tgt 3 →L[ℝ] E3)‖ * (ε' * ‖(toSp2 : E2 →L[ℝ] Sp 2)‖) := by
                gcongr
            _ ≤ Cn * ε' := by
                have := mul_nonneg (norm_nonneg (toTgt3.symm : Tgt 3 →L[ℝ] E3))
                  (norm_nonneg (toSp2 : E2 →L[ℝ] Sp 2))
                nlinarith
            _ ≤ Cn * (m / (8 * Cn)) := by gcongr; exact min_le_right _ _
            _ = m / 8 := by field_simp
        have h2 : ‖fderiv ℝ Fe z - fderiv ℝ Fe x₀‖ ≤ m / 8 := by
          have := hUC z hzC x₀ hx₀C hzx
          rw [dist_eq_norm] at this; exact this.le
        calc ‖A i - fderiv ℝ Fe x₀‖
            = ‖(A i - fderiv ℝ Fe z) + (fderiv ℝ Fe z - fderiv ℝ Fe x₀)‖ := by abel_nf
          _ ≤ m / 8 + m / 8 := (norm_add_le _ _).trans (add_le_add h1 h2)
          _ = m / 4 := by ring
    · refine ⟨Kf * 2, ?_⟩
      rw [hpwΩ h]
      exact lipschitzWith_pwInterp hKf hh
    · -- values
      rw [hpwΩ]
      refine (eLpNorm_le_of_ae_bound (C := ε) ((ae_restrict_iff' hΩ.measurableSet).mpr
        (Eventually.of_forall fun y hy => ?_))).trans (by simp)
      have hv := (hb h hh hhδ y).1
      rw [(hfΩ y hy).eq_of_nhds] at hv
      exact hv.trans (min_le_left _ _)
    · -- derivatives
      rw [hpwΩ]
      refine (eLpNorm_le_of_ae_bound (C := ε) ?_).trans (by simp)
      have hbad : ∀ᵐ y ∂(volume : Measure (Sp 2)), y ∉ kuhnBad (N := 2) h :=
        measure_eq_zero_iff_ae_notMem.mp (volume_kuhnBad _)
      filter_upwards [ae_restrict_of_ae hbad, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
      have hd := (hb h hh hhδ y).2 hy
      rw [(hfΩ y hyΩ).fderiv_eq] at hd
      exact hd.trans (min_le_left _ _)
  choose g hgA hgI hglip hgv hgd using fun n : ℕ =>
    key (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  refine ⟨g, hgA, hgI, hglip, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hgv
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hgd

/-- **Theorem GEdensityTheo** (target statement), from Whitney's theorem only. -/
theorem gromovEliashbergDensity_of_whitney (hW : WhitneyTypicalDensity) :
    gromovEliashbergDensity :=
  gromovEliashbergDensity_of_whitney_elementsFinis hW elementsFinisProp_proof

end

end BenBelgacemBennequin
