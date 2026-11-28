/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Estimation de translation directionnelle** (`lintegral_sub_translate_le_dir`) : si `g` est un
gradient faible de `w` sur l'ouvert `U` et si le segment `[y - v, y]` est contenu dans `U` pour
tout `y ∈ A`, alors `∫_A |w(y) - w(y - v)|ᵖ ≤ ∫ |g(x) v|ᵖ`.

C'est la variante de `lintegral_sub_translate_le` où seule la dérivée dans la direction `v`
intervient ; elle sert à l'inégalité de Poincaré–Wirtinger dans l'épaisseur (preuve de la
Proposition `det>0Prop1`), où seul `∂₃φ̂_ε` est petit.
-/
import Det3D2D.Weak.Translation

open Set Filter Topology MeasureTheory Metric Homogenization
open scoped ENNReal NNReal Convolution

namespace Det3D2D

namespace Weak

variable {N m : ℕ}

/-- La convolution commute avec l'évaluation en `v`. -/
lemma convolution_apply_vec {k : Sp N → ℝ} (hk : HasCompactSupport k) (hkc : Continuous k)
    {g : Sp N → Mat m N} (hg : LocallyIntegrable g volume) (v z : Sp N) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) z v =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] fun x => g x v) z := by
  have hex := hk.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkc hg z
  rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

/-- **Estimation de translation directionnelle.** -/
theorem lintegral_sub_translate_le_dir {p : ℝ} (hp : 1 ≤ p) {U : Set (Sp N)} (hU : IsOpen U)
    {w : Sp N → Tgt m} {g : Sp N → Mat m N} (hw : MemLp w (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hweak : HasWeakGrad U w g) (v : Sp N)
    {A : Set (Sp N)} (hA : MeasurableSet A)
    (hseg : ∀ y ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, y - t • v ∈ U) :
    ∫⁻ y in A, ‖w y - w (y - v)‖ₑ ^ p ≤ ∫⁻ x, ‖g x v‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hwl : LocallyIntegrable w volume := hw.locallyIntegrable hP1
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable hP1
  have hgv : MemLp (fun x => g x v) (ENNReal.ofReal p) volume :=
    (ContinuousLinearMap.apply ℝ (Tgt m) v).comp_memLp' hg
  have hgvl : LocallyIntegrable (fun x => g x v) volume := hgv.locallyIntegrable hP1
  set η : ℕ → ContDiffBump (0 : Sp N) := kerSeq
  set wj : ℕ → Sp N → Tgt m := fun j => (η j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w
  set dj : ℕ → Sp N → Tgt m := fun j =>
    (η j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] fun x => g x v
  have hwj : ∀ j, ContDiff ℝ 1 (wj j) := fun j =>
    (η j).hasCompactSupport_normed.contDiff_convolution_left _
      ((η j).contDiff_normed (n := 1)) hwl
  have hdj : ∀ j, Continuous (dj j) := fun j =>
    (η j).hasCompactSupport_normed.continuous_convolution_left _
      (η j).continuous_normed hgvl
  -- borne ponctuelle sur la zone de marge
  have hpt : ∀ j : ℕ, ∀ y ∈ segMargin U v (1 / ((j : ℝ) + 1)),
      ‖wj j y - wj j (y - v)‖ₑ ^ p ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖dj j (y - v + t • v)‖ₑ ^ p := by
    intro j y ⟨δ, hδ, hball⟩
    set γ : ℝ → Sp N := fun t => y - v + t • v
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) (η j).rOut ⊆ U := by
      intro t ht
      have h1 : γ t = y - (1 - t) • v := by simp only [γ]; module
      rw [h1]
      exact (closedBall_subset_closedBall (le_of_lt (by rw [kerSeq_rOut]; exact hδ))).trans
        (hball (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => wj j (γ s))
        (fderiv ℝ (wj j) (γ t) v) t := by
      intro t _
      have hd : HasDerivAt γ v t := by
        have := ((hasDerivAt_id t).smul_const v).const_add (y - v)
        rw [one_smul] at this
        exact this
      exact ((hwj j).differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hd
    have hcont : Continuous fun t => fderiv ℝ (wj j) (γ t) v :=
      (((hwj j).continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont.intervalIntegrable 0 1)
    have hγ0 : γ 0 = y - v := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ]
    rw [hγ0, hγ1] at hFTC
    have heq : ∀ t ∈ Ioc (0 : ℝ) 1, fderiv ℝ (wj j) (γ t) v = dj j (γ t) := by
      intro t ht
      have := fderiv_convolution_eq_convolution_grad_local (φg := (w, g)) hwl hgl hweak (η j)
        (hγ t ⟨ht.1.le, ht.2⟩)
      rw [this]
      exact convolution_apply_vec (η j).hasCompactSupport_normed (η j).continuous_normed hgl v _
    have hbound : ‖wj j y - wj j (y - v)‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖dj j (γ t)‖ₑ := by
      rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
      refine (enorm_integral_le_lintegral_enorm _).trans
        (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
      rw [heq t ht]
    have hJ := lintegral_rpow_le_Ioc hp (a := fun t => ‖dj j (γ t)‖)
      (continuous_norm.comp ((hdj j).comp (by fun_prop)))
    simp only [enorm_norm] at hJ
    calc ‖wj j y - wj j (y - v)‖ₑ ^ p
        ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ‖dj j (γ t)‖ₑ) ^ p := by gcongr
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖dj j (γ t)‖ₑ ^ p := hJ
  -- intégration
  have hint : ∀ j : ℕ, ∫⁻ y in A, (segMargin U v (1 / ((j : ℝ) + 1))).indicator
      (fun y => ‖wj j y - wj j (y - v)‖ₑ ^ p) y ≤ ∫⁻ x, ‖g x v‖ₑ ^ p := by
    intro j
    have hm : Measurable fun q : Sp N × ℝ => ‖dj j (q.1 - v + q.2 • v)‖ₑ ^ p :=
      ((((hdj j).comp (by fun_prop)).enorm).measurable.pow_const p)
    calc _ ≤ ∫⁻ y, (segMargin U v (1 / ((j : ℝ) + 1))).indicator
          (fun y => ‖wj j y - wj j (y - v)‖ₑ ^ p) y := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ y, ∫⁻ t in Ioc (0 : ℝ) 1, ‖dj j (y - v + t • v)‖ₑ ^ p := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ segMargin U v (1 / ((j : ℝ) + 1))
          · rw [indicator_of_mem hy]; exact hpt j y hy
          · rw [indicator_of_notMem hy]; exact zero_le
      _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ‖dj j (y - v + t • v)‖ₑ ^ p :=
          lintegral_lintegral_swap (f := fun y t => ‖dj j (y - v + t • v)‖ₑ ^ p)
            (μ := volume) (ν := volume.restrict (Ioc (0 : ℝ) 1)) hm.aemeasurable
      _ = ∫⁻ x, ‖dj j x‖ₑ ^ p := by
          have : ∀ t : ℝ, ∫⁻ y, ‖dj j (y - v + t • v)‖ₑ ^ p = ∫⁻ x, ‖dj j x‖ₑ ^ p := by
            intro t
            have := lintegral_add_right_eq_self (μ := volume)
              (fun x => ‖dj j x‖ₑ ^ p) (t • v - v)
            rw [← this]
            congr 1
            funext y
            congr 2
            abel_nf
          simp_rw [this]
          simp
      _ ≤ ∫⁻ x, ‖g x v‖ₑ ^ p := W1p0.convolution_lintegral_norm_rpow_le hp hgv (η j)
  -- passage à la limite
  have hrOut : Tendsto (fun j => (η j).rOut) atTop (𝓝 0) := by
    simp only [η, kerSeq_rOut]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hK : ∀ᶠ j in atTop, (η j).rOut ≤ 2 * (η j).rIn :=
    Eventually.of_forall fun j => by simp [η, kerSeq, halfBump]; linarith [show (0:ℝ) ≤ ((j:ℝ) + 1)⁻¹ by positivity]
  have hae_w := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrOut hK hwl
  have hae_wv : ∀ᵐ y ∂volume, Tendsto (fun j => wj j (y - v)) atTop (𝓝 (w (y - v))) :=
    (measurePreserving_sub_right volume v).quasiMeasurePreserving.ae hae_w
  set F : ℕ → Sp N → ℝ≥0∞ := fun j => (segMargin U v (1 / ((j : ℝ) + 1))).indicator
    (fun y => ‖wj j y - wj j (y - v)‖ₑ ^ p)
  have hFm : ∀ j, Measurable (F j) := fun j =>
    (((hwj j).continuous.sub ((hwj j).continuous.comp (continuous_id.sub continuous_const))).enorm
      |>.measurable.pow_const p).indicator (isOpen_segMargin U v _).measurableSet
  calc ∫⁻ y in A, ‖w y - w (y - v)‖ₑ ^ p
      = ∫⁻ y in A, liminf (fun j => F j y) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hae_w, ae_restrict_of_ae hae_wv, ae_restrict_mem hA]
          with y h1 h2 hyA
        obtain ⟨ε, hε, hyε⟩ := exists_mem_segMargin hU (hseg y hyA)
        have hev : ∀ᶠ j : ℕ in atTop, F j y = ‖wj j y - wj j (y - v)‖ₑ ^ p := by
          filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε)]
            with j hj
          exact indicator_of_mem (segMargin_anti hj hyε) _
        have hT : Tendsto (fun j => F j y) atTop (𝓝 (‖w y - w (y - v)‖ₑ ^ p)) := by
          refine Tendsto.congr' (EventuallyEq.symm hev) ?_
          exact ((ENNReal.continuous_rpow_const.tendsto _).comp
            ((continuous_enorm.tendsto _).comp (h1.sub h2)))
        exact hT.liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ y in A, F j y) atTop :=
        lintegral_liminf_le' fun j => (hFm j).aemeasurable
    _ ≤ ∫⁻ x, ‖g x v‖ₑ ^ p :=
        liminf_le_of_frequently_le' (Frequently.of_forall hint)

end Weak

end Det3D2D
