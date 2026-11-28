/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Convergence faible dans `Lᵖ(Ω)` et mollification.

* `WeakLpTendsto q Ω f f₀` : `∫_Ω fₙ · φ → ∫_Ω f₀ · φ` pour tout `φ ∈ L^q(Ω)` ;
* `tendsto_conv_of_weak` : si `fₙ ⇀ 0`, alors `(η ⋆ 𝟙_Ω fₙ)(c) → 0` en tout point `c` ;
* `tendsto_lintegral_conv_of_weak` : si de plus `∫_Ω |fₙ| ≤ M`, alors
  `∫_A |(η ⋆ 𝟙_Ω fₙ)(· - v)|ᵖ → 0` pour `|A| < ∞` (convergence dominée).
-/
import Det3D2D.Weak.Translation

open Set Filter Topology MeasureTheory Metric Homogenization
open scoped ENNReal NNReal Convolution

namespace Det3D2D

namespace Weak

variable {N m : ℕ}

/-- Convergence faible dans `Lᵖ(Ω;ℝᵐ)` : `∫_Ω fₙ · φ → ∫_Ω f₀ · φ` pour tout `φ ∈ L^q(Ω)`
(`q` l'exposant conjugué). -/
def WeakLpTendsto (q : ℝ≥0∞) (Ω : Set (Sp N)) (f : ℕ → Sp N → Tgt m) (f₀ : Sp N → Tgt m) :
    Prop :=
  ∀ φ : Sp N → Tgt m, MemLp φ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, f n x ⬝ᵥ φ x) atTop (𝓝 (∫ x in Ω, f₀ x ⬝ᵥ φ x))

lemma exists_bound_normed (η : ContDiffBump (0 : Sp N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, η.normed volume t ≤ C := by
  obtain ⟨C, hC⟩ := (η.continuous_normed (μ := volume)).bounded_above_of_compact_support
    (η.hasCompactSupport_normed (μ := volume))
  exact ⟨max C 0, le_max_right _ _, fun t =>
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC t))).trans (le_max_left _ _)⟩

/-- Formule « coordonnée » de la convolution. -/
lemma conv_indicator_apply {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {f : Sp N → Tgt m}
    (hf : LocallyIntegrable (Ω.indicator f) volume) (η : ContDiffBump (0 : Sp N)) (c : Sp N)
    (i : Fin m) :
    (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] Ω.indicator f) c i =
      ∫ x in Ω, f x ⬝ᵥ (fun j => if j = i then η.normed volume (c - x) else 0) := by
  have hex := (η.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (η.continuous_normed (μ := volume)) hf c
  have hint : Integrable (fun t => η.normed volume t • Ω.indicator f (c - t)) volume := hex
  rw [convolution_lsmul]
  have h1 : (∫ t, η.normed volume t • Ω.indicator f (c - t)) i =
      ∫ t, η.normed volume t * Ω.indicator f (c - t) i := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).integral_comp_comm
      hint
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  rw [h1]
  have h2 : ∫ t, η.normed volume t * Ω.indicator f (c - t) i =
      ∫ x, η.normed volume (c - x) * Ω.indicator f x i := by
    have := integral_sub_left_eq_self (μ := volume)
      (fun x => η.normed volume (c - x) * Ω.indicator f x i) c
    simp only [sub_sub_cancel] at this
    exact this
  rw [h2, ← integral_indicator hΩ]
  congr 1; funext x
  by_cases hx : x ∈ Ω
  · simp [indicator_of_mem hx, dotProduct, mul_comm]
  · simp [indicator_of_notMem hx]

/-- **Convergence ponctuelle des mollifiées.** -/
theorem tendsto_conv_of_weak {q : ℝ≥0∞} {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω)
    (hΩf : volume Ω ≠ ∞) {f : ℕ → Sp N → Tgt m} (hfl : ∀ n, LocallyIntegrable (Ω.indicator (f n)) volume)
    (hw : WeakLpTendsto q Ω f 0) (η : ContDiffBump (0 : Sp N)) (c : Sp N) :
    Tendsto (fun n => (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] Ω.indicator (f n)) c)
      atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  simp_rw [conv_indicator_apply hΩ (hfl _) η c i]
  obtain ⟨C, hC0, hC⟩ := exists_bound_normed η
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩf.lt_top⟩
  have hφ : MemLp (fun x : Sp N => fun j : Fin m => if j = i then η.normed volume (c - x) else 0)
      q (volume.restrict Ω) := by
    refine MemLp.of_bound (C := C) ?_ (Eventually.of_forall fun x => ?_)
    · refine (Continuous.aestronglyMeasurable ?_)
      refine continuous_pi fun j => ?_
      split_ifs
      · exact (η.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)
      · exact continuous_const
    · refine (pi_norm_le_iff_of_nonneg hC0).2 fun j => ?_
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (η.nonneg_normed _)]; exact hC _
      · simpa using hC0
  have := hw _ hφ
  simpa using this

/-- Borne uniforme de la mollifiée par la norme `L¹(Ω)`. -/
lemma enorm_conv_indicator_le {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {f : Sp N → Tgt m}
    (η : ContDiffBump (0 : Sp N)) {C : ℝ} (hC : ∀ t, η.normed volume t ≤ C) (c : Sp N) :
    ‖(η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] Ω.indicator f) c‖ₑ ≤
      ENNReal.ofReal C * ∫⁻ x in Ω, ‖f x‖ₑ := by
  rw [convolution_lsmul]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ t, ‖η.normed volume t • Ω.indicator f (c - t)‖ₑ
      ≤ ∫⁻ t, ENNReal.ofReal C * ‖Ω.indicator f (c - t)‖ₑ := by
        refine lintegral_mono fun t => ?_
        rw [enorm_smul, Real.enorm_eq_ofReal (η.nonneg_normed t)]
        gcongr
        exact hC t
    _ = ENNReal.ofReal C * ∫⁻ t, ‖Ω.indicator f (c - t)‖ₑ := lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C * ∫⁻ x in Ω, ‖f x‖ₑ := by
        congr 1
        rw [lintegral_sub_left_eq_self (fun x => ‖Ω.indicator f x‖ₑ) c]
        simp_rw [enorm_indicator_eq_indicator_enorm]
        rw [lintegral_indicator hΩ]

/-- **Convergence vers 0 des intégrales des mollifiées** (convergence dominée). -/
theorem tendsto_lintegral_conv_of_weak {q : ℝ≥0∞} {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω)
    (hΩf : volume Ω ≠ ∞) {f : ℕ → Sp N → Tgt m}
    (hfl : ∀ n, LocallyIntegrable (Ω.indicator (f n)) volume) (hw : WeakLpTendsto q Ω f 0)
    {M : ℝ≥0∞} (hMt : M ≠ ∞) (hM : ∀ n, ∫⁻ x in Ω, ‖f n x‖ₑ ≤ M)
    (η : ContDiffBump (0 : Sp N)) (v : Sp N) {A : Set (Sp N)} (hAf : volume A ≠ ∞)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => ∫⁻ y in A,
      ‖(η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] Ω.indicator (f n)) (y - v)‖ₑ ^ p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_normed η
  have hcont : ∀ n, Continuous
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] Ω.indicator (f n)) := fun n =>
    (η.hasCompactSupport_normed (μ := volume)).continuous_convolution_left _
      (η.continuous_normed (μ := volume)) (hfl n)
  have h := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict A)
    (f := fun _ => 0) (fun _ => (ENNReal.ofReal C * M) ^ p)
    (fun n => (((hcont n).comp (continuous_id.sub continuous_const)).enorm.measurable.pow_const p))
    (fun n => Eventually.of_forall fun y => by
      dsimp only
      gcongr
      exact (enorm_conv_indicator_le hΩ η hC _).trans (by gcongr; exact hM n))
    (by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMt)) hAf)
    (Eventually.of_forall fun y => by
      have h0 := tendsto_conv_of_weak hΩ hΩf hfl hw η (y - v)
      have := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp h0)
      simpa [ENNReal.zero_rpow_of_pos hp, Function.comp_def] using this)
  simpa using h

end Weak

end Det3D2D
