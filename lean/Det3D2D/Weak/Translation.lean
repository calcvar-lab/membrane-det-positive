/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Outils pour « convergence faible dans `W^{1,p}` ⇒ convergence forte dans `Lᵖ` » (sur un ouvert
borné à bord lipschitzien), utilisée pour identifier la relaxée faible (Th. 2.1) et la relaxée
`Lᵖ` du Lean.

**Estimation de translation** (`lintegral_sub_translate_le`) : si `g` est un gradient faible de
`w` sur l'ouvert `U` et si le segment `[y - v, y]` est contenu dans `U` pour tout `y ∈ A`, alors
`∫_A |w(y) - w(y - v)|ᵖ ≤ |v|ᵖ ∫ |g|ᵖ`.

Preuve : mollification `w_ε = η_ε ⋆ w` ; sur les points dont le segment est à distance `> ε` du
bord, `∇w_ε = η_ε ⋆ g` le long du segment, formule de Taylor intégrale, Jensen, Tonelli et
invariance par translation ; puis lemme de Fatou quand `ε → 0` (convergence p.p. de `η_ε ⋆ w`).
-/
import Homogenization.HomothetyMollify
import Homogenization.SmoothApproxW1p0
import Homogenization.Mollify

open Set Filter Topology MeasureTheory Metric Homogenization
open scoped ENNReal NNReal Convolution

namespace Det3D2D

namespace Weak

variable {N m : ℕ}

/-! ### Marge d'un segment dans un ouvert -/

/-- Les `y` dont le segment `[y - v, y]` est à distance `> ε` du complémentaire de `U`. -/
def segMargin (U : Set (Sp N)) (v : Sp N) (ε : ℝ) : Set (Sp N) :=
  {y | ∃ δ > ε, ∀ t ∈ Icc (0 : ℝ) 1, closedBall (y - t • v) δ ⊆ U}

lemma isOpen_segMargin (U : Set (Sp N)) (v : Sp N) (ε : ℝ) : IsOpen (segMargin U v ε) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨δ, hδ, h⟩
  refine ⟨(δ - ε) / 2, by linarith, fun y' hy' => ⟨(δ + ε) / 2, by linarith, fun t ht z hz => ?_⟩⟩
  refine h t ht ?_
  rw [mem_closedBall] at hz ⊢
  rw [mem_ball] at hy'
  have : dist (y' - t • v) (y - t • v) = dist y' y := by
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  linarith [dist_triangle z (y' - t • v) (y - t • v)]

lemma segMargin_anti {U : Set (Sp N)} {v : Sp N} {ε ε' : ℝ} (h : ε ≤ ε') :
    segMargin U v ε' ⊆ segMargin U v ε := fun _ ⟨δ, hδ, hy⟩ => ⟨δ, lt_of_le_of_lt h hδ, hy⟩

lemma exists_mem_segMargin {U : Set (Sp N)} (hU : IsOpen U) {v y : Sp N}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, y - t • v ∈ U) : ∃ ε > 0, y ∈ segMargin U v ε := by
  set K := (fun t : ℝ => y - t • v) '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKU : K ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hy t ht
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨δ / 2, half_pos hδ, δ, half_lt_self hδ, fun t ht =>
    (closedBall_subset_cthickening (mem_image_of_mem _ ht) δ).trans hδU⟩

/-! ### Jensen sur `[0,1]` -/

lemma lintegral_rpow_le_Ioc {p : ℝ} (hp : 1 ≤ p) {a : ℝ → ℝ} (ha : Continuous a) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ‖a t‖ₑ) ^ p ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖a t‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) hP
    ha.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le] at h
  calc (∫⁻ t in Ioc (0 : ℝ) 1, ‖a t‖ₑ) ^ p
      ≤ ((∫⁻ t in Ioc (0 : ℝ) 1, ‖a t‖ₑ ^ p) ^ (1 / p)) ^ p := by gcongr
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖a t‖ₑ ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-! ### Estimation de translation -/

/-- Le noyau de pas `1/(j+1)`. -/
noncomputable def kerSeq (j : ℕ) : ContDiffBump (0 : Sp N) :=
  halfBump (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)

lemma kerSeq_rOut (j : ℕ) : (kerSeq (N := N) j).rOut = 1 / ((j : ℝ) + 1) := rfl

/-- **Estimation de translation pour les fonctions faiblement dérivables.** -/
theorem lintegral_sub_translate_le {p : ℝ} (hp : 1 ≤ p) {U : Set (Sp N)} (hU : IsOpen U)
    {w : Sp N → Tgt m} {g : Sp N → Mat m N} (hw : MemLp w (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hweak : HasWeakGrad U w g) (v : Sp N)
    {A : Set (Sp N)} (hA : MeasurableSet A)
    (hseg : ∀ y ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, y - t • v ∈ U) :
    ∫⁻ y in A, ‖w y - w (y - v)‖ₑ ^ p ≤ ‖v‖ₑ ^ p * ∫⁻ x, ‖g x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hwl : LocallyIntegrable w volume := hw.locallyIntegrable hP1
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable hP1
  set η : ℕ → ContDiffBump (0 : Sp N) := kerSeq
  set wj : ℕ → Sp N → Tgt m := fun j => (η j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w
  set gj : ℕ → Sp N → Mat m N := fun j =>
    (η j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g
  have hwj : ∀ j, ContDiff ℝ 1 (wj j) := fun j =>
    (η j).hasCompactSupport_normed.contDiff_convolution_left _
      ((η j).contDiff_normed (n := 1)) hwl
  have hgj : ∀ j, Continuous (gj j) := fun j =>
    (η j).hasCompactSupport_normed.continuous_convolution_left _
      (η j).continuous_normed hgl
  -- borne ponctuelle sur la zone de marge
  have hpt : ∀ j : ℕ, ∀ y ∈ segMargin U v (1 / ((j : ℝ) + 1)),
      ‖wj j y - wj j (y - v)‖ₑ ^ p ≤
        ‖v‖ₑ ^ p * ∫⁻ t in Ioc (0 : ℝ) 1, ‖gj j (y - v + t • v)‖ₑ ^ p := by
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
    have heq : ∀ t ∈ Ioc (0 : ℝ) 1, fderiv ℝ (wj j) (γ t) v = gj j (γ t) v := by
      intro t ht
      have := fderiv_convolution_eq_convolution_grad_local (φg := (w, g)) hwl hgl hweak (η j)
        (hγ t ⟨ht.1.le, ht.2⟩)
      rw [this]
    have hbound : ‖wj j y - wj j (y - v)‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖gj j (γ t)‖ₑ * ‖v‖ₑ := by
      rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
      refine (enorm_integral_le_lintegral_enorm _).trans
        (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
      rw [heq t ht]
      exact (gj j (γ t)).le_opENorm v
    have hJ := lintegral_rpow_le_Ioc hp (a := fun t => ‖gj j (γ t)‖)
      (continuous_norm.comp ((hgj j).comp (by fun_prop)))
    simp only [enorm_norm] at hJ
    calc ‖wj j y - wj j (y - v)‖ₑ ^ p
        ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ‖gj j (γ t)‖ₑ * ‖v‖ₑ) ^ p := by gcongr
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, ‖gj j (γ t)‖ₑ) ^ p * ‖v‖ₑ ^ p := by
          rw [lintegral_mul_const' _ _ enorm_ne_top, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      _ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ‖gj j (γ t)‖ₑ ^ p) * ‖v‖ₑ ^ p := by gcongr
      _ = _ := mul_comm _ _
  -- intégration
  have hint : ∀ j : ℕ, ∫⁻ y in A, (segMargin U v (1 / ((j : ℝ) + 1))).indicator
      (fun y => ‖wj j y - wj j (y - v)‖ₑ ^ p) y ≤ ‖v‖ₑ ^ p * ∫⁻ x, ‖g x‖ₑ ^ p := by
    intro j
    have hm : Measurable fun q : Sp N × ℝ => ‖gj j (q.1 - v + q.2 • v)‖ₑ ^ p :=
      ((((hgj j).comp (by fun_prop)).enorm).measurable.pow_const p)
    calc _ ≤ ∫⁻ y, (segMargin U v (1 / ((j : ℝ) + 1))).indicator
          (fun y => ‖wj j y - wj j (y - v)‖ₑ ^ p) y := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ y, ‖v‖ₑ ^ p * ∫⁻ t in Ioc (0 : ℝ) 1, ‖gj j (y - v + t • v)‖ₑ ^ p := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ segMargin U v (1 / ((j : ℝ) + 1))
          · rw [indicator_of_mem hy]; exact hpt j y hy
          · rw [indicator_of_notMem hy]; exact zero_le
      _ = ‖v‖ₑ ^ p * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ‖gj j (y - v + t • v)‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)]
          congr 1
          exact lintegral_lintegral_swap (f := fun y t => ‖gj j (y - v + t • v)‖ₑ ^ p)
            (μ := volume) (ν := volume.restrict (Ioc (0 : ℝ) 1)) hm.aemeasurable
      _ = ‖v‖ₑ ^ p * ∫⁻ x, ‖gj j x‖ₑ ^ p := by
          congr 1
          have : ∀ t : ℝ, ∫⁻ y, ‖gj j (y - v + t • v)‖ₑ ^ p = ∫⁻ x, ‖gj j x‖ₑ ^ p := by
            intro t
            have := lintegral_add_right_eq_self (μ := volume)
              (fun x => ‖gj j x‖ₑ ^ p) (t • v - v)
            rw [← this]
            congr 1
            funext y
            congr 2
            abel_nf
          simp_rw [this]
          simp
      _ ≤ ‖v‖ₑ ^ p * ∫⁻ x, ‖g x‖ₑ ^ p :=
          mul_le_mul_right (W1p0.convolution_lintegral_norm_rpow_le hp hg (η j)) _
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
    _ ≤ ‖v‖ₑ ^ p * ∫⁻ x, ‖g x‖ₑ ^ p :=
        liminf_le_of_frequently_le' (Frequently.of_forall hint)

/-! ### Jensen pour une mesure de probabilité -/

lemma lintegral_enorm_rpow_le_of_prob {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E} (hf : AEStronglyMeasurable f μ)
    {p : ℝ} (hp : 1 ≤ p) : (∫⁻ x, ‖f x‖ₑ ∂μ) ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) hP hf
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le] at h
  calc (∫⁻ x, ‖f x‖ₑ ∂μ) ^ p ≤ ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p := by gcongr
    _ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-! ### Translation moyennée par un noyau -/

/-- La mesure de probabilité de densité `η.normed`. -/
noncomputable def kerMeasure (η : ContDiffBump (0 : Sp N)) : Measure (Sp N) :=
  volume.withDensity fun z => ENNReal.ofReal (η.normed volume z)

lemma measurable_kerDensity (η : ContDiffBump (0 : Sp N)) :
    Measurable fun z : Sp N => ENNReal.ofReal (η.normed volume z) :=
  ENNReal.measurable_ofReal.comp η.continuous_normed.measurable

instance (η : ContDiffBump (0 : Sp N)) : IsProbabilityMeasure (kerMeasure η) := by
  refine ⟨?_⟩
  rw [kerMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal η.integrable_normed
      (Eventually.of_forall fun z => η.nonneg_normed z)]
  simp [η.integral_normed]

lemma ae_kerMeasure_mem (η : ContDiffBump (0 : Sp N)) :
    ∀ᵐ z ∂(kerMeasure η), z ∈ closedBall (0 : Sp N) η.rOut := by
  rw [kerMeasure, ae_withDensity_iff (measurable_kerDensity η)]
  refine Eventually.of_forall fun z hz => ?_
  have hpos : 0 < η.normed volume z := by
    rcases (η.nonneg_normed z).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h, ENNReal.ofReal_zero]) hz
  have : z ∈ Function.support (η.normed volume) := hpos.ne'
  rw [η.support_normed_eq (μ := volume)] at this
  exact ball_subset_closedBall this

/-- **Translation moyennée.** Si les segments `[y - (v + z), y]`, `|z| ≤ r`, sont dans `U` pour
`y ∈ A` (`r` le rayon du noyau), alors `∫_A |w(y) - (η ⋆ w)(y - v)|ᵖ ≤ (|v| + r)ᵖ ∫ |g|ᵖ`. -/
theorem lintegral_sub_conv_translate_le {p : ℝ} (hp : 1 ≤ p) {U : Set (Sp N)} (hU : IsOpen U)
    {w : Sp N → Tgt m} {g : Sp N → Mat m N} (hwm : Measurable w)
    (hw : MemLp w (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hweak : HasWeakGrad U w g) (η : ContDiffBump (0 : Sp N)) (v : Sp N)
    {A : Set (Sp N)} (hA : MeasurableSet A)
    (hseg : ∀ y ∈ A, ∀ z ∈ closedBall (0 : Sp N) η.rOut, ∀ t ∈ Icc (0 : ℝ) 1,
      y - t • (v + z) ∈ U) :
    ∫⁻ y in A, ‖w y - (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w) (y - v)‖ₑ ^ p ≤
      (‖v‖ₑ + ENNReal.ofReal η.rOut) ^ p * ∫⁻ x, ‖g x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hwl : LocallyIntegrable w volume := hw.locallyIntegrable hP1
  set k : Sp N → ℝ := η.normed volume
  set ν := kerMeasure η
  -- borne ponctuelle (Jensen)
  have hpt : ∀ y, ‖w y - (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w) (y - v)‖ₑ ^ p ≤
      ∫⁻ z, ‖w y - w (y - (v + z))‖ₑ ^ p ∂ν := by
    intro y
    have hconv := (η.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (η.continuous_normed (μ := volume)) hwl (y - v)
    have hI1 : Integrable (fun z => k z • w y) volume := η.integrable_normed.smul_const _
    have heq : w y - (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w) (y - v) =
        ∫ z, k z • (w y - w (y - (v + z))) := by
      rw [convolution_lsmul]
      have h1 : w y = ∫ z, k z • w y := by
        rw [integral_smul_const, η.integral_normed, one_smul]
      conv_lhs => rw [h1]
      have hconv' : Integrable (fun t => k t • w (y - v - t)) volume := hconv
      rw [← integral_sub hI1 hconv']
      congr 1; funext z
      rw [smul_sub, show y - v - z = y - (v + z) by abel]
    have hF : Measurable fun z => w y - w (y - (v + z)) :=
      measurable_const.sub (hwm.comp (measurable_const.sub (measurable_const.add measurable_id)))
    have h1 : ‖w y - (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w) (y - v)‖ₑ ≤
        ∫⁻ z, ‖w y - w (y - (v + z))‖ₑ ∂ν := by
      rw [heq]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      show _ = ∫⁻ z, ‖w y - w (y - (v + z))‖ₑ ∂(kerMeasure η)
      rw [kerMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_kerDensity η)
        hF.enorm]
      congr 1; funext z
      simp only [Pi.mul_apply, enorm_smul]
      rw [Real.enorm_eq_ofReal (η.nonneg_normed z)]
    calc _ ≤ (∫⁻ z, ‖w y - w (y - (v + z))‖ₑ ∂ν) ^ p := by gcongr
      _ ≤ _ := lintegral_enorm_rpow_le_of_prob hF.aestronglyMeasurable hp
  have hm : Measurable fun q : Sp N × Sp N => ‖w q.1 - w (q.1 - (v + q.2))‖ₑ ^ p :=
    ((hwm.comp measurable_fst).sub (hwm.comp (measurable_fst.sub
      (measurable_const.add measurable_snd)))).enorm.pow_const p
  calc _ ≤ ∫⁻ y in A, (∫⁻ z, ‖w y - w (y - (v + z))‖ₑ ^ p ∂ν) := lintegral_mono hpt
    _ = ∫⁻ z, (∫⁻ y in A, ‖w y - w (y - (v + z))‖ₑ ^ p) ∂ν :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _z, ((‖v‖ₑ + ENNReal.ofReal η.rOut) ^ p * ∫⁻ x, ‖g x‖ₑ ^ p) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_kerMeasure_mem η] with z hz
        refine (lintegral_sub_translate_le hp hU hw hg hweak (v + z) hA
          fun y hy t ht => hseg y hy z hz t ht).trans ?_
        gcongr
        refine (enorm_add_le _ _).trans ?_
        gcongr
        rw [mem_closedBall, dist_zero_right] at hz
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hz
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end Weak

end Det3D2D
