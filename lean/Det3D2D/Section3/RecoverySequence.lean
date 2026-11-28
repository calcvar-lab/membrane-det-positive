/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§1.4, §3.1 et §3.3.2 — Fonctionnelles de la plaque, énoncé du Théorème 3.2, suite de recouvrement.

* `energy3 W ε u = ∫_{Σ₁} W(∇_ε u)` : `I_ε` après changement d'échelle ;
* `avg u (x) = ∫_{-1/2}^{1/2} u(x, x₃) dx₃` : l'opérateur `π_ε` (après changement d'échelle) ;
* `energyRed W ε ψ = inf {I_ε(u) | π(u) = ψ}` : la fonctionnelle `𝓘_ε` du §3.1.1 ;
* `memEnergy W ψ = ∫_Σ 𝒵W₀(∇ψ)` : `I_mem` avec `W_mem = 𝒵W₀` (= `𝒬W₀`, Théorème 3.2) ;
* `Theorem32Statement` : l'énoncé du Théorème 3.2, sous la forme équivalente `EquivGammaPi-Gamma`
  (Γ-convergence de `𝓘_ε` vers `I_mem`).

Choix : comme dans la bibliothèque `Homogenization`, `W^{1,p}` est muni de la topologie de `Lᵖ`
(convergence forte des fonctions) au lieu de la convergence faible de `W^{1,p}` de l'article ;
sous l'hypothèse de coercivité, les deux donnent les mêmes Γ-limites (compacité de Rellich).

Résultat démontré ici (cœur de la Proposition `det>0Prop3`) : `limsup_energyRed_le`. Pour
`ψ, φ ∈ C¹_c(ℝ²;ℝ³)` avec `det(∇ψ | φ) ≥ a > 0` sur `Σ̄`,
`limsup_{ε→0} 𝓘_ε(ψ) ≤ ∫_Σ W(∇ψ | φ)`, par la suite `φ̂_ε(x, x₃) = ψ(x) + ε x₃ φ(x)`.
-/
import Det3D2D.Section3.Recovery
import Homogenization.AffSobolev
import Homogenization.GammaConvergence

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### `W^{1,p}` à partir d'une fonction lipschitzienne -/

/-- Une fonction lipschitzienne, restreinte à un ouvert borné, est dans `W^{1,p}`, de gradient
faible sa dérivée. -/
noncomputable def W1p.ofLipschitz {N m : ℕ} {P : ℝ≥0∞} {Ω : Set (Sp N)}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : Sp N → Tgt m} {K : ℝ≥0}
    (hf : LipschitzWith K f) : W1p N m P Ω where
  toFun := f
  grad := fderiv ℝ f
  memLp := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact MemLp.of_bound hf.continuous.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hΩm fun y hy => hC y (subset_closure hy))
  memLp_grad := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    exact MemLp.of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K
      (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hf)
  weak := Homogenization.LipschitzWith.hasWeakGrad hf Ω

@[simp] lemma W1p.ofLipschitz_toFun {N m : ℕ} {P : ℝ≥0∞} {Ω : Set (Sp N)}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : Sp N → Tgt m} {K : ℝ≥0}
    (hf : LipschitzWith K f) : (W1p.ofLipschitz (P := P) hΩm hΩb hf).toFun = f := rfl

@[simp] lemma W1p.ofLipschitz_grad {N m : ℕ} {P : ℝ≥0∞} {Ω : Set (Sp N)}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : Sp N → Tgt m} {K : ℝ≥0}
    (hf : LipschitzWith K f) : (W1p.ofLipschitz (P := P) hΩm hΩb hf).grad = fderiv ℝ f := rfl

/-! ### Fonctionnelles -/

/-- `(x, x₃) ∈ ℝ² × ℝ ↦ ℝ³`. -/
def lift (x : Sp 2) (t : ℝ) : Sp 3 := Fin.snoc (α := fun _ => ℝ) x t

@[simp] lemma hor_lift (x : Sp 2) (t : ℝ) : hor (lift x t) = x := by
  funext i; simp [hor, lift]

@[simp] lemma lift_two (x : Sp 2) (t : ℝ) : lift x t 2 = t :=
  Fin.snoc_last (α := fun _ => ℝ) t x

/-- `I_ε(u) = ∫_{Σ₁} W(∇_ε u)` (après changement d'échelle). -/
noncomputable def energy3 {P : ℝ≥0∞} {S : Set (Sp 2)} (W : M33 → ℝ≥0∞) (ε : ℝ)
    (u : W1p 3 3 P (thin S)) : ℝ≥0∞ :=
  ∫⁻ y in thin S, W (scaleGrad ε (u.grad y))

/-- `π(u)(x) = ∫_{-1/2}^{1/2} u(x, x₃) dx₃`. -/
noncomputable def avg (u : Sp 3 → Tgt 3) (x : Sp 2) : Tgt 3 :=
  ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), u (lift x t)

/-- `𝓘_ε(ψ) = inf {I_ε(u) | π(u) = ψ}`. -/
noncomputable def energyRed {P : ℝ≥0∞} {S : Set (Sp 2)} (W : M33 → ℝ≥0∞) (ε : ℝ)
    (ψ : W1p 2 3 P S) : ℝ≥0∞ :=
  ⨅ (u : W1p 3 3 P (thin S)) (_ : ∀ᵐ x ∂(volume.restrict S), avg u.toFun x = ψ.toFun x),
    energy3 W ε u

/-- `I_mem(ψ) = ∫_Σ 𝒵W₀(∇ψ)`. -/
noncomputable def memEnergy {P : ℝ≥0∞} {S : Set (Sp 2)} (W : M33 → ℝ≥0∞)
    (ψ : W1p 2 3 P S) : ℝ≥0∞ :=
  ∫⁻ x in S, Zaff (W0 W) (ψ.grad x)

/-- **Énoncé du Théorème 3.2** (forme `EquivGammaPi-Gamma`) : `𝓘_ε` Γ-converge vers `I_mem`,
avec `W_mem = 𝒵W₀`. (Énoncé seulement ; les hypothèses de l'article sont ajoutées au moment de
la démonstration.) -/
def Theorem32Statement (P : ℝ≥0∞) [Fact (1 ≤ P)] (S : Set (Sp 2)) (W : M33 → ℝ≥0∞) : Prop :=
  GammaConverges (fun ε => energyRed (P := P) (S := S) W ε) (memEnergy W)

/-! ### La suite de recouvrement `φ̂_ε(x, x₃) = ψ(x) + ε x₃ φ(x)` -/

/-- Troncature `t ↦ max(-1, min(1, t))` (égale à `t` sur `]-1/2, 1/2[`), qui rend la suite de
recouvrement globalement lipschitzienne. -/
noncomputable def clampT (t : ℝ) : ℝ := max (-1) (min 1 t)

lemma clampT_eq {t : ℝ} (ht : |t| ≤ 1) : clampT t = t := by
  rw [abs_le] at ht
  simp [clampT, min_eq_right ht.2, max_eq_right ht.1]

lemma abs_clampT_le (t : ℝ) : |clampT t| ≤ 1 := by
  rw [abs_le, clampT]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma lipschitzWith_clampT : LipschitzWith 1 clampT :=
  (LipschitzWith.id.const_min 1).const_max (-1)

/-- `φ̂_ε(y) = ψ(y₁, y₂) + ε clampT(y₃) φ(y₁, y₂)`. -/
noncomputable def recU (ε : ℝ) (ψ φ : Sp 2 → Tgt 3) (y : Sp 3) : Tgt 3 :=
  ψ (hor y) + (ε * clampT (y 2)) • φ (hor y)

lemma norm_hor_sub_le (y y' : Sp 3) : ‖hor y - hor y'‖ ≤ ‖y - y'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm (y - y') _

lemma lipschitzWith_recU (ε : ℝ) {ψ φ : Sp 2 → Tgt 3} {K₁ K₂ : ℝ≥0} (hψ : LipschitzWith K₁ ψ)
    (hφ : LipschitzWith K₂ φ) {Mφ : ℝ} (hMφ : ∀ x, ‖φ x‖ ≤ Mφ) :
    ∃ K : ℝ≥0, LipschitzWith K (recU ε ψ φ) := by
  refine ⟨_, LipschitzWith.of_dist_le' (K := K₁ + |ε| * (Mφ + K₂)) fun y y' => ?_⟩
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hd : ‖hor y - hor y'‖ ≤ dist y y' := (norm_hor_sub_le y y').trans (dist_eq_norm y y').ge
  have ht : |clampT (y 2) - clampT (y' 2)| ≤ dist y y' := by
    have h1 := lipschitzWith_clampT.dist_le_mul (y 2) (y' 2)
    have h2 : dist (y 2) (y' 2) ≤ dist y y' := dist_le_pi_dist y y' 2
    rw [Real.dist_eq] at h1
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have hψd : ‖ψ (hor y) - ψ (hor y')‖ ≤ K₁ * dist y y' := by
    rw [← dist_eq_norm]
    exact (hψ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm]) K₁.2)
  have hφd : ‖φ (hor y) - φ (hor y')‖ ≤ K₂ * dist y y' := by
    rw [← dist_eq_norm]
    exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm]) K₂.2)
  have hc' : |clampT (y' 2)| ≤ 1 := abs_clampT_le _
  rw [dist_eq_norm]
  have key : recU ε ψ φ y - recU ε ψ φ y' = (ψ (hor y) - ψ (hor y')) +
      ((ε * (clampT (y 2) - clampT (y' 2))) • φ (hor y) +
        (ε * clampT (y' 2)) • (φ (hor y) - φ (hor y'))) := by
    simp only [recU, smul_sub, mul_sub, sub_smul]; abel
  rw [key]
  have hdist0 : 0 ≤ dist y y' := dist_nonneg
  calc ‖(ψ (hor y) - ψ (hor y')) + ((ε * (clampT (y 2) - clampT (y' 2))) • φ (hor y) +
        (ε * clampT (y' 2)) • (φ (hor y) - φ (hor y')))‖
      ≤ ‖ψ (hor y) - ψ (hor y')‖ + (|ε| * |clampT (y 2) - clampT (y' 2)| * ‖φ (hor y)‖ +
          |ε| * |clampT (y' 2)| * ‖φ (hor y) - φ (hor y')‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    _ ≤ K₁ * dist y y' + (|ε| * dist y y' * Mφ + |ε| * 1 * (K₂ * dist y y')) := by
        gcongr
        exact hMφ _
    _ = (K₁ + |ε| * (Mφ + K₂)) * dist y y' := by ring

/-- Dérivée de la suite de recouvrement en un point de la plaque (`|y₃| < 1`). -/
lemma hasFDerivAt_recU (ε : ℝ) {ψ φ : Sp 2 → Tgt 3} (hψ : Differentiable ℝ ψ)
    (hφ : Differentiable ℝ φ) {y : Sp 3} (hy : |y 2| < 1) :
    HasFDerivAt (recU ε ψ φ)
      ((fderiv ℝ ψ (hor y)).comp proj12 + (ε * y 2) • ((fderiv ℝ φ (hor y)).comp proj12) +
        (ε • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight
          (φ (hor y))) y := by
  have hhor : ∀ z, hor z = proj12 z := fun _ => rfl
  -- Fonction égale à `recU` près de `y`.
  set v : Sp 3 → Tgt 3 := fun z => ψ (hor z) + (ε * z 2) • φ (hor z)
  have hev : recU ε ψ φ =ᶠ[𝓝 y] v := by
    have : {z : Sp 3 | |z 2| < 1} ∈ 𝓝 y :=
      (isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const).mem_nhds hy
    filter_upwards [this] with z hz
    simp only [recU, v, clampT_eq hz.le]
  have hψ' : HasFDerivAt (fun z => ψ (hor z)) ((fderiv ℝ ψ (hor y)).comp proj12) y := by
    have := (hψ (hor y)).hasFDerivAt.comp y proj12.hasFDerivAt
    simpa [hhor] using this
  have hφ' : HasFDerivAt (fun z => φ (hor z)) ((fderiv ℝ φ (hor y)).comp proj12) y := by
    have := (hφ (hor y)).hasFDerivAt.comp y proj12.hasFDerivAt
    simpa [hhor] using this
  have hs : HasFDerivAt (fun z : Sp 3 => ε * z 2)
      (ε • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt).const_mul ε
  have hv : HasFDerivAt v _ y := hψ'.add (hs.smul hφ')
  refine (hv.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext1 w
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  abel

/-- Gradient remis à l'échelle de la suite de recouvrement :
`∇_ε φ̂_ε(x, x₃) = (∇ψ(x) + ε x₃ ∇φ(x) | φ(x))`. -/
lemma scaleGrad_fderiv_recU {ε : ℝ} (hε : ε ≠ 0) {ψ φ : Sp 2 → Tgt 3} (hψ : Differentiable ℝ ψ)
    (hφ : Differentiable ℝ φ) {y : Sp 3} (hy : |y 2| < 1) :
    scaleGrad ε (fderiv ℝ (recU ε ψ φ) y) =
      aug (fderiv ℝ ψ (hor y) + (ε * y 2) • fderiv ℝ φ (hor y)) (φ (hor y)) := by
  rw [(hasFDerivAt_recU ε hψ hφ hy).fderiv]
  ext1 w
  have h12 : proj12 (diagScale ε w) = proj12 w := by
    funext i; fin_cases i <;> simp [proj12, diagScale]
  have h2 : (diagScale ε w) 2 = ε⁻¹ * w 2 := by simp [diagScale]
  simp only [scaleGrad,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, h12, aug_apply]
  have h2' : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) (diagScale ε w)
      = ε⁻¹ * w 2 := h2
  rw [h2', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  rfl

/-- `∫_{-1/2}^{1/2} x₃ dx₃ = 0`. -/
lemma integral_Ioo_half_id : ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), t = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    integral_id]
  norm_num

/-- La moyenne en `x₃` de la suite de recouvrement est `ψ` : `π(φ̂_ε) = ψ`. -/
lemma avg_recU (ε : ℝ) (ψ φ : Sp 2 → Tgt 3) (x : Sp 2) : avg (recU ε ψ φ) x = ψ x := by
  have hcongr : ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), recU ε ψ φ (lift x t) =
      ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), (ψ x + (ε * t) • φ x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [recU, clampT_eq this]
  have hfin : volume (Ioo (-1 / 2 : ℝ) (1 / 2)) < ∞ := measure_Ioo_lt_top
  have hi1 : IntegrableOn (fun _ : ℝ => ψ x) (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    integrableOn_const hfin.ne
  have hi2 : IntegrableOn (fun t : ℝ => (ε * t) • φ x) (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    have hc : Continuous fun t : ℝ => (ε * t) • φ x := by fun_prop
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [avg, hcongr, integral_add hi1 hi2, setIntegral_const, integral_smul_const,
    integral_const_mul, integral_Ioo_half_id]
  norm_num [Measure.real]

/-! ### Borne supérieure (cœur de la Proposition `det>0Prop3`) -/

/-- **Borne `limsup`** : pour `ψ ∈ C¹(ℝ²;ℝ³)` lipschitzienne, `φ ∈ C¹_c(ℝ²;ℝ³)` avec `det(∇ψ | φ) ≥ a > 0` sur `Σ̄`, et `W`
continue vérifiant `Hyp3Example:m=N`,
`limsup_{ε→0⁺} 𝓘_ε(ψ) ≤ ∫_Σ W(∇ψ(x) | φ(x)) dx`. -/
theorem limsup_energyRed_le {P : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSm : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {ψ φ : Sp 2 → Tgt 3}
    (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {a : ℝ} (ha : 0 < a)
    (hdet : ∀ x ∈ closure S, a ≤ wedge (fderiv ℝ ψ x) ⬝ᵥ φ x)
    {K₀ : ℝ≥0} (hψL : LipschitzWith K₀ ψ) :
    limsup (fun ε => energyRed W ε (W1p.ofLipschitz (P := P) hSm hSb hψL)) (𝓝[>] 0) ≤
      ∫⁻ x in S, W (aug (fderiv ℝ ψ x) (φ x)) := by
  obtain ⟨K₂, hφL⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hTm : MeasurableSet (thin S) := measurableSet_thin hSm
  have hTb : Bornology.IsBounded (thin S) := by
    obtain ⟨R, hR⟩ := hSb.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : Sp 3)) (r := max R 1)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right zero_le_one)).2 fun i => ?_
    have hhy := hR hy.1
    rw [Metric.mem_closedBall, dist_zero_right] at hhy
    fin_cases i
    · exact (norm_le_pi_norm (hor y) 0).trans (hhy.trans (le_max_left _ _))
    · exact (norm_le_pi_norm (hor y) 1).trans (hhy.trans (le_max_left _ _))
    · have h2 := hy.2
      show ‖y 2‖ ≤ max R 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h2.1, h2.2, le_max_right R 1]
  -- Pour `ε > 0`, `𝓘_ε(ψ) ≤ I_ε(φ̂_ε)`.
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), energyRed W ε (W1p.ofLipschitz (P := P) hSm hSb hψL) ≤
      ∫⁻ y in thin S, W (aug (fderiv ℝ ψ (hor y) + (ε * y 2) • fderiv ℝ φ (hor y))
        (φ (hor y))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨K, hK⟩ := lipschitzWith_recU ε hψL hφL hMφ
    set u : W1p 3 3 P (thin S) := W1p.ofLipschitz hTm hTb hK
    have havg : ∀ᵐ x ∂(volume.restrict S),
        avg u.toFun x = (W1p.ofLipschitz (P := P) hSm hSb hψL).toFun x :=
      Eventually.of_forall fun x => avg_recU ε ψ φ x
    refine (iInf₂_le u havg).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun hTm fun y hy => ?_
    have hy2 : |y 2| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hy.2.1, hy.2.2]
    simp only [u, W1p.ofLipschitz_grad]
    rw [scaleGrad_fderiv_recU (ne_of_gt hε) hψd hφd hy2]
  have hT := tendsto_recovery_energy hp hW hgrowth hSm hSb
    (hψ.continuous_fderiv (by simp)) (hφ.continuous_fderiv (by simp)) hφ.continuous ha hdet
  calc limsup (fun ε => energyRed W ε (W1p.ofLipschitz (P := P) hSm hSb hψL)) (𝓝[>] 0)
      ≤ limsup (fun ε : ℝ => ∫⁻ y in thin S, W (aug (fderiv ℝ ψ (hor y) +
          (ε * y 2) • fderiv ℝ φ (hor y)) (φ (hor y)))) (𝓝[>] 0) := limsup_le_limsup hle
    _ = ∫⁻ x in S, W (aug (fderiv ℝ ψ x) (φ x)) := hT.limsup_eq

end Sec3

end Det3D2D
