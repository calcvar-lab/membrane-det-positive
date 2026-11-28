/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Prolongement constant dans l'épaisseur** : si `ψ ∈ W^{1,p}(Σ;ℝ³)`, alors
`ψ̃(x, x₃) = ψ(x)` est dans `W^{1,p}(Σ₁;ℝ³)`, de gradient `∇ψ̃ = (∇ψ | 0)` (`W1p.extHor`).
Il sert à écrire la suite de recouvrement `φ̂_ε = ψ + ε x₃ φ` du §3.2.2 pour `ψ` seulement affine
par morceaux (`W1p.recov`), avec `π(φ̂_ε) = ψ` (`avg_recov`).
-/
import Det3D2D.Section3.GammaLiminf

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

lemma decomp_e3 (y : Sp 3) : y = incl12 (proj12 y) + y 2 • e3 := by
  funext i; fin_cases i <;> simp [incl12, proj12, e3]

lemma lift_eq_incl12 (x : Sp 2) (t : ℝ) : lift x t = incl12 x + t • e3 := by
  conv_lhs => rw [decomp_e3 (lift x t)]
  rw [proj12_eq_hor, hor_lift, lift_two]

lemma hasFDerivAt_lift_left (x : Sp 2) (t : ℝ) :
    HasFDerivAt (fun x => lift x t) incl12 x := by
  have : (fun x => lift x t) = fun x => incl12 x + t • e3 := funext fun x => lift_eq_incl12 x t
  rw [this]
  exact incl12.hasFDerivAt.add_const _

lemma hasDerivAt_lift_right (x : Sp 2) (t : ℝ) :
    HasDerivAt (fun t => lift x t) e3 t := by
  have : (fun t => lift x t) = fun t => incl12 x + t • e3 := funext fun t => lift_eq_incl12 x t
  rw [this]
  simpa using ((hasDerivAt_id t).smul_const e3).const_add (incl12 x)

/-- `∫ ∂₃Ψ(x, t) dt = 0` pour `Ψ` à support compact. -/
lemma integral_deriv_vert_eq_zero {Ψ : Sp 3 → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΨc : HasCompactSupport Ψ) (x : Sp 2) :
    ∫ t, fderiv ℝ Ψ (lift x t) e3 = 0 := by
  have hd : ∀ t, HasDerivAt (fun t => Ψ (lift x t)) (fderiv ℝ Ψ (lift x t) e3) t := fun t =>
    ((hΨ.differentiable (by simp)) (lift x t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lift_right x t)
  have hc : HasCompactSupport fun t => Ψ (lift x t) := by
    refine HasCompactSupport.intro (K := (fun y : Sp 3 => y 2) '' tsupport Ψ)
      (hΨc.isCompact.image (continuous_apply 2)) fun t ht => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => ht ⟨_, h, lift_two x t⟩
  have hcont : Continuous fun t => fderiv ℝ Ψ (lift x t) e3 :=
    ((hΨ.continuous_fderiv (by simp)).comp (continuous_lift.comp
      (continuous_id.prodMk continuous_const))).clm_apply continuous_const
  have hc' : HasCompactSupport fun t => fderiv ℝ Ψ (lift x t) e3 := by
    refine HasCompactSupport.intro (K := (fun y : Sp 3 => y 2) '' tsupport Ψ)
      (hΨc.isCompact.image (continuous_apply 2)) fun t ht => ?_
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => ht ⟨_, h, lift_two x t⟩]; rfl
  have hcΨ : Continuous fun t => Ψ (lift x t) :=
    hΨ.continuous.comp (continuous_lift.comp (continuous_id.prodMk continuous_const))
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hcont.integrable_of_hasCompactSupport hc') (hcΨ.integrable_of_hasCompactSupport hc)

/-- **Gradient faible du prolongement constant.** -/
theorem hasWeakGrad_extHor {S : Set (Sp 2)} {w : Sp 2 → Tgt 3} {G : Sp 2 → Mat 3 2}
    (hw : IntegrableOn w S) (hG : IntegrableOn G S) (hweak : HasWeakGrad S w G) :
    HasWeakGrad (thin S) (fun y => w (hor y)) (fun y => (G (hor y)).comp proj12) := by
  intro Ψ hΨ hΨc hΨS d
  set I : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2)
  set h := proj12 d
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hfin : IsFiniteMeasure (volume.restrict I) := by infer_instance
  -- les tranches `Ψ_t = Ψ(·, t)` sont des fonctions test sur `Σ`
  have hslice : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ψ (lift x t)) ∧
      HasCompactSupport (fun x => Ψ (lift x t)) ∧ tsupport (fun x => Ψ (lift x t)) ⊆ S := by
    intro t
    have hcl : IsClosed {x : Sp 2 | lift x t ∈ tsupport Ψ} :=
      (isClosed_tsupport Ψ).preimage (continuous_lift.comp (continuous_const.prodMk continuous_id))
    have hsub : tsupport (fun x => Ψ (lift x t)) ⊆ {x : Sp 2 | lift x t ∈ tsupport Ψ} :=
      closure_minimal (fun x hx => subset_tsupport _ hx) hcl
    refine ⟨?_, ?_, ?_⟩
    · have : ContDiff ℝ (⊤ : ℕ∞) fun x : Sp 2 => incl12 x + t • e3 :=
        incl12.contDiff.add contDiff_const
      have e : (fun x => Ψ (lift x t)) = Ψ ∘ (fun x : Sp 2 => incl12 x + t • e3) :=
        funext fun x => by simp [lift_eq_incl12]
      rw [e]; exact hΨ.comp this
    · refine HasCompactSupport.of_support_subset_isCompact
        ((hΨc.isCompact.image continuous_hor)) fun x hx => ⟨lift x t, subset_tsupport _ hx,
          hor_lift x t⟩
    · exact hsub.trans fun x hx => by have := hΨS hx; simpa [thin] using this.1
  have hfd : ∀ x t, fderiv ℝ Ψ (lift x t) d =
      fderiv ℝ (fun x => Ψ (lift x t)) x h + d 2 * fderiv ℝ Ψ (lift x t) e3 := by
    intro x t
    have hh : HasFDerivAt (fun x => Ψ (lift x t)) ((fderiv ℝ Ψ (lift x t)).comp incl12) x :=
      (hΨd (lift x t)).hasFDerivAt.comp x (hasFDerivAt_lift_left x t)
    rw [hh.fderiv]
    conv_lhs => rw [decomp_e3 d]
    simp [h, map_add, map_smul]
  -- intégrabilité sur le produit
  have hcoef : ∀ (c : Sp 3 → ℝ), Continuous c → (∀ y ∉ thin S, c y = 0) → (∃ C, ∀ y, ‖c y‖ ≤ C) →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sp 2 → E), IntegrableOn f S →
        Integrable (fun z : ℝ × Sp 2 => c (lift z.2 z.1) • f z.2) (volume.prod volume) := by
    intro c hc hc0 ⟨C, hC⟩ E _ _ f hf
    refine integrable_smul_of_integrableOn (U := I ×ˢ S) ?_
      (hc.comp continuous_lift).aestronglyMeasurable (fun z => hC _) fun z hz => hc0 _ fun h' => by
        simp only [thin, mem_ofPred_eq, hor_lift, lift_two] at h'
        exact hz ⟨h'.2, h'.1⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hf.comp_snd _
  have hΨ0 : ∀ y ∉ thin S, Ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h' =>
    hy (hΨS h')
  have hdΨ0 : ∀ v : Sp 3, ∀ y ∉ thin S, fderiv ℝ Ψ y v = 0 := fun v y hy => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h' => hy (hΨS h')]; rfl
  have hbd : ∀ v : Sp 3, ∃ C, ∀ y, ‖fderiv ℝ Ψ y v‖ ≤ C := fun v =>
    exists_bound_fderiv_apply hΨ hΨc v
  have hcd : ∀ v : Sp 3, Continuous fun y => fderiv ℝ Ψ y v := fun v =>
    continuous_fderiv_apply hΨ v
  have hGh : IntegrableOn (fun x => G x h) S :=
    (ContinuousLinearMap.apply ℝ (Tgt 3) h).integrable_comp hG
  have i1 := hcoef _ (hcd d) (hdΨ0 d) (hbd d) w hw
  have i3 := hcoef _ hΨ.continuous hΨ0 (hΨ.continuous.bounded_above_of_compact_support hΨc)
    (fun x => G x h) hGh
  have i4 := hcoef _ (hcd e3) (hdΨ0 e3) (hbd e3) w hw
  -- changement de variables
  have hcv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sp 3 → E),
      ∫ y, f y = ∫ z : ℝ × Sp 2, f (lift z.2 z.1) ∂(volume.prod volume) := by
    intro E _ _ f
    rw [← Measure.volume_eq_prod, ← measurePreserving_splitE_symm.integral_comp
      splitE.symm.measurableEmbedding f]
    simp only [splitE_symm_apply]
  rw [hcv, hcv]
  simp only [hor_lift, ContinuousLinearMap.comp_apply]
  rw [integral_prod _ i1, integral_prod _ i3]
  -- décomposition horizontale/verticale
  have hsplit : ∀ t, ∫ x, fderiv ℝ Ψ (lift x t) d • w x =
      (∫ x, fderiv ℝ (fun x => Ψ (lift x t)) x h • w x) +
        d 2 • ∫ x, fderiv ℝ Ψ (lift x t) e3 • w x := by
    intro t
    have hA : Integrable (fun x => fderiv ℝ Ψ (lift x t) e3 • w x) volume := by
      refine integrable_smul_of_integrableOn hw ((hcd e3).comp (continuous_lift.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (fun x => (hbd e3).choose_spec _) fun x hx => hdΨ0 e3 _ fun h' => hx (by
          simpa using h'.1)
    have hB : Integrable (fun x => fderiv ℝ (fun x => Ψ (lift x t)) x h • w x) volume := by
      obtain ⟨hs1, hs2, hs3⟩ := hslice t
      refine integrable_smul_of_integrableOn hw (continuous_fderiv_apply hs1 h).aestronglyMeasurable
        (exists_bound_fderiv_apply hs1 hs2 h).choose_spec fun x hx => ?_
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h' => hx (hs3 h')]; rfl
    simp_rw [hfd, add_smul, mul_smul]
    rw [integral_add hB (g := fun x => d 2 • (fderiv ℝ Ψ (lift x t) e3 • w x)) (hA.smul (d 2)),
      integral_smul]
  simp_rw [hsplit]
  have hvert : ∫ t, d 2 • ∫ x, fderiv ℝ Ψ (lift x t) e3 • w x = 0 := by
    rw [integral_smul]
    have := integral_integral_swap (f := fun t x => fderiv ℝ Ψ (lift x t) e3 • w x) i4
    rw [this]
    simp_rw [integral_smul_const, integral_deriv_vert_eq_zero hΨ hΨc, zero_smul, integral_zero,
      smul_zero]
  have hhor : ∀ t, ∫ x, fderiv ℝ (fun x => Ψ (lift x t)) x h • w x =
      -∫ x, Ψ (lift x t) • G x h := fun t => by
    obtain ⟨hs1, hs2, hs3⟩ := hslice t
    exact hweak _ hs1 hs2 hs3 h
  have hint1 : Integrable (fun t => ∫ x, fderiv ℝ (fun x => Ψ (lift x t)) x h • w x) := by
    simp_rw [hhor]
    exact i3.integral_prod_left.neg
  have hint2 : Integrable (fun t => d 2 • ∫ x, fderiv ℝ Ψ (lift x t) e3 • w x) :=
    i4.integral_prod_left.smul (d 2)
  rw [integral_add hint1 hint2, hvert, add_zero]
  simp_rw [hhor]
  rw [integral_neg]

/-! ### Hypothèses du §3.2 -/

/-- **`Cst1prime`** : `W(F) = +∞ ⇔ det F = 0`. -/
def DetNe (W : M33 → ℝ≥0∞) : Prop := ∀ F, W F = ⊤ ↔ det33 F = 0

/-- **`Hyp1Example:m=N`** : pour tout `δ > 0` il existe `c_δ` tel que
`|det F| ≥ δ ⇒ W(F) ≤ c_δ (1 + |F|ᵖ)`. -/
def GrowthDetNe (p : ℝ) (W : M33 → ℝ≥0∞) : Prop :=
  ∀ δ > 0, ∃ c > 0, ∀ F, δ ≤ |det33 F| → W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p))

/-- **`AdditionalCond`** : `W(ξ | ζ) = W(ξ | -ζ)`. -/
def SymmW (W : M33 → ℝ≥0∞) : Prop := ∀ ξ ζ, W (aug ξ ζ) = W (aug ξ (-ζ))

lemma GrowthDetNe.growthDetPos {p : ℝ} {W : M33 → ℝ≥0∞} (h : GrowthDetNe p W) :
    GrowthDetPos p W := fun δ hδ => by
  obtain ⟨c, hc, hcW⟩ := h δ hδ
  exact ⟨c, hc, fun F hF => hcW F (hF.trans (le_abs_self _))⟩

/-! ### Fonctions sur `Σ₁` obtenues par composition avec `hor` -/

lemma ae_comp_hor {S : Set (Sp 2)} (hSm : MeasurableSet S) {P : Sp 2 → Prop}
    (h : ∀ᵐ x ∂(volume.restrict S), P x) : ∀ᵐ y ∂(volume.restrict (thin S)), P (hor y) := by
  set N := toMeasurable (volume.restrict S) {x | ¬ P x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume.restrict S N = 0 := by rw [measure_toMeasurable]; exact h
  have h1 : ∫⁻ y in thin S, N.indicator 1 (hor y) = 0 := by
    rw [lintegral_thin_hor hSm _ (measurable_one.indicator hN), lintegral_indicator_one hN, hN0]
  rw [lintegral_eq_zero_iff (f := fun y => N.indicator (1 : Sp 2 → ℝ≥0∞) (hor y))
    ((measurable_one.indicator hN).comp measurable_hor)] at h1
  filter_upwards [h1] with y hy
  by_contra hP
  have : hor y ∈ N := subset_toMeasurable _ _ hP
  simp [indicator_of_mem this] at hy

lemma memLp_comp_hor {S : Set (Sp 2)} (hSm : MeasurableSet S) {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {p : ℝ} (hp0 : 0 < p)
    {f : Sp 2 → E} (hfm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict S)) :
    MemLp (fun y => f (hor y)) (ENNReal.ofReal p) (volume.restrict (thin S)) := by
  have hP0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  refine ⟨(hfm.comp measurable_hor).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hP0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hP0 ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp0.le] at this
  rwa [lintegral_thin_hor hSm (fun x => ‖f x‖ₑ ^ p) (hfm.enorm.pow_const p)]

lemma norm_comp_proj12_le (A : Mat 3 2) : ‖A.comp proj12‖ ≤ ‖proj12‖ * ‖A‖ := by
  rw [mul_comm]; exact A.opNorm_comp_le proj12

lemma measurable_comp_proj12 : Measurable fun A : Mat 3 2 => A.comp proj12 :=
  ((ContinuousLinearMap.compL ℝ (Sp 3) (Sp 2) (Tgt 3)).flip proj12).continuous.measurable

/-- Données (mesurables) du prolongement constant de `ψ ∈ W^{1,p}(Σ)`. -/
lemma exists_extHor {p : ℝ} (hp : 1 ≤ p) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (v : W1p 2 3 (ENNReal.ofReal p) S) :
    ∃ (w : Sp 2 → Tgt 3) (G : Sp 2 → Mat 3 2), Measurable w ∧ Measurable G ∧
      w =ᵐ[volume.restrict S] v.toFun ∧ G =ᵐ[volume.restrict S] v.grad ∧
      MemLp (fun y => w (hor y)) (ENNReal.ofReal p) (volume.restrict (thin S)) ∧
      MemLp (fun y => (G (hor y)).comp proj12) (ENNReal.ofReal p) (volume.restrict (thin S)) ∧
      HasWeakGrad (thin S) (fun y => w (hor y)) (fun y => (G (hor y)).comp proj12) := by
  have hp0 : 0 < p := by linarith
  have hSm := hSo.measurableSet
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨w, G, hwm, hGm, hwv, hGv, hwL, hGL, hweak, -⟩ := exists_measurable_rep hSm v
  refine ⟨w, G, hwm, hGm, hwv, hGv, memLp_comp_hor hSm hp0 hwm (hwL.restrict S), ?_, ?_⟩
  · exact (memLp_comp_hor hSm hp0 hGm (hGL.restrict S)).of_le_mul
      (measurable_comp_proj12.comp (hGm.comp measurable_hor)).aestronglyMeasurable
      (Eventually.of_forall fun y => norm_comp_proj12_le _)
  · exact hasWeakGrad_extHor ((hwL.restrict S).integrable hP1) ((hGL.restrict S).integrable hP1)
      hweak

/-! ### La suite de recouvrement `φ̂_ε = ψ + ε x₃ φ` -/

lemma isBounded_thin {S : Set (Sp 2)} (hSb : Bornology.IsBounded S) :
    Bornology.IsBounded (thin S) := by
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

lemma scaleGrad_add (ε : ℝ) (X Y : M33) : scaleGrad ε (X + Y) = scaleGrad ε X + scaleGrad ε Y := by
  simp only [scaleGrad, ContinuousLinearMap.add_comp]

lemma aug_add (A B : M32) (ζ ζ' : V3) : aug A ζ + aug B ζ' = aug (A + B) (ζ + ζ') := by
  ext1 y; simp [aug_apply, smul_add]; abel

lemma scaleGrad_comp_proj12 (ε : ℝ) (A : Mat 3 2) : scaleGrad ε (A.comp proj12) = aug A 0 := by
  ext1 y
  have h12 : proj12 (diagScale ε y) = proj12 y := by
    funext i; fin_cases i <;> simp [proj12, diagScale]
  simp only [scaleGrad, ContinuousLinearMap.comp_apply, h12, aug_apply, smul_zero, add_zero]
  rfl


/-- **Convergence des énergies de recouvrement**, cas `det ≠ 0` : `A` seulement mesurable et
bornée, `|det(A | φ)| ≥ a > 0` p.p. sur `Σ`. -/
theorem tendsto_recovery_energy_ne {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hgrowth : GrowthDetNe p W) {S : Set (Sp 2)} (hSm : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {A : Sp 2 → M32} (hAm : Measurable A) {MA : ℝ}
    (hMA : ∀ x, ‖A x‖ ≤ MA) {B : Sp 2 → M32} (hB : Continuous B) {φ : Sp 2 → V3}
    (hφ : Continuous φ) {a : ℝ} (ha : 0 < a)
    (hdet : ∀ᵐ x ∂(volume.restrict S), a ≤ |det33 (aug (A x) (φ x))|) :
    Tendsto (fun ε : ℝ => ∫⁻ y in thin S, W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))))
      (𝓝[>] 0) (𝓝 (∫⁻ x in S, W (aug (A x) (φ x)))) := by
  -- perturbation uniforme du déterminant
  set K : Set (M32 × (Sp 2 × ℝ)) :=
    Metric.closedBall (0 : M32) MA ×ˢ (closure S ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod (hSb.isCompact_closure.prod isCompact_Icc)
  set g : ℝ → M32 × (Sp 2 × ℝ) → ℝ := fun ε z =>
    det33 (aug (z.1 + (ε * z.2.2) • B z.2.1) (φ z.2.1)) - det33 (aug z.1 (φ z.2.1))
  have hgc : Continuous fun q : ℝ × (M32 × (Sp 2 × ℝ)) => g q.1 q.2 := by
    have h1 : Continuous fun q : ℝ × (M32 × (Sp 2 × ℝ)) =>
        (q.2.1 + (q.1 * q.2.2.2) • B q.2.2.1, φ q.2.2.1) := by
      refine Continuous.prodMk ?_ (hφ.comp (by fun_prop))
      exact (by fun_prop : Continuous fun q : ℝ × (M32 × (Sp 2 × ℝ)) => q.2.1).add
        ((by fun_prop : Continuous fun q : ℝ × (M32 × (Sp 2 × ℝ)) => q.1 * q.2.2.2).smul
          (hB.comp (by fun_prop)))
    have h2 : Continuous fun q : ℝ × (M32 × (Sp 2 × ℝ)) => (q.2.1, φ q.2.2.1) :=
      (by fun_prop : Continuous fun q : ℝ × (M32 × (Sp 2 × ℝ)) => q.2.1).prodMk
        (hφ.comp (by fun_prop))
    exact (continuous_det_aug.comp h1).sub (continuous_det_aug.comp h2)
  have hg_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, |g ε z| < a / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have h0 : |g 0 z| < a / 2 := by simp [g]; linarith
    exact ((continuous_abs.comp hgc).continuousAt (x := ((0 : ℝ), z))).eventually
      (gt_mem_nhds h0)
  obtain ⟨MB, hMB⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨Mφ, hMφ⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  set M : ℝ := |MA| + |MB| + |Mφ|
  obtain ⟨c, hc, hcW⟩ := hgrowth (a / 2) (half_pos ha)
  set bound : ℝ≥0∞ := ENNReal.ofReal (c * (1 + M ^ p))
  have hgood : ∀ᵐ y ∂(volume.restrict (thin S)), a ≤ |det33 (aug (A (hor y)) (φ (hor y)))| :=
    ae_comp_hor hSm hdet
  have hbound_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂(volume.restrict (thin S)),
      W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))) ≤ bound := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ 1 := by
      have : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 one_pos
      filter_upwards [this] with ε hε
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hε
    filter_upwards [nhdsWithin_le_nhds (hg_ev.and h1)] with ε ⟨hε, hε1⟩
    filter_upwards [hgood, ae_restrict_mem (measurableSet_thin hSm)] with y hy hyT
    have hz : (A (hor y), (hor y, y 2)) ∈ K :=
      ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hMA _), subset_closure hyT.1,
        Ioo_subset_Icc_self hyT.2⟩
    have hgz := hε _ hz
    have hdet' : a / 2 ≤ |det33 (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y)))| := by
      have := abs_sub_abs_le_abs_sub (det33 (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))))
        (det33 (aug (A (hor y)) (φ (hor y))))
      have hgz' : |det33 (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))) -
          det33 (aug (A (hor y)) (φ (hor y)))| < a / 2 := hgz
      have := abs_sub_lt_iff.1 hgz'
      rw [le_abs]
      rcases le_abs'.1 hy with h | h
      · right; linarith
      · left; linarith
    refine (hcW _ hdet').trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc.le
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp
    have ht : |y 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hyT.2.1], hyT.2.2.le⟩
    have hεt : |ε * y 2| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg (y 2)]
    have hx := subset_closure hyT.1
    calc ‖aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))‖
        ≤ ‖A (hor y) + (ε * y 2) • B (hor y)‖ + ‖φ (hor y)‖ := norm_aug_le _ _
      _ ≤ ‖A (hor y)‖ + |ε * y 2| * ‖B (hor y)‖ + ‖φ (hor y)‖ := by
          gcongr
          calc ‖A (hor y) + (ε * y 2) • B (hor y)‖ ≤ ‖A (hor y)‖ + ‖(ε * y 2) • B (hor y)‖ :=
                norm_add_le _ _
            _ = ‖A (hor y)‖ + |ε * y 2| * ‖B (hor y)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |MA| + 1 * |MB| + |Mφ| := by
          gcongr
          · exact (hMA _).trans (le_abs_self _)
          · exact (hMB _ hx).trans (le_abs_self _)
          · exact (hMφ _ hx).trans (le_abs_self _)
      _ = M := by ring
  have hmeas : ∀ ε : ℝ, Measurable fun y : Sp 3 =>
      W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))) := fun ε => by
    have h1 : Measurable fun y : Sp 3 => A (hor y) + (ε * y 2) • B (hor y) :=
      (hAm.comp measurable_hor).add ((measurable_const.mul (measurable_pi_apply 2)).smul
        (hB.measurable.comp measurable_hor))
    exact hW.measurable.comp (continuous_aug.measurable.comp
      (h1.prodMk (hφ.measurable.comp measurable_hor)))
  have hlim : ∀ y : Sp 3, Tendsto (fun ε : ℝ =>
      W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y)))) (𝓝[>] 0)
      (𝓝 (W (aug (A (hor y)) (φ (hor y))))) := by
    intro y
    have hcont : Continuous fun ε : ℝ => W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))) :=
      hW.comp (continuous_aug.comp (((continuous_const.add ((continuous_id.mul continuous_const).smul
        continuous_const))).prodMk continuous_const))
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hfin : ∫⁻ _ in thin S, bound ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_thin_lt_top hSm hSb).ne
  have hT := tendsto_lintegral_filter_of_dominated_convergence (fun _ => bound)
    (Eventually.of_forall hmeas) hbound_ev hfin (Eventually.of_forall hlim)
  have hlimval : ∫⁻ y in thin S, W (aug (A (hor y)) (φ (hor y))) =
      ∫⁻ x in S, W (aug (A x) (φ x)) :=
    lintegral_thin_hor hSm (fun x => W (aug (A x) (φ x)))
      (hW.measurable.comp (continuous_aug.measurable.comp (hAm.prodMk hφ.measurable)))
  rwa [hlimval] at hT

/-- **Borne `limsup` générale** : pour `ψ ∈ W^{1,p}(Σ;ℝ³)` de gradient `F` (borné, mesurable),
`φ ∈ C¹_c` et `|det(F | φ)| ≥ a > 0` p.p. sur `Σ`, `limsup_{ε→0⁺} 𝓘_ε(ψ) ≤ ∫_Σ W(F | φ)`. -/
theorem limsup_energyRed_le_of_ne {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hgrowth : GrowthDetNe p W) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (v : W1p 2 3 (ENNReal.ofReal p) S)
    {F : Sp 2 → M32} (hFm : Measurable F) (hF : v.grad =ᵐ[volume.restrict S] F) {MF : ℝ}
    (hMF : ∀ x, ‖F x‖ ≤ MF) {φ : Sp 2 → Tgt 3} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {a : ℝ} (ha : 0 < a) (hdet : ∀ᵐ x ∂(volume.restrict S), a ≤ |det33 (aug (F x) (φ x))|) :
    limsup (fun ε => energyRed W ε v) (𝓝[>] 0) ≤ ∫⁻ x in S, W (aug (F x) (φ x)) := by
  have hp0 : 0 < p := by linarith
  have hSm := hSo.measurableSet
  have hTm := measurableSet_thin hSm
  obtain ⟨w, G, hwm, hGm, hwv, hGv, hwL, hGL, hweak⟩ := exists_extHor hp hSo hSb v
  obtain ⟨K₂, hφL⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set B : Sp 2 → M32 := fderiv ℝ φ
  have hB : Continuous B := hφ.continuous_fderiv (by simp)
  obtain ⟨MB, hMB⟩ := hB.bounded_above_of_compact_support (hφc.fderiv (𝕜 := ℝ))
  set U : W1p 3 3 (ENNReal.ofReal p) (thin S) := ⟨_, _, hwL, hGL, hweak⟩
  -- énergie de la suite de recouvrement
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), energyRed W ε v ≤
      ∫⁻ y in thin S, W (aug (F (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨K, hK⟩ := lipschitzWith_recU ε (LipschitzWith.const (0 : Tgt 3)) hφL hMφ
    set û := U.addLip (isOpen_thin hSo) (isBounded_thin hSb) (recU ε (fun _ => 0) φ) hK
    have havg : ∀ᵐ x ∂(volume.restrict S), avg û.toFun x = v.toFun x := by
      filter_upwards [hwv] with x hx
      have h0 := avg_recU ε (fun _ => 0) φ x
      have hi : IntegrableOn (fun t => recU ε (fun _ => 0) φ (lift x t)) (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
        (hK.continuous.comp (continuous_lift.comp (continuous_id.prodMk continuous_const))
          ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hc : IntegrableOn (fun _ : ℝ => w x) (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
        integrableOn_const measure_Ioo_lt_top.ne
      simp only [avg, û, W1p.addLip, U, Pi.add_apply, hor_lift] at h0 ⊢
      rw [integral_add hc hi, h0, setIntegral_const, volume_real_Ioo_half, one_smul, add_zero, hx]
    refine (iInf₂_le û havg).trans (le_of_eq ?_)
    have hGF : ∀ᵐ y ∂(volume.restrict (thin S)), G (hor y) = F (hor y) :=
      ae_comp_hor hSm (hGv.trans hF)
    refine lintegral_congr_ae ?_
    filter_upwards [hGF, ae_restrict_mem hTm] with y hy hyT
    have hy2 : |y 2| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hyT.2.1, hyT.2.2]
    simp only [û, U, W1p.addLip, Pi.add_apply]
    rw [scaleGrad_add, scaleGrad_comp_proj12,
      scaleGrad_fderiv_recU (ne_of_gt hε) (differentiable_const _) hφd hy2, aug_add, hy]
    simp [B]
  -- convergence (`CoNdItioN(c3)` et `finalequality`)
  have hT := tendsto_recovery_energy_ne hp0.le hW hgrowth hSm hSb hFm hMF hB hφ.continuous ha hdet
  calc limsup (fun ε => energyRed W ε v) (𝓝[>] 0)
      ≤ limsup (fun ε : ℝ => ∫⁻ y in thin S, W (aug (F (hor y) + (ε * y 2) • B (hor y))
          (φ (hor y)))) (𝓝[>] 0) := limsup_le_limsup hle
    _ = ∫⁻ x in S, W (aug (F x) (φ x)) := hT.limsup_eq

end Sec3

end Det3D2D
