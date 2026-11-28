/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Proposition `det>0Prop1`** : `Γ-liminf_{ε→0} 𝓘_ε ≥ Ī` (`Ibar_le_GammaLiminf`).

Preuve (celle de l'article) : soit `ψ_ε → ψ` et `φ̂_ε` avec `π(φ̂_ε) = ψ_ε` et `I_ε(φ̂_ε)` presque
optimal. La coercivité donne `‖∂₃φ̂_ε‖ᵖ ≤ C εᵖ`, d'où par Poincaré–Wirtinger `φ̂_ε → ψ` dans
`Lᵖ(Σ₁)` ; quitte à extraire, les tranches `φ_ε^{x₃} = φ̂_ε(·, x₃)` convergent vers `ψ` dans
`Lᵖ(Σ)` pour presque tout `x₃`. Comme `W(ξ | ζ) ≥ W₀(ξ)`, le lemme de Fatou et la semi-continuité
de `Ī` concluent.
-/
import Det3D2D.Section3.Poincare3
import Det3D2D.Section3.Theorem37
import Det3D2D.Weak.Bridge

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Le gradient remis à l'échelle -/

lemma diagScale_eq (ε : ℝ) (y : Sp 3) : diagScale ε y = incl12 (proj12 y) + (ε⁻¹ * y 2) • e3 := by
  funext i
  fin_cases i <;> simp [diagScale, incl12, proj12, e3, mul_comm]

/-- `∇_ε φ̂ = (∇ₓφ̂ | ε⁻¹ ∂₃φ̂)`. -/
lemma scaleGrad_eq_aug (ε : ℝ) (G : M33) :
    scaleGrad ε G = aug (G.comp incl12) (ε⁻¹ • G e3) := by
  ext1 y
  rw [scaleGrad, ContinuousLinearMap.comp_apply, diagScale_eq, map_add, map_smul, aug_apply]
  simp only [ContinuousLinearMap.comp_apply, smul_smul]
  rw [mul_comm]; rfl

lemma W0_le_W_scaleGrad (W : M33 → ℝ≥0∞) (ε : ℝ) (G : M33) :
    W0 W (G.comp incl12) ≤ W (scaleGrad ε G) := by
  rw [scaleGrad_eq_aug]
  exact iInf_le _ _

lemma norm_e3 : ‖e3‖ = 1 := by
  rw [e3, Pi.norm_single, norm_one]

lemma norm_smul_e3_le (ε : ℝ) (G : M33) : ‖ε⁻¹ • G e3‖ ≤ ‖scaleGrad ε G‖ := by
  have h : scaleGrad ε G e3 = ε⁻¹ • G e3 := by
    rw [scaleGrad_eq_aug, aug_apply]
    simp [e3, proj12_single2]
  calc ‖ε⁻¹ • G e3‖ = ‖scaleGrad ε G e3‖ := by rw [h]
    _ ≤ ‖scaleGrad ε G‖ * ‖e3‖ := (scaleGrad ε G).le_opNorm _
    _ = ‖scaleGrad ε G‖ := by rw [norm_e3, mul_one]

/-- **Coercivité** : `∫_{Σ₁} |∂₃φ̂|ᵖ ≤ εᵖ I_ε(φ̂) / C`. -/
lemma lintegral_e3_le {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ W F) {ε : ℝ} (hε : 0 < ε) {A : Set (Sp 3)}
    (G : Sp 3 → M33) :
    ∫⁻ y in A, ‖G y e3‖ₑ ^ p ≤
      ‖ε‖ₑ ^ p * ((∫⁻ y in A, W (scaleGrad ε (G y))) / ENNReal.ofReal C) := by
  have hpt : ∀ y, ‖G y e3‖ₑ ^ p = ‖ε‖ₑ ^ p * ‖ε⁻¹ • G y e3‖ₑ ^ p := fun y => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← enorm_smul, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul]
  have hW : ∀ y, ENNReal.ofReal C * ‖ε⁻¹ • G y e3‖ₑ ^ p ≤ W (scaleGrad ε (G y)) := fun y => by
    refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_smul_e3_le ε (G y)) hp0.le) hC.le)).trans
        (hcoer _))
    rw [ENNReal.ofReal_mul hC.le, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) hp0.le]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)]
  gcongr
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hC)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hW

/-! ### Représentants mesurables -/

lemma hasWeakGrad_congr_grad {N m : ℕ} {U : Set (Sp N)} (hU : MeasurableSet U)
    {f : Sp N → Tgt m} {g g' : Sp N → Mat m N} (h : HasWeakGrad U f g)
    (hg : g =ᵐ[volume.restrict U] g') : HasWeakGrad U f g' := by
  intro ψ hψ hcs hsupp v
  rw [h ψ hψ hcs hsupp v]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hU).1 hg] with y hy
  by_cases hyU : y ∈ U
  · rw [hy hyU]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hyU (hsupp h)]
    simp

/-- Un élément de `W^{1,p}(Ω)` a des représentants mesurables, nuls hors de `Ω`. -/
lemma exists_measurable_rep {N m : ℕ} {P : ℝ≥0∞} {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω)
    (u : W1p N m P Ω) :
    ∃ (w : Sp N → Tgt m) (G : Sp N → Mat m N), Measurable w ∧ Measurable G ∧
      w =ᵐ[volume.restrict Ω] u.toFun ∧ G =ᵐ[volume.restrict Ω] u.grad ∧
      MemLp w P volume ∧ MemLp G P volume ∧ HasWeakGrad Ω w G ∧ (∀ y ∉ Ω, G y = 0) := by
  set w0 := u.memLp.aestronglyMeasurable.mk u.toFun
  set G0 := u.memLp_grad.aestronglyMeasurable.mk u.grad
  have hw0 : u.toFun =ᵐ[volume.restrict Ω] w0 := u.memLp.aestronglyMeasurable.ae_eq_mk
  have hG0 : u.grad =ᵐ[volume.restrict Ω] G0 := u.memLp_grad.aestronglyMeasurable.ae_eq_mk
  have hwi : Ω.indicator w0 =ᵐ[volume.restrict Ω] w0 := by
    filter_upwards [ae_restrict_mem hΩ] with y hy using indicator_of_mem hy _
  have hGi : Ω.indicator G0 =ᵐ[volume.restrict Ω] G0 := by
    filter_upwards [ae_restrict_mem hΩ] with y hy using indicator_of_mem hy _
  refine ⟨Ω.indicator w0, Ω.indicator G0,
    (u.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hΩ,
    (u.memLp_grad.aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hΩ,
    hwi.trans hw0.symm, hGi.trans hG0.symm, ?_, ?_, ?_, fun y hy => indicator_of_notMem hy _⟩
  · exact (memLp_indicator_iff_restrict (f := w0) (μ := volume) (p := P) hΩ).2
      (u.memLp.ae_eq hw0)
  · exact (memLp_indicator_iff_restrict (f := G0) (μ := volume) (p := P) hΩ).2
      (u.memLp_grad.ae_eq hG0)
  · exact hasWeakGrad_congr_grad hΩ (Weak.hasWeakGrad_congr_ae hΩ u.weak (hw0.trans hwi.symm))
      (hG0.trans hGi.symm)

/-! ### Tranches dans `Lᵖ` -/

/-- Fubini sur la plaque, ordre `∫_{x₃} ∫_x`. -/
lemma lintegral_thin' {S : Set (Sp 2)} (hS : MeasurableSet S) (G : Sp 2 → ℝ → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ y in thin S, G (hor y) (y 2) =
      ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2), ∫⁻ x in S, G x t := by
  rw [lintegral_thin hS G hG]
  exact lintegral_lintegral_swap hG.aemeasurable

lemma ae_memLp_slice {S : Set (Sp 2)} (hS : MeasurableSet S) {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℝ} (hp0 : 0 < p) {w : Sp 3 → E} (hwm : Measurable w)
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict (thin S))) :
    ∀ᵐ t ∂(volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))),
      MemLp (fun x => w (lift x t)) (ENNReal.ofReal p) (volume.restrict S) := by
  have hP0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hP0 ENNReal.ofReal_ne_top
    hw.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp0.le] at hfin
  have hm : Measurable (Function.uncurry fun x t => ‖w (lift x t)‖ₑ ^ p) :=
    ((hwm.comp (continuous_lift.comp continuous_swap).measurable).enorm).pow_const p
  have heq := lintegral_thin' hS (fun x t => ‖w (lift x t)‖ₑ ^ p) hm
  simp only [lift_hor] at heq
  rw [heq] at hfin
  have hmt : Measurable fun t => ∫⁻ x in S, ‖w (lift x t)‖ₑ ^ p :=
    (hm.comp measurable_swap).lintegral_prod_right'
  filter_upwards [ae_lt_top hmt hfin.ne] with t ht
  refine ⟨(hwm.comp (continuous_lift.comp (continuous_const.prodMk
    continuous_id)).measurable).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hP0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  exact ht

/-! ### Lemmes auxiliaires -/

lemma measurable_avg {w : Sp 3 → Tgt 3} (hwm : Measurable w) : Measurable (avg w) := by
  have : StronglyMeasurable fun q : Sp 2 × ℝ => w (lift q.1 q.2) :=
    (hwm.comp (continuous_lift.comp continuous_swap).measurable).stronglyMeasurable
  exact (this.integral_prod_right' (ν := volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)))).measurable

lemma measurePreserving_lift :
    MeasurePreserving (fun q : Sp 2 × ℝ => lift q.1 q.2) volume volume := by
  have h : MeasurePreserving (splitE.symm ∘ Prod.swap) (volume : Measure (Sp 2 × ℝ)) volume :=
    measurePreserving_splitE_symm.comp (Measure.measurePreserving_swap
      (μ := (volume : Measure (Sp 2))) (ν := (volume : Measure ℝ)))
  have e : (splitE.symm ∘ Prod.swap) = fun q : Sp 2 × ℝ => lift q.1 q.2 := by
    funext q; simp [splitE_symm_apply]
  rwa [e] at h

/-- Deux fonctions égales p.p. sur `Σ₁` ont même moyenne p.p. sur `Σ`. -/
lemma avg_congr_ae {S : Set (Sp 2)} (hSm : MeasurableSet S) {f f' : Sp 3 → Tgt 3}
    (h : f =ᵐ[volume.restrict (thin S)] f') : avg f =ᵐ[volume.restrict S] avg f' := by
  have hpre : (fun q : Sp 2 × ℝ => lift q.1 q.2) ⁻¹' thin S = S ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext q; simp [thin, mem_prod]
  have h1 := (measurePreserving_lift.restrict_preimage (measurableSet_thin hSm)).quasiMeasurePreserving.ae h
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  exact integral_congr_ae hx

lemma lintegral_rpow_eq_eLpNorm_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ} (hp0 : 0 < p) (f : α → E) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one]

lemma tendsto_eLpNorm_of_tendsto_lintegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} (hp0 : 0 < p) {f : ℕ → α → E}
    (h : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, lintegral_rpow_eq_eLpNorm_rpow hp0, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Une suite de fonctions positives d'intégrales tendant vers `0` a une sous-suite qui tend
vers `0` presque partout. -/
lemma exists_subseq_ae_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D : ℕ → α → ℝ≥0∞} (hDm : ∀ n, Measurable (D n))
    (h : Tendsto (fun n => ∫⁻ x, D n x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, ∀ᵐ x ∂μ, Tendsto (fun k => D (φ k) x) atTop (𝓝 0) := by
  have hk : ∀ k : ℕ, ∃ n, ∫⁻ x, D n x ∂μ ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k =>
    (h.eventually (ge_mem_nhds (ENNReal.pow_pos (by norm_num) k))).exists
  choose φ hφ using hk
  refine ⟨φ, ?_⟩
  have hsum : ∫⁻ x, ∑' k, D (φ k) x ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun k => (hDm (φ k)).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hφ)
    rw [ENNReal.tsum_geometric]
    norm_num
  filter_upwards [ae_lt_top (Measurable.tsum fun k => hDm (φ k)) hsum] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

/-! ### Cœur de la preuve : le long d'une suite -/

lemma measurable_comp_incl12 : Measurable fun F : M33 => F.comp incl12 :=
  ((ContinuousLinearMap.compL ℝ (Sp 2) (Sp 3) (Tgt 3)).flip incl12).continuous.measurable

lemma norm_comp_incl12_le (F : M33) : ‖F.comp incl12‖ ≤ ‖incl12‖ * ‖F‖ := by
  rw [mul_comm]; exact F.opNorm_comp_le incl12

/-- **Γ-liminf le long d'une suite.** Si `εₙ → 0⁺`, `ψₙ → ψ`, `π(φ̂ₙ) = ψₙ` et
`I_{εₙ}(φ̂ₙ) ≤ B < ∞`, alors `Ī(ψ) ≤ B`. -/
theorem Ibar_le_of_seq {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hcoer : IsCoercive3 p W) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (u : W1p 2 3 (ENNReal.ofReal p) S) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (ψ : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (hψ : Tendsto ψ atTop (𝓝 u)) (û : ℕ → W1p 3 3 (ENNReal.ofReal p) (thin S))
    (havg : ∀ n, ∀ᵐ x ∂(volume.restrict S), avg (û n).toFun x = (ψ n).toFun x)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hE : ∀ n, energy3 W (ε n) (û n) ≤ B) : Ibar W u ≤ B := by
  have hp0 : 0 < p := by linarith
  set I : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2) with hIdef
  have hSm : MeasurableSet S := hSo.measurableSet
  have hTm : MeasurableSet (thin S) := measurableSet_thin hSm
  have : IsFiniteMeasure (volume.restrict (thin S)) :=
    isFiniteMeasure_restrict.2 (volume_thin_lt_top hSm hSb).ne
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  obtain ⟨C, hC, hcW⟩ := hcoer
  -- représentants mesurables
  have hrep := fun n => exists_measurable_rep hTm (û n)
  choose w G hwm hGm hwu hGu hwL hGL hweak hG0 using hrep
  obtain ⟨um, humm, humu⟩ : ∃ um : Sp 2 → Tgt 3, Measurable um ∧ um =ᵐ[volume.restrict S] u.toFun :=
    ⟨_, u.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      u.memLp.aestronglyMeasurable.ae_eq_mk.symm⟩
  have hwI : ∀ n, IntegrableOn (w n) (thin S) := fun n =>
    ((hwL n).restrict (thin S)).integrable hP1
  have hGI : ∀ n, IntegrableOn (G n) (thin S) := fun n =>
    ((hGL n).restrict (thin S)).integrable hP1
  -- énergie
  set E : ℕ → ℝ≥0∞ := fun n => ∫⁻ y in thin S, W (scaleGrad (ε n) (G n y))
  have hEB : ∀ n, E n ≤ B := fun n => by
    refine le_trans (le_of_eq ?_) (hE n)
    refine lintegral_congr_ae ?_
    filter_upwards [hGu n] with y hy
    rw [hy]
  -- (a) `∫ |∂₃φ̂ₙ|ᵖ → 0`
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ‖G n x e3‖ₑ ^ p
  have ha : Tendsto a atTop (𝓝 0) := by
    have hle : ∀ n, a n ≤ ‖ε n‖ₑ ^ p * (B / ENNReal.ofReal C) := fun n => by
      have hs : ∫⁻ x, ‖G n x e3‖ₑ ^ p = ∫⁻ x in thin S, ‖G n x e3‖ₑ ^ p := by
        refine (setLIntegral_eq_of_support_subset fun y hy => ?_).symm
        by_contra h'
        apply hy
        simp [hG0 n y h', ENNReal.zero_rpow_of_pos hp0]
      calc a n = ∫⁻ x in thin S, ‖G n x e3‖ₑ ^ p := hs
        _ ≤ ‖ε n‖ₑ ^ p * (E n / ENNReal.ofReal C) := lintegral_e3_le hp0 hC hcW (hε0 n) (G n)
        _ ≤ ‖ε n‖ₑ ^ p * (B / ENNReal.ofReal C) := by gcongr; exact hEB n
    have hlim : Tendsto (fun n => ‖ε n‖ₑ ^ p * (B / ENNReal.ofReal C)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ‖ε n‖ₑ) atTop (𝓝 0) := by
        have := (continuous_enorm.tendsto (0 : ℝ)).comp hε
        simpa [Function.comp_def] using this
      have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1
      rw [ENNReal.zero_rpow_of_pos hp0] at h2
      have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr (ENNReal.div_ne_top hB
        (ENNReal.ofReal_pos.2 hC).ne'))
      simpa using h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      hle
  -- (b) `∫_Σ |ψₙ - ψ|ᵖ → 0`
  set c : ℕ → ℝ≥0∞ := fun n => ∫⁻ x in S, ‖avg (w n) x - um x‖ₑ ^ p
  have hc : Tendsto c atTop (𝓝 0) := by
    have hd : Tendsto (fun n => edist (ψ n) u) atTop (𝓝 0) := tendsto_iff_edist_tendsto_0.1 hψ
    have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp hd
    rw [ENNReal.zero_rpow_of_pos hp0] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, W1p.edist_def, c]
    rw [← lintegral_rpow_eq_eLpNorm_rpow hp0]
    refine lintegral_congr_ae ?_
    filter_upwards [avg_congr_ae hSm (hwu n), havg n, humu] with x h1 h2 h3
    simp only [Pi.sub_apply, h1, h2, h3]
  -- (c) `∫_{Σ₁} |φ̂ₙ - ψ|ᵖ → 0`, par Poincaré–Wirtinger
  set D : ℕ → ℝ → ℝ≥0∞ := fun n t => ∫⁻ x in S, ‖w n (lift x t) - um x‖ₑ ^ p
  have hDm : ∀ n, Measurable (D n) := fun n => by
    have : Measurable fun q : ℝ × Sp 2 => ‖w n (lift q.2 q.1) - um q.2‖ₑ ^ p :=
      (((hwm n).comp continuous_lift.measurable).sub (humm.comp measurable_snd)).enorm.pow_const p
    exact this.lintegral_prod_right'
  have hD : Tendsto (fun n => ∫⁻ t in I, D n t) atTop (𝓝 0) := by
    have hle : ∀ n, ∫⁻ t in I, D n t ≤ 2 ^ (p - 1) * (2 * a n + c n) := fun n => by
      have hGm' : Measurable (Function.uncurry fun x t => ‖w n (lift x t) - um x‖ₑ ^ p) :=
        ((((hwm n).comp (continuous_lift.comp continuous_swap).measurable).sub
          (humm.comp measurable_fst)).enorm).pow_const p
      have e1 := lintegral_thin' hSm (fun x t => ‖w n (lift x t) - um x‖ₑ ^ p) hGm'
      simp only [lift_hor] at e1
      rw [← e1]
      have hm1 : Measurable fun y => ‖w n y - avg (w n) (hor y)‖ₑ ^ p :=
        (((hwm n).sub ((measurable_avg (hwm n)).comp measurable_hor)).enorm).pow_const p
      have hm2 : Measurable fun y => ‖avg (w n) (hor y) - um (hor y)‖ₑ ^ p :=
        ((((measurable_avg (hwm n)).comp measurable_hor).sub (humm.comp measurable_hor)).enorm
          ).pow_const p
      calc ∫⁻ y in thin S, ‖w n y - um (hor y)‖ₑ ^ p
          ≤ ∫⁻ y in thin S, 2 ^ (p - 1) * (‖w n y - avg (w n) (hor y)‖ₑ ^ p +
              ‖avg (w n) (hor y) - um (hor y)‖ₑ ^ p) := by
            refine lintegral_mono fun y => ?_
            calc ‖w n y - um (hor y)‖ₑ ^ p
                ≤ (‖w n y - avg (w n) (hor y)‖ₑ + ‖avg (w n) (hor y) - um (hor y)‖ₑ) ^ p := by
                  gcongr
                  rw [← sub_add_sub_cancel (w n y) (avg (w n) (hor y)) (um (hor y))]
                  exact enorm_add_le _ _
              _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
        _ = 2 ^ (p - 1) * ((∫⁻ y in thin S, ‖w n y - avg (w n) (hor y)‖ₑ ^ p) +
              ∫⁻ y in thin S, ‖avg (w n) (hor y) - um (hor y)‖ₑ ^ p) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
              (by norm_num)), lintegral_add_left hm1]
        _ ≤ 2 ^ (p - 1) * (2 * a n + c n) := by
            gcongr
            · exact lintegral_sub_avg_le hSo hp (hwm n) (hwL n) (hGL n) (hwI n) (hweak n)
            · exact le_of_eq (lintegral_thin_hor hSm (fun x => ‖avg (w n) x - um x‖ₑ ^ p)
                ((((measurable_avg (hwm n)).sub humm).enorm).pow_const p))
    have hlim : Tendsto (fun n => 2 ^ (p - 1) * (2 * a n + c n)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul (a := 2) ha
        (Or.inr ENNReal.ofNat_ne_top)).add hc)
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num) :
          (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      hle
  -- (d) extraction
  obtain ⟨φ, hφ⟩ := exists_subseq_ae_tendsto_zero (μ := volume.restrict I) hDm hD
  -- (e) les tranches sont dans `W^{1,p}(Σ)` pour presque tout `x₃`
  have hs1 : ∀ n, ∀ᵐ t ∂(volume.restrict I),
      MemLp (fun x => w n (lift x t)) (ENNReal.ofReal p) (volume.restrict S) := fun n =>
    ae_memLp_slice hSm hp0 (hwm n) ((hwL n).restrict _)
  have hs2 : ∀ n, ∀ᵐ t ∂(volume.restrict I),
      MemLp (fun x => (G n (lift x t)).comp incl12) (ENNReal.ofReal p) (volume.restrict S) :=
    fun n => by
      refine ae_memLp_slice (w := fun y => (G n y).comp incl12) hSm hp0
        (measurable_comp_incl12.comp (hGm n)) ?_
      exact ((hGL n).restrict _).of_le_mul
        (measurable_comp_incl12.comp (hGm n)).aestronglyMeasurable
        (Eventually.of_forall fun y => norm_comp_incl12_le _)
  have hs3 : ∀ n, ∀ᵐ t ∂(volume.restrict I),
      HasWeakGrad S (fun x => w n (lift x t)) (fun x => (G n (lift x t)).comp incl12) :=
    fun n => (ae_hasWeakGrad_slice hSo (hwI n) (hGI n) (hweak n)).mono fun t ht => ht.2.2
  -- (f) semi-continuité de `Ī` sur presque toute tranche
  set f : ℕ → ℝ → ℝ≥0∞ := fun n t => ∫⁻ x in S, W0 W ((G n (lift x t)).comp incl12)
  have hpt : ∀ᵐ t ∂(volume.restrict I), Ibar W u ≤ liminf (fun k => f (φ k) t) atTop := by
    filter_upwards [hφ, ae_all_iff.2 hs1, ae_all_iff.2 hs2, ae_all_iff.2 hs3]
      with t htD h1 h2 h3
    set σ : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun k =>
      ⟨fun x => w (φ k) (lift x t), fun x => (G (φ k) (lift x t)).comp incl12,
        h1 (φ k), h2 (φ k), h3 (φ k)⟩
    have hσ : Tendsto σ atTop (𝓝 u) := by
      rw [tendsto_iff_edist_tendsto_0]
      have := tendsto_eLpNorm_of_tendsto_lintegral (μ := volume.restrict S) hp0
        (f := fun k x => w (φ k) (lift x t) - um x) htD
      refine this.congr fun k => ?_
      rw [W1p.edist_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [humu] with x hx
      simp only [σ, Pi.sub_apply, hx]
    have hI0 : ∀ k, I0 W (σ k) = f (φ k) t := fun k => rfl
    calc Ibar W u = relaxOn univ (I0 W) u := rfl
      _ ≤ liminf (fun k => I0 W (σ k)) atTop := relaxOn_le (fun _ => mem_univ _) hσ
      _ = liminf (fun k => f (φ k) t) atTop := by simp_rw [hI0]
  -- (g) Fatou en `x₃`
  have hW0m : Measurable (W0 W) := (continuous_W0 hp0 hW ⟨C, hC, hcW⟩).measurable
  have hfm' : ∀ n, Measurable (Function.uncurry fun x t => W0 W ((G n (lift x t)).comp incl12)) :=
    fun n => hW0m.comp (measurable_comp_incl12.comp ((hGm n).comp
      (continuous_lift.comp continuous_swap).measurable))
  have hfm : ∀ n, Measurable (f n) := fun n => ((hfm' n).comp measurable_swap).lintegral_prod_right'
  have hint : ∀ n, ∫⁻ t in I, f n t ≤ B := fun n => by
    have e1 := lintegral_thin' hSm (fun x t => W0 W ((G n (lift x t)).comp incl12)) (hfm' n)
    simp only [lift_hor] at e1
    calc ∫⁻ t in I, f n t = ∫⁻ y in thin S, W0 W ((G n y).comp incl12) := e1.symm
      _ ≤ E n := lintegral_mono fun y => W0_le_W_scaleGrad W (ε n) (G n y)
      _ ≤ B := hEB n
  calc Ibar W u = ∫⁻ _ in I, Ibar W u := by rw [setLIntegral_const, volume_Ioo_half, mul_one]
    _ ≤ ∫⁻ t in I, liminf (fun k => f (φ k) t) atTop := lintegral_mono_ae hpt
    _ ≤ liminf (fun k => ∫⁻ t in I, f (φ k) t) atTop :=
        lintegral_liminf_le' fun k => (hfm (φ k)).aemeasurable
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall fun k => hint (φ k))

/-- **Proposition `det>0Prop1`** : `Γ-liminf_{ε→0} 𝓘_ε ≥ Ī`. -/
theorem Ibar_le_GammaLiminf {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : IsCoercive3 p W) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (u : W1p 2 3 (ENNReal.ofReal p) S) :
    Ibar W u ≤ GammaLiminf (fun ε => energyRed (P := ENNReal.ofReal p) (S := S) W ε) u := by
  refine le_iInf₂ fun v hv => ?_
  set L := liminf (fun ε => energyRed (P := ENNReal.ofReal p) (S := S) W ε (v ε)) (𝓝[>] 0)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hL => ?_
  have hδ' : (0 : ℝ≥0∞) < δ := by exact_mod_cast hδ
  have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), energyRed W ε (v ε) < L + δ :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL.ne hδ'.ne')
  have hseq : ∀ n : ℕ, ∃ e : ℝ, (0 < e ∧ e < 1 / ((n : ℝ) + 1)) ∧
      energyRed W e (v e) < L + δ := by
    intro n
    have hmem : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    obtain ⟨e, h1, h2⟩ := (hfreq.and_eventually hmem).exists
    exact ⟨e, h2, h1⟩
  choose e he hlt using hseq
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (he n).1.le) (fun n => (he n).2.le)
  have he0' : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨he0, Eventually.of_forall fun n => (he n).1⟩
  have hψ : Tendsto (fun n => v (e n)) atTop (𝓝 u) := hv.comp he0'
  have hu : ∀ n, ∃ û : W1p 3 3 (ENNReal.ofReal p) (thin S),
      (∀ᵐ x ∂(volume.restrict S), avg û.toFun x = (v (e n)).toFun x) ∧
        energy3 W (e n) û < L + δ := by
    intro n
    obtain ⟨û, hû⟩ := iInf_lt_iff.1 (hlt n)
    obtain ⟨hc, hû'⟩ := iInf_lt_iff.1 hû
    exact ⟨û, hc, hû'⟩
  choose û hûavg hûE using hu
  exact Ibar_le_of_seq hp hW hcoer hSo hSb u e (fun n => (he n).1) he0 (fun n => v (e n)) hψ û
    hûavg (ENNReal.add_ne_top.2 ⟨hL.ne, ENNReal.coe_ne_top⟩) fun n => (hûE n).le

end Sec3

end Det3D2D
