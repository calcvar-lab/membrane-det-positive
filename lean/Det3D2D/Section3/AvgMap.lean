/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**L'application moyenne `π(φ)(x) = ∫_{-1/2}^{1/2} φ(x, x₃) dx₃`** (`PourAJOUTRmK`) comme
application `W^{1,p}(Σ₁;ℝ³) → W^{1,p}(Σ;ℝ³)` (`avgW1p`), avec :
* `eLpNorm_avgE_le` : `‖π φ‖_{Lᵖ(Σ)} ≤ ‖φ‖_{Lᵖ(Σ₁)}` (Jensen) ;
* `hasWeakGrad_avgE` : `∇(π φ) = π(∇φ)|_{ℝ²}` (tranches et Fubini) ;
* `piWeakCompat_avgW1p` : compatibilité avec la convergence faible (Rellich sur `Σ`) ;
* `RedFun_avgW1p_eq_energyRed` : la fonctionnelle réduite associée est `𝓘_ε`.
-/
import Det3D2D.Section3.AmpleTheorem
import Det3D2D.Section3.Slice
import Det3D2D.Section3.Poincare3
import Det3D2D.Section3.GammaLiminf
import Det3D2D.Section3.ExtConst

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-- Moyenne en `x₃` d'une fonction à valeurs dans un espace normé. -/
noncomputable def avgE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Sp 3 → E) (x : Sp 2) : E :=
  ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), f (lift x t)

lemma avg_eq_avgE (f : Sp 3 → Tgt 3) : avg f = avgE f := rfl

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

lemma measurable_avgE [CompleteSpace E] {f : Sp 3 → E} (hf : Measurable f) :
    Measurable (avgE f) := by
  have : StronglyMeasurable fun q : Sp 2 × ℝ => f (lift q.1 q.2) :=
    (hf.comp (continuous_lift.comp continuous_swap).measurable).stronglyMeasurable
  exact (this.integral_prod_right' (ν := volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)))).measurable

/-- **Jensen** : `∫_Σ |π f|ᵖ ≤ ∫_{Σ₁} |f|ᵖ`. -/
lemma lintegral_avgE_le {S : Set (Sp 2)} (hS : MeasurableSet S) {p : ℝ} (hp : 1 ≤ p)
    {f : Sp 3 → E} (hf : Measurable f) :
    ∫⁻ x in S, ‖avgE f x‖ₑ ^ p ≤ ∫⁻ y in thin S, ‖f y‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have := isProbabilityMeasure_Ioo_half
  have hm : Measurable (Function.uncurry fun x t => ‖f (lift x t)‖ₑ ^ p) :=
    ((hf.comp (continuous_lift.comp continuous_swap).measurable).enorm).pow_const p
  have heq := lintegral_thin hS (fun x t => ‖f (lift x t)‖ₑ ^ p) hm
  simp only [lift_hor] at heq
  rw [heq]
  refine lintegral_mono fun x => ?_
  set μ := volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))
  have hgm : AEStronglyMeasurable (fun t => f (lift x t)) μ :=
    (hf.comp (continuous_lift.comp
      (continuous_id.prodMk (continuous_const (y := x)))).measurable).aestronglyMeasurable
  calc ‖avgE f x‖ₑ ^ p ≤ (∫⁻ t, ‖f (lift x t)‖ₑ ∂μ) ^ p := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun t => f (lift x t)) 1 μ ^ p := by rw [eLpNorm_one_eq_lintegral_enorm]
    _ ≤ eLpNorm (fun t => f (lift x t)) (ENNReal.ofReal p) μ ^ p := by
        gcongr; exact eLpNorm_le_eLpNorm_of_exponent_le hP1 hgm
    _ = ∫⁻ t, ‖f (lift x t)‖ₑ ^ p ∂μ := (lintegral_rpow_eq_eLpNorm_rpow hp0 _).symm

lemma eLpNorm_avgE_le {S : Set (Sp 2)} (hS : MeasurableSet S) {p : ℝ} (hp : 1 ≤ p)
    {f : Sp 3 → E} (hf : Measurable f) :
    eLpNorm (avgE f) (ENNReal.ofReal p) (volume.restrict S) ≤
      eLpNorm f (ENNReal.ofReal p) (volume.restrict (thin S)) := by
  have hp0 : 0 < p := by linarith
  have h := lintegral_avgE_le hS hp hf
  rw [lintegral_rpow_eq_eLpNorm_rpow hp0, lintegral_rpow_eq_eLpNorm_rpow hp0] at h
  exact (ENNReal.rpow_le_rpow_iff hp0).1 h

lemma memLp_avgE [CompleteSpace E] {S : Set (Sp 2)} (hS : MeasurableSet S) {p : ℝ} (hp : 1 ≤ p)
    {f : Sp 3 → E} (hf : Measurable f)
    (hfL : MemLp f (ENNReal.ofReal p) (volume.restrict (thin S))) :
    MemLp (avgE f) (ENNReal.ofReal p) (volume.restrict S) :=
  ⟨(measurable_avgE hf).aestronglyMeasurable,
    (eLpNorm_avgE_le hS hp hf).trans_lt hfL.eLpNorm_lt_top⟩

end Bounds

/-- La restriction `G ↦ G|_{ℝ²}` est continue. -/
lemma continuous_comp_incl12 {m : ℕ} : Continuous fun G : Mat m 3 => G.comp incl12 :=
  continuous_id.clm_comp continuous_const

lemma norm_incl12_le : ‖incl12‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases i <;> simp [incl12] <;> exact norm_le_pi_norm x _

lemma norm_comp_incl12_le' {m : ℕ} (G : Mat m 3) : ‖G.comp incl12‖ ≤ ‖G‖ :=
  (G.opNorm_comp_le incl12).trans (by
    calc ‖G‖ * ‖incl12‖ ≤ ‖G‖ * 1 := by gcongr; exact norm_incl12_le
      _ = ‖G‖ := mul_one _)

/-- Le gradient de la moyenne : `x ↦ (π g)(x)|_{ℝ²}`. -/
noncomputable def avgGrad {m : ℕ} (g : Sp 3 → Mat m 3) (x : Sp 2) : Mat m 2 :=
  (avgE g x).comp incl12

lemma memLp_avgGrad {m : ℕ} {S : Set (Sp 2)} (hS : MeasurableSet S) {p : ℝ} (hp : 1 ≤ p)
    {g : Sp 3 → Mat m 3} (hg : Measurable g)
    (hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (thin S))) :
    MemLp (avgGrad g) (ENNReal.ofReal p) (volume.restrict S) :=
  (memLp_avgE hS hp hg hgL).of_le
    (continuous_comp_incl12.comp_aestronglyMeasurable
      (measurable_avgE hg).aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_comp_incl12_le' _)

lemma eLpNorm_avgGrad_le {m : ℕ} {S : Set (Sp 2)} (hS : MeasurableSet S) {p : ℝ} (hp : 1 ≤ p)
    {g : Sp 3 → Mat m 3} (hg : Measurable g) :
    eLpNorm (avgGrad g) (ENNReal.ofReal p) (volume.restrict S) ≤
      eLpNorm g (ENNReal.ofReal p) (volume.restrict (thin S)) :=
  (eLpNorm_mono fun _ => norm_comp_incl12_le' _).trans (eLpNorm_avgE_le hS hp hg)

/-- **Gradient faible de la moyenne.** -/
theorem hasWeakGrad_avgE {m : ℕ} {S : Set (Sp 2)} (hS : IsOpen S) {w : Sp 3 → Tgt m}
    {g : Sp 3 → Mat m 3} (hw : IntegrableOn w (thin S)) (hg : IntegrableOn g (thin S))
    (hweak : HasWeakGrad (thin S) w g) : HasWeakGrad S (avgE w) (avgGrad g) := by
  intro ψ hψ hcs hsupp v
  set I : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2)
  set ν : Measure (Sp 2 × ℝ) := (volume.restrict S).prod (volume.restrict I)
  set A : Sp 2 × ℝ → Tgt m := fun z => fderiv ℝ ψ z.1 v • w (lift z.1 z.2)
  set B : Sp 2 × ℝ → Tgt m := fun z => ψ z.1 • g (lift z.1 z.2) (incl12 v)
  obtain ⟨C1, hC1⟩ := exists_bound_fderiv_apply hψ hcs v
  obtain ⟨C2, hC2⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  have hW' : Integrable (fun z : Sp 2 × ℝ => w (lift z.1 z.2)) ν :=
    (integrableOn_comp_lift hw).swap
  have hG' : Integrable (fun z : Sp 2 × ℝ => g (lift z.1 z.2)) ν :=
    (integrableOn_comp_lift hg).swap
  have hA : Integrable A ν :=
    hW'.bdd_smul C1 ((continuous_fderiv_apply hψ v).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hC1 z.1)
  have hB : Integrable B ν :=
    ((ContinuousLinearMap.apply ℝ (Tgt m) (incl12 v)).integrable_comp hG').bdd_smul C2
      (hψ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hC2 z.1)
  have hd0 : ∀ x ∉ S, fderiv ℝ ψ x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hsupp h)
  have hψ0 : ∀ x ∉ S, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  -- côté gauche
  have hL : ∫ x, fderiv ℝ ψ x v • avgE w x = ∫ x in S, ∫ t in I, A (x, t) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hd0 x hx]; simp]
    refine setIntegral_congr_fun hS.measurableSet fun x _ => ?_
    simp only [avgE, A]
    rw [integral_smul]
  -- côté droit
  have hR : ∫ x, ψ x • avgGrad g x v = ∫ x in S, ∫ t in I, B (x, t) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hψ0 x hx]; simp]
    refine integral_congr_ae ?_
    filter_upwards [hG'.prod_right_ae] with x hx
    simp only [avgGrad, avgE, B, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.integral_apply hx, integral_smul]
  -- Fubini et identité sur les tranches
  have hsum : (∫ x in S, ∫ t in I, A (x, t)) + (∫ x in S, ∫ t in I, B (x, t)) = 0 := by
    rw [← integral_add hA.integral_prod_left hB.integral_prod_left]
    have h1 : ∫ x in S, ((∫ t in I, A (x, t)) + (∫ t in I, B (x, t))) =
        ∫ x in S, ∫ t in I, (A + B) (x, t) := by
      refine integral_congr_ae ?_
      filter_upwards [hA.prod_right_ae, hB.prod_right_ae] with x hxA hxB
      rw [← integral_add hxA hxB]; rfl
    rw [h1, integral_integral_swap (hA.add hB)]
    have h2 := ae_slice_identity hw hg hweak hψ hcs hsupp v
    rw [integral_congr_ae (g := fun _ => (0 : Tgt m)) ?_, integral_zero]
    filter_upwards [h2] with t ht
    simpa [A, B] using ht
  rw [hL, hR]
  exact eq_neg_of_add_eq_zero_left hsum

/-! ### Fubini pour les intégrales de Bochner sur `Σ₁` -/

lemma setIntegral_thin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set (Sp 2)} {h : Sp 3 → F} (hh : IntegrableOn h (thin S)) :
    ∫ y in thin S, h y = ∫ x in S, ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), h (lift x t) := by
  have hI := integrableOn_comp_lift hh
  calc ∫ y in thin S, h y
      = ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ S, h (splitE.symm z) := by
        rw [← splitE_symm_preimage_thin]
        exact (measurePreserving_splitE_symm.setIntegral_preimage_emb
          splitE.symm.measurableEmbedding h (thin S)).symm
    _ = ∫ z, h (lift z.2 z.1) ∂((volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod
          (volume.restrict S)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        simp only [splitE_symm_apply]
    _ = _ := integral_prod_symm _ hI

/-- Le produit scalaire par `c` comme forme linéaire continue. -/
noncomputable def dotCLM {m : ℕ} (c : Tgt m) : Tgt m →L[ℝ] ℝ :=
  ∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i

lemma dotCLM_apply {m : ℕ} (c v : Tgt m) : dotCLM c v = v ⬝ᵥ c := by
  simp [dotCLM, dotProduct, mul_comm]

/-- `∫_Σ (π w) · φ = ∫_{Σ₁} w · (φ ∘ hor)`. -/
lemma integral_avgE_dot {m : ℕ} {S : Set (Sp 2)} {w : Sp 3 → Tgt m} {φ : Sp 2 → Tgt m}
    (hint : IntegrableOn (fun y => w y ⬝ᵥ φ (hor y)) (thin S))
    (hw : IntegrableOn w (thin S)) :
    ∫ x in S, avgE w x ⬝ᵥ φ x = ∫ y in thin S, w y ⬝ᵥ φ (hor y) := by
  rw [setIntegral_thin hint]
  refine integral_congr_ae ?_
  filter_upwards [(integrableOn_comp_lift hw).prod_left_ae] with x hx
  simp only [hor_lift]
  rw [← dotCLM_apply, avgE, ← (dotCLM (φ x)).integral_comp_comm hx]
  simp only [dotCLM_apply]

/-! ### L'application `π : W^{1,p}(Σ₁;ℝ³) → W^{1,p}(Σ;ℝ³)` -/

variable {S : Set (Sp 2)} {p : ℝ}

lemma integrableOn_thin_of_memLp {E : Type*} [NormedAddCommGroup E] (hSb : Bornology.IsBounded S)
    (hp : 1 ≤ p) {f : Sp 3 → E} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (thin S))) :
    IntegrableOn f (thin S) := by
  have : IsFiniteMeasure (volume.restrict (thin S)) :=
    ⟨by simpa using (isBounded_thin hSb).measure_lt_top⟩
  exact hf.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)

/-- Représentants mesurables. -/
lemma exists_rep (hSm : MeasurableSet S) (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    ∃ (w : Sp 3 → Tgt 3) (G : Sp 3 → Mat 3 3), Measurable w ∧ Measurable G ∧
      w =ᵐ[volume.restrict (thin S)] u.toFun ∧ G =ᵐ[volume.restrict (thin S)] u.grad ∧
      MemLp w (ENNReal.ofReal p) volume ∧ MemLp G (ENNReal.ofReal p) volume ∧
      HasWeakGrad (thin S) w G := by
  obtain ⟨w, G, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_measurable_rep (measurableSet_thin hSm) u
  exact ⟨w, G, h1, h2, h3, h4, h5, h6, h7⟩

/-- Représentant mesurable de `u`. -/
noncomputable def repW (hSm : MeasurableSet S) (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    Sp 3 → Tgt 3 := (exists_rep hSm u).choose

/-- Représentant mesurable de `∇u`. -/
noncomputable def repG (hSm : MeasurableSet S) (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    Sp 3 → Mat 3 3 := (exists_rep hSm u).choose_spec.choose

lemma rep_spec (hSm : MeasurableSet S) (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    Measurable (repW hSm u) ∧ Measurable (repG hSm u) ∧
      repW hSm u =ᵐ[volume.restrict (thin S)] u.toFun ∧
      repG hSm u =ᵐ[volume.restrict (thin S)] u.grad ∧
      MemLp (repW hSm u) (ENNReal.ofReal p) volume ∧
      MemLp (repG hSm u) (ENNReal.ofReal p) volume ∧
      HasWeakGrad (thin S) (repW hSm u) (repG hSm u) :=
  (exists_rep hSm u).choose_spec.choose_spec

/-- **L'application moyenne `π`** (`PourAJOUTRmK`). -/
noncomputable def avgW1p (hp : 1 ≤ p) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) : W1p 2 3 (ENNReal.ofReal p) S where
  toFun := avgE (repW hSo.measurableSet u)
  grad := avgGrad (repG hSo.measurableSet u)
  memLp := memLp_avgE hSo.measurableSet hp (rep_spec hSo.measurableSet u).1
    (MemLp.restrict (thin S) (rep_spec hSo.measurableSet u).2.2.2.2.1)
  memLp_grad := memLp_avgGrad hSo.measurableSet hp (rep_spec hSo.measurableSet u).2.1
    (MemLp.restrict (thin S) (rep_spec hSo.measurableSet u).2.2.2.2.2.1)
  weak := hasWeakGrad_avgE hSo
    (integrableOn_thin_of_memLp hSb hp (MemLp.restrict (thin S) (rep_spec hSo.measurableSet u).2.2.2.2.1))
    (integrableOn_thin_of_memLp hSb hp (MemLp.restrict (thin S) (rep_spec hSo.measurableSet u).2.2.2.2.2.1))
    (rep_spec hSo.measurableSet u).2.2.2.2.2.2

lemma avgW1p_toFun_ae (hp : 1 ≤ p) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    (avgW1p hp hSo hSb u).toFun =ᵐ[volume.restrict S] avg u.toFun :=
  avg_congr_ae hSo.measurableSet (rep_spec hSo.measurableSet u).2.2.1

lemma eLpNorm_grad_avgW1p_le (hp : 1 ≤ p) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    eLpNorm (avgW1p hp hSo hSb u).grad (ENNReal.ofReal p) (volume.restrict S) ≤
      eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict (thin S)) :=
  (eLpNorm_avgGrad_le hSo.measurableSet hp (rep_spec hSo.measurableSet u).2.1).trans_eq
    (eLpNorm_congr_ae (rep_spec hSo.measurableSet u).2.2.2.1)

/-- `π(u) = ψ` dans `W^{1,p}(Σ;ℝ³)` ssi `π(u) = ψ` p.p. -/
lemma edist_avgW1p_eq_zero_iff [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (u : W1p 3 3 (ENNReal.ofReal p) (thin S))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) :
    edist (avgW1p hp hSo hSb u) ψ = 0 ↔ ∀ᵐ x ∂(volume.restrict S), avg u.toFun x = ψ.toFun x := by
  have hP0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  rw [W1p.edist_def, eLpNorm_eq_zero_iff
    ((avgW1p hp hSo hSb u).memLp.sub ψ.memLp).1 hP0]
  constructor
  · intro h
    filter_upwards [h, avgW1p_toFun_ae hp hSo hSb u] with x hx hx'
    rw [← hx', ← sub_eq_zero]; exact hx
  · intro h
    filter_upwards [h, avgW1p_toFun_ae hp hSo hSb u] with x hx hx'
    simp [Pi.sub_apply, hx', hx]

/-- **La fonctionnelle réduite** associée à `π` et à `W(∇_ε ·)` est `𝓘_ε`. -/
theorem RedFun_avgW1p_eq_energyRed [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (W : M33 → ℝ≥0∞) (ε : ℝ) (ψ : W1p 2 3 (ENNReal.ofReal p) S) :
    RedFun (avgW1p hp hSo hSb) (Weak.JInt fun G => W (scaleGrad ε G)) ψ = energyRed W ε ψ := by
  simp only [RedFun, energyRed]
  refine iInf_congr fun u => ?_
  rw [iInf_congr_Prop (edist_avgW1p_eq_zero_iff hp hSo hSb u ψ) fun _ => rfl]
  rfl

/-- **`π` est compatible avec la convergence faible** (Rellich sur `Σ`). -/
theorem piWeakCompat_avgW1p [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {q : ℝ≥0∞}
    [hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q] (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S) :
    PiWeakCompat q (avgW1p hp.le hSo hSb) := by
  intro s u hs ⟨B, hBt, hB⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le (p := q) (q := ENNReal.ofReal p)⟩
  have hqt : q ≠ ⊤ := holderConjugate_ne_top hp
  have hSm := hSo.measurableSet
  refine Weak.tendsto_of_weakLp_of_grad_bdd (p := p) (q := q) (by linarith) hSo hSb hSL ?_ hBt
    fun k => (eLpNorm_grad_avgW1p_le hp.le hSo hSb (s k)).trans (hB k)
  intro φ hφ
  -- représentant mesurable de `φ`
  set φ' := hφ.1.mk φ
  have hφ'ae : φ =ᵐ[volume.restrict S] φ' := hφ.1.ae_eq_mk
  have hφ'm : Measurable φ' := hφ.1.stronglyMeasurable_mk.measurable
  have hq' : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hqt).symm
  have hφ'L : MemLp φ' q (volume.restrict S) := hφ.ae_eq hφ'ae
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (by
    intro h; have := this.out; rw [h] at this; exact absurd this (by norm_num)) hqt
  have hφh : MemLp (fun y => φ' (hor y)) q (volume.restrict (thin S)) := by
    rw [hq'] at hφ'L ⊢; exact memLp_comp_hor hSm hq0 hφ'm hφ'L
  -- l'identité de Fubini pour chaque terme
  have key : ∀ v : W1p 3 3 (ENNReal.ofReal p) (thin S),
      ∫ x in S, (avgW1p hp.le hSo hSb v).toFun x ⬝ᵥ φ x =
        ∫ y in thin S, v.toFun y ⬝ᵥ φ' (hor y) := by
    intro v
    obtain ⟨-, -, hwae, -, hwL, -, -⟩ := rep_spec hSm v
    have hwL' : MemLp (repW hSm v) (ENNReal.ofReal p) (volume.restrict (thin S)) := hwL.restrict (thin S)
    calc ∫ x in S, (avgW1p hp.le hSo hSb v).toFun x ⬝ᵥ φ x
        = ∫ x in S, avgE (repW hSm v) x ⬝ᵥ φ' x := by
          refine integral_congr_ae ?_
          filter_upwards [hφ'ae] with x hx
          rw [hx]; rfl
      _ = ∫ y in thin S, repW hSm v y ⬝ᵥ φ' (hor y) :=
          integral_avgE_dot (Weak.integrable_dotProduct hwL' hφh)
            (integrableOn_thin_of_memLp hSb hp.le hwL')
      _ = ∫ y in thin S, v.toFun y ⬝ᵥ φ' (hor y) := by
          refine integral_congr_ae ?_
          filter_upwards [hwae] with y hy
          rw [hy]
  simp only [key]
  exact hs.1 _ hφh

end Sec3

end Det3D2D
