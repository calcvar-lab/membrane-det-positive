/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Inégalité de Poincaré–Wirtinger dans l'épaisseur** (preuve de la Proposition `det>0Prop1`) :
`‖φ̂ - π(φ̂)‖ᵖ_{Lᵖ(Σ₁)} ≤ 2 ‖∂₃φ̂‖ᵖ_{Lᵖ}` (`lintegral_sub_avg_le`), où
`π(φ̂)(x) = ∫_{-1/2}^{1/2} φ̂(x, x₃) dx₃`.

Preuve : estimation de translation verticale (`lintegral_vert_translate_le`, cas particulier de
`lintegral_sub_translate_le_dir`), Jensen, Tonelli et le changement de variable `x₃' = x₃ - h`.
-/
import Det3D2D.Section3.Slice
import Det3D2D.Weak.Directional

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-- `e₃ = (0, 0, 1)`. -/
def e3 : Sp 3 := Pi.single 2 1

lemma lift_sub_smul_e3 (x : Sp 2) (s h : ℝ) : lift x s - h • e3 = lift x (s - h) := by
  funext i; fin_cases i <;> simp [lift, Fin.snoc, e3]

lemma hor_sub_smul_e3 (y : Sp 3) (h : ℝ) : hor (y - h • e3) = hor y := by
  funext i; fin_cases i <;> simp [hor, e3]

lemma sub_smul_e3_two (y : Sp 3) (h : ℝ) : (y - h • e3) 2 = y 2 - h := by simp [e3]

lemma isOpen_thin {S : Set (Sp 2)} (hS : IsOpen S) : IsOpen (thin S) :=
  (hS.preimage continuous_hor).inter (isOpen_Ioo.preimage (continuous_apply 2))

/-- **Translation verticale.** -/
theorem lintegral_vert_translate_le {S : Set (Sp 2)} (hSo : IsOpen S) {m : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {w : Sp 3 → Tgt m} {g : Sp 3 → Mat m 3}
    (hw : MemLp w (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hweak : HasWeakGrad (thin S) w g) (h : ℝ) :
    ∫⁻ y in {y | y ∈ thin S ∧ y - h • e3 ∈ thin S}, ‖w y - w (y - h • e3)‖ₑ ^ p ≤
      ‖h‖ₑ ^ p * ∫⁻ x, ‖g x e3‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hAm : MeasurableSet {y | y ∈ thin S ∧ y - h • e3 ∈ thin S} :=
    (isOpen_thin hSo).measurableSet.inter
      ((isOpen_thin hSo).measurableSet.preimage (measurable_id.sub_const _))
  have := Weak.lintegral_sub_translate_le_dir hp (isOpen_thin hSo) hw hg hweak (h • e3) hAm
    (fun y hy τ hτ => by
      obtain ⟨⟨hy1, hy2⟩, ⟨_, hy3⟩⟩ := hy
      have e : y - τ • h • e3 = y - (τ * h) • e3 := by rw [smul_smul]
      rw [e]
      refine ⟨by rw [hor_sub_smul_e3]; exact hy1, ?_⟩
      rw [sub_smul_e3_two] at hy3 ⊢
      obtain ⟨a1, a2⟩ := hy2
      obtain ⟨b1, b2⟩ := hy3
      obtain ⟨t0, t1⟩ := hτ
      rcases le_total h 0 with hh | hh
      · have k1 := mul_nonneg t0 (neg_nonneg.2 hh)
        have k2 := mul_nonneg (sub_nonneg.2 t1) (neg_nonneg.2 hh)
        constructor <;> nlinarith
      · have k1 := mul_nonneg t0 hh
        have k2 := mul_nonneg (sub_nonneg.2 t1) hh
        constructor <;> nlinarith)
  refine this.trans (le_of_eq ?_)
  simp_rw [map_smul, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)]

lemma volume_real_Ioo_half : volume.real (Ioo (-1 / 2 : ℝ) (1 / 2)) = 1 := by
  rw [Measure.real, volume_Ioo_half, ENNReal.toReal_one]

instance isProbabilityMeasure_Ioo_half :
    IsProbabilityMeasure (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_Ioo_half]⟩

/-- **Inégalité de Poincaré–Wirtinger dans l'épaisseur.** -/
theorem lintegral_sub_avg_le {S : Set (Sp 2)} (hSo : IsOpen S) {p : ℝ} (hp : 1 ≤ p)
    {w : Sp 3 → Tgt 3} {g : Sp 3 → Mat 3 3} (hwm : Measurable w)
    (hw : MemLp w (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hwI : IntegrableOn w (thin S)) (hweak : HasWeakGrad (thin S) w g) :
    ∫⁻ y in thin S, ‖w y - avg w (hor y)‖ₑ ^ p ≤ 2 * ∫⁻ x, ‖g x e3‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  set I : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2) with hIdef
  set Q := ∫⁻ x, ‖g x e3‖ₑ ^ p
  have hSm := hSo.measurableSet
  have hlm : Measurable fun q : Sp 2 × ℝ => lift q.1 q.2 :=
    (continuous_lift.comp continuous_swap).measurable
  -- l'intégrande `f((s,t),x) = |w(x,s) - w(x,t)|ᵖ`
  set f : (ℝ × ℝ) × Sp 2 → ℝ≥0∞ := fun q =>
    ‖w (lift q.2 q.1.1) - w (lift q.2 q.1.2)‖ₑ ^ p with hfdef
  have hfm : Measurable f := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Sp 2 => w (lift q.2 q.1.1) :=
      hwm.comp (hlm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
    have h2 : Measurable fun q : (ℝ × ℝ) × Sp 2 => w (lift q.2 q.1.2) :=
      hwm.comp (hlm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact ((h1.sub h2).enorm).pow_const p
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun s t => ∫⁻ x in S, f ((s, t), x) with hΦdef
  have hΦm : Measurable (Function.uncurry Φ) := hfm.lintegral_prod_right'
  -- mesurabilité de la moyenne
  have havgm : Measurable (avg w) := by
    have : StronglyMeasurable fun q : Sp 2 × ℝ => w (lift q.1 q.2) :=
      (hwm.comp hlm).stronglyMeasurable
    exact (this.integral_prod_right' (ν := volume.restrict I)).measurable
  set G : Sp 2 → ℝ → ℝ≥0∞ := fun x s => ‖w (lift x s) - avg w x‖ₑ ^ p with hGdef
  have hGm : Measurable (Function.uncurry G) :=
    (((hwm.comp hlm).sub (havgm.comp measurable_fst)).enorm).pow_const p
  -- Étape 1 : Fubini
  have step1 : ∫⁻ y in thin S, ‖w y - avg w (hor y)‖ₑ ^ p =
      ∫⁻ x in S, ∫⁻ s in I, G x s := by
    rw [← lintegral_thin hSm G hGm]
    refine setLIntegral_congr_fun (measurableSet_thin hSm) fun y _ => ?_
    simp only [hGdef, lift_hor]
  -- Étape 2 : Jensen
  have hint : ∀ᵐ x ∂(volume.restrict S), Integrable (fun t => w (lift x t)) (volume.restrict I) :=
    (integrableOn_comp_lift hwI).prod_left_ae
  have step2 : ∫⁻ x in S, ∫⁻ s in I, G x s ≤
      ∫⁻ x in S, ∫⁻ s in I, ∫⁻ t in I, f ((s, t), x) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hint] with x hx
    refine lintegral_mono fun s => ?_
    have heq : w (lift x s) - avg w x = ∫ t in I, (w (lift x s) - w (lift x t)) := by
      rw [integral_sub (integrable_const _) hx, setIntegral_const, volume_real_Ioo_half,
        one_smul]
      rfl
    have hFm : AEStronglyMeasurable (fun t => w (lift x s) - w (lift x t)) (volume.restrict I) :=
      (measurable_const.sub (hwm.comp (hlm.comp (measurable_const.prodMk measurable_id)))
        ).aestronglyMeasurable
    calc G x s = ‖∫ t in I, (w (lift x s) - w (lift x t))‖ₑ ^ p := by
          show ‖w (lift x s) - avg w x‖ₑ ^ p = _; rw [heq]
      _ ≤ (∫⁻ t in I, ‖w (lift x s) - w (lift x t)‖ₑ) ^ p := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ t in I, ‖w (lift x s) - w (lift x t)‖ₑ ^ p :=
          Weak.lintegral_enorm_rpow_le_of_prob hFm hp
  -- Étape 3 : Tonelli
  have step3 : ∫⁻ x in S, ∫⁻ s in I, ∫⁻ t in I, f ((s, t), x) =
      ∫⁻ s in I, ∫⁻ t in I, Φ s t := by
    have hm1 : Measurable fun q : Sp 2 × ℝ => ∫⁻ t in I, f ((q.2, t), q.1) := by
      have : Measurable fun q : (Sp 2 × ℝ) × ℝ => f ((q.1.2, q.2), q.1.1) :=
        hfm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd |>.prodMk
          (measurable_fst.comp measurable_fst))
      exact this.lintegral_prod_right'
    rw [lintegral_lintegral_swap hm1.aemeasurable]
    refine lintegral_congr fun s => ?_
    have hm2 : Measurable fun q : Sp 2 × ℝ => f ((s, q.2), q.1) :=
      hfm.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    exact lintegral_lintegral_swap hm2.aemeasurable
  -- Étape 4 : changement de variable `t = s - h` et translation verticale
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ → ℝ → ℝ≥0∞, K = fun h s =>
      (I ∩ (fun s => s - h) ⁻¹' I).indicator (fun s => Φ s (s - h)) s := ⟨_, rfl⟩
  have hKm : Measurable (Function.uncurry K) := by
    have hmeasI : MeasurableSet {q : ℝ × ℝ | q.2 ∈ I ∩ (fun s => s - q.1) ⁻¹' I} :=
      (measurableSet_Ioo.preimage measurable_snd).inter
        (measurableSet_Ioo.preimage (measurable_snd.sub measurable_fst))
    have : Function.uncurry K = {q : ℝ × ℝ | q.2 ∈ I ∩ (fun s => s - q.1) ⁻¹' I}.indicator
        (fun q => Φ q.2 (q.2 - q.1)) := by
      funext q
      rw [hKdef]; rfl
    rw [this]
    exact (hΦm.comp (measurable_snd.prodMk (measurable_snd.sub measurable_fst))).indicator hmeasI
  have step4a : ∫⁻ s in I, ∫⁻ t in I, Φ s t = ∫⁻ h, ∫⁻ s, K h s := by
    have e1 : ∀ s, ∫⁻ t in I, Φ s t = ∫⁻ h, I.indicator (Φ s) (s - h) := fun s => by
      rw [← lintegral_indicator measurableSet_Ioo]
      exact (lintegral_sub_left_eq_self (I.indicator (Φ s)) s).symm
    simp_rw [e1]
    rw [← lintegral_indicator measurableSet_Ioo]
    have e2 : I.indicator (fun s => ∫⁻ h, I.indicator (Φ s) (s - h)) =
        fun s => ∫⁻ h, K h s := by
      funext s
      by_cases hs : s ∈ I
      · rw [indicator_of_mem hs]
        refine lintegral_congr fun h => ?_
        by_cases hsh : s - h ∈ I
        · rw [indicator_of_mem hsh, hKdef]
          beta_reduce
          exact (indicator_of_mem (show s ∈ I ∩ (fun s => s - h) ⁻¹' I from ⟨hs, hsh⟩)
            (fun s => Φ s (s - h))).symm
        · rw [indicator_of_notMem hsh, hKdef]
          beta_reduce
          exact (indicator_of_notMem (fun h' : s ∈ I ∩ (fun s => s - h) ⁻¹' I => hsh h'.2)
            (fun s => Φ s (s - h))).symm
      · rw [indicator_of_notMem hs]
        symm
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun h => ?_)
        rw [hKdef, Pi.zero_apply]
        exact indicator_of_notMem (fun h' : s ∈ I ∩ (fun s => s - h) ⁻¹' I => hs h'.1) _
    rw [e2]
    exact lintegral_lintegral_swap (hKm.comp measurable_swap).aemeasurable
  have step4b : ∀ h, ∫⁻ s, K h s ≤ (Icc (-1 : ℝ) 1).indicator (fun _ => Q) h := by
    intro h
    by_cases hh : h ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hh]
      -- l'intégrale vaut `∫_{A_h} |w(y) - w(y - h e₃)|ᵖ`
      set T : Set (ℝ × Sp 2) := (I ∩ (fun s => s - h) ⁻¹' I) ×ˢ S
      have hTm : MeasurableSet T := ((measurableSet_Ioo).inter
        (measurableSet_Ioo.preimage (measurable_id.sub_const h))).prod hSm
      have hHm : Measurable fun z : ℝ × Sp 2 => ‖w (lift z.2 z.1) - w (lift z.2 (z.1 - h))‖ₑ ^ p :=
        (((hwm.comp continuous_lift.measurable).sub (hwm.comp (continuous_lift.comp
          ((continuous_fst.sub continuous_const).prodMk continuous_snd |>.prodMk continuous_snd
            |>.fst)).measurable)).enorm).pow_const p
      have hA : {y | y ∈ thin S ∧ y - h • e3 ∈ thin S} = splitE ⁻¹' T := by
        ext y
        simp only [mem_ofPred_eq, thin, mem_preimage, splitE_apply, T, mem_prod, mem_inter_iff,
          hor_sub_smul_e3, sub_smul_e3_two]
        tauto
      have hval : ∫⁻ s, K h s = ∫⁻ y in {y | y ∈ thin S ∧ y - h • e3 ∈ thin S},
          ‖w y - w (y - h • e3)‖ₑ ^ p := by
        rw [hA]
        have := measurePreserving_splitE.setLIntegral_comp_preimage hTm hHm
        simp only [splitE_apply] at this
        have e3' : ∀ y : Sp 3, w (lift (hor y) (y 2 - h)) = w (y - h • e3) := fun y => by
          rw [← lift_sub_smul_e3, lift_hor]
        simp only [lift_hor, e3'] at this
        have hBm : MeasurableSet (I ∩ (fun s => s - h) ⁻¹' I) :=
          measurableSet_Ioo.inter (measurableSet_Ioo.preimage (measurable_id.sub_const h))
        rw [this, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hHm.aemeasurable, ← lintegral_indicator hBm, hKdef]
      rw [hval]
      refine (lintegral_vert_translate_le hSo hp hw hg hweak h).trans ?_
      have h1 : ‖h‖ₑ ≤ 1 := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (abs_le.2 hh)
      calc ‖h‖ₑ ^ p * Q ≤ 1 * Q := by gcongr; exact ENNReal.rpow_le_one h1 hp0.le
        _ = Q := one_mul _
    · rw [indicator_of_notMem hh]
      refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s => ?_))
      rw [hKdef, Pi.zero_apply]
      refine indicator_of_notMem (fun hs : s ∈ I ∩ (fun s => s - h) ⁻¹' I => hh ?_) _
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs
      exact ⟨by linarith, by linarith⟩
  calc ∫⁻ y in thin S, ‖w y - avg w (hor y)‖ₑ ^ p
      ≤ ∫⁻ s in I, ∫⁻ t in I, Φ s t := by rw [step1, ← step3]; exact step2
    _ = ∫⁻ h, ∫⁻ s, K h s := step4a
    _ ≤ ∫⁻ h, (Icc (-1 : ℝ) 1).indicator (fun _ => Q) h := lintegral_mono step4b
    _ = 2 * Q := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
        norm_num

end Sec3

end Det3D2D
