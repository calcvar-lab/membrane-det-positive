/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Outil pour la preuve du Lemme 3.12 : **équirépartition des dents de scie**.

Pour `E` mesurable de mesure finie, `ℓ` forme linéaire non nulle et `θ ∈ [0,1]`,
`|E ∩ {x : frac(n ℓ(x)) < θ}| → θ |E|` quand `n → ∞` (`tendsto_measure_inter_fract_lt`).

Preuve : en translatant par `τ_s = (s/n) w` (`ℓ(w) = 1`, `s ∈ [0,1]`), on remplace
`frac(n ℓ(x))` par `frac(n ℓ(x) + s)`, dont la moyenne en `s` vaut exactement `θ`
(`volume_fract_add_lt`), au prix de `|(E - τ_s) Δ E|`, qui tend vers `0` (continuité des
translations, `tendsto_measure_symmDiff_preimage_nhds_zero`).
-/
import Det3D2D.Section3.RefinedMesh

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-- `|{s ∈ [0,1] : frac(c + s) < θ}| = θ` pour `θ ∈ [0,1]`. -/
lemma volume_fract_add_lt (c : ℝ) {θ : ℝ} (hθ1 : θ ≤ 1) :
    volume {s ∈ Icc (0 : ℝ) 1 | Int.fract (c + s) < θ} = ENNReal.ofReal θ := by
  set f := Int.fract c
  have hf0 : 0 ≤ f := Int.fract_nonneg c
  have hf1 : f < 1 := Int.fract_lt_one c
  have hfr : ∀ s, Int.fract (c + s) = Int.fract (f + s) := by
    intro s
    rw [show c + s = (f + s) + (⌊c⌋ : ℤ) by have := Int.floor_add_fract c; linarith,
      Int.fract_add_intCast]
  have hlow : ∀ s, 0 ≤ s → f + s < 1 → Int.fract (f + s) = f + s := fun s hs h =>
    Int.fract_eq_self.2 ⟨by linarith, h⟩
  have hhigh : ∀ s, s ≤ 1 → 1 ≤ f + s → Int.fract (f + s) = f + s - 1 := by
    intro s hs h
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, 1, by simp⟩
  by_cases hθf : θ ≤ f
  · have : {s ∈ Icc (0 : ℝ) 1 | Int.fract (c + s) < θ} = Ico (1 - f) (1 - f + θ) := by
      ext s
      simp only [mem_ofPred_eq, mem_Icc, mem_Ico, hfr]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, hlt⟩
        by_cases h : f + s < 1
        · rw [hlow s hs0 h] at hlt; linarith
        · rw [hhigh s hs1 (not_lt.1 h)] at hlt; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [hhigh s (by linarith) (by linarith)]; linarith
    rw [this, Real.volume_Ico]; congr 1; ring
  · push Not at hθf
    have : {s ∈ Icc (0 : ℝ) 1 | Int.fract (c + s) < θ} = Ico 0 (θ - f) ∪ Icc (1 - f) 1 := by
      ext s
      simp only [mem_ofPred_eq, mem_Icc, mem_Ico, mem_union, hfr]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, hlt⟩
        by_cases h : f + s < 1
        · rw [hlow s hs0 h] at hlt; left; constructor <;> linarith
        · right; constructor <;> linarith
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨⟨h1, by linarith⟩, ?_⟩
          rw [hlow s h1 (by linarith)]; linarith
        · refine ⟨⟨by linarith, h2⟩, ?_⟩
          rw [hhigh s h2 (by linarith)]; linarith
    have hdisj : Disjoint (Ico (0 : ℝ) (θ - f)) (Icc (1 - f) 1) := by
      rw [Set.disjoint_left]
      rintro s ⟨_, hs⟩ ⟨hs', _⟩
      linarith
    rw [this, measure_union hdisj measurableSet_Icc, Real.volume_Ico, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

/-- `μ(A' ∩ B) ≤ μ(A ∩ B) + μ(A' ∆ A)`. -/
lemma measure_inter_le_add_symmDiff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A A' B : Set α) : μ (A' ∩ B) ≤ μ (A ∩ B) + μ (symmDiff A' A) := by
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_cases hA : x ∈ A
  · exact Or.inl ⟨hA, hx.2⟩
  · exact Or.inr (Or.inl ⟨hx.1, hA⟩)

/-- Continuité des translations : `|(E - v) Δ E| → 0` quand `v → 0`. -/
lemma tendsto_measure_symmDiff_translate {E : Set (Sp 2)} (hE : MeasurableSet E)
    (hEf : volume E ≠ ∞) :
    Tendsto (fun v : Sp 2 => volume (symmDiff ((fun x => x + v) ⁻¹' E) E)) (𝓝 0) (𝓝 0) := by
  let F : C(Sp 2, C(Sp 2, Sp 2)) :=
    ContinuousMap.curry ⟨fun p : Sp 2 × Sp 2 => p.2 + p.1, by fun_prop⟩
  have hF : Tendsto (fun v => F v) (𝓝 0) (𝓝 (F 0)) := F.continuous.tendsto 0
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume) hF
    (Eventually.of_forall fun v => measurePreserving_add_right volume v)
    (measurePreserving_add_right volume 0) hE.nullMeasurableSet hEf
  have e0 : (F 0 : Sp 2 → Sp 2) ⁻¹' E = E := by ext x; simp [F]
  simp only [e0] at h
  exact h

/-- **Équirépartition** : `|E ∩ {frac(n ℓ) < θ}| → θ |E|`. -/
theorem tendsto_measure_inter_fract_lt {E : Set (Sp 2)} (hE : MeasurableSet E)
    (hEf : volume E ≠ ∞) (ℓ : Sp 2 →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {θ : ℝ} (hθ1 : θ ≤ 1) :
    Tendsto (fun n : ℕ => volume (E ∩ {x | Int.fract (n * ℓ x) < θ})) atTop
      (𝓝 (ENNReal.ofReal θ * volume E)) := by
  -- Un vecteur `w` avec `ℓ w = 1`.
  obtain ⟨w, hw⟩ : ∃ w, ℓ w = 1 := by
    by_contra hcon
    push Not at hcon
    apply hℓ
    ext e
    by_contra he
    apply hcon ((ℓ e)⁻¹ • e)
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he]
  have hmeasG : ∀ (n : ℕ) (s : ℝ), MeasurableSet {x : Sp 2 | Int.fract (n * ℓ x + s) < θ} :=
    fun n s => measurableSet_lt ((measurable_fract (R := ℝ)).comp
      ((ℓ.continuous.measurable.const_mul _).add_const _)) measurable_const
  -- La moyenne en `s` (Fubini).
  have hfub : ∀ n : ℕ, ∫⁻ s in Icc (0 : ℝ) 1,
      volume (E ∩ {x | Int.fract (n * ℓ x + s) < θ}) = ENNReal.ofReal θ * volume E := by
    intro n
    have hm : Measurable (Function.uncurry fun (s : ℝ) (x : Sp 2) =>
        ({p : ℝ × Sp 2 | Int.fract (n * ℓ p.2 + p.1) < θ}.indicator (1 : ℝ × Sp 2 → ℝ≥0∞))
          (s, x)) := by
      refine (measurable_one.indicator ?_)
      exact measurableSet_lt ((measurable_fract (R := ℝ)).comp
        (((ℓ.continuous.measurable.comp measurable_snd).const_mul _).add measurable_fst))
        measurable_const
    have e1 : ∀ s : ℝ, volume (E ∩ {x | Int.fract (n * ℓ x + s) < θ}) =
        ∫⁻ x in E, ({p : ℝ × Sp 2 | Int.fract (n * ℓ p.2 + p.1) < θ}.indicator 1) (s, x) := by
      intro s
      rw [inter_comm, ← Measure.restrict_apply (hmeasG n s), ← lintegral_indicator_one (hmeasG n s)]
      rfl
    simp_rw [e1]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have e2 : ∀ x : Sp 2, ∫⁻ s in Icc (0 : ℝ) 1,
        ({p : ℝ × Sp 2 | Int.fract (n * ℓ p.2 + p.1) < θ}.indicator 1) (s, x) =
        ENNReal.ofReal θ := by
      intro x
      have hms : MeasurableSet {s : ℝ | Int.fract (n * ℓ x + s) < θ} :=
        measurableSet_lt ((measurable_fract (R := ℝ)).comp (measurable_const.add measurable_id))
          measurable_const
      have : ∀ s : ℝ, ({p : ℝ × Sp 2 | Int.fract (n * ℓ p.2 + p.1) < θ}.indicator 1) (s, x) =
          ({s : ℝ | Int.fract (n * ℓ x + s) < θ}.indicator (1 : ℝ → ℝ≥0∞)) s := by
        intro s; simp only [indicator, mem_ofPred_eq, Pi.one_apply]
      simp_rw [this]
      rw [lintegral_indicator_one hms, Measure.restrict_apply hms, inter_comm]
      exact volume_fract_add_lt (n * ℓ x) hθ1
    simp_rw [e2]
    rw [lintegral_const, Measure.restrict_apply_univ]
  -- Estimation par translation.
  have htr := tendsto_measure_symmDiff_translate hE hEf
  have hfin : ENNReal.ofReal θ * volume E ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf
  rw [ENNReal.tendsto_nhds hfin]
  intro ε hε
  obtain ⟨r, hr, hδ⟩ := Metric.mem_nhds_iff.1 (htr (gt_mem_nhds hε))
  obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
  filter_upwards [eventually_gt_atTop N] with n hn
  have hnpos : (0 : ℝ) < n := by
    have : (N : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  -- Pour `s ∈ [0,1]`, la translation `τ_s = (s/n) w` est petite.
  have hsmall : ∀ s ∈ Icc (0 : ℝ) 1,
      volume (symmDiff ((fun x => x + (s / n) • w) ⁻¹' E) E) < ε := by
    intro s hs
    have : (s / n) • w ∈ Metric.ball (0 : Sp 2) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hs.1 hnpos.le)]
      have h1 : s / n ≤ 1 / n := div_le_div_of_nonneg_right hs.2 hnpos.le
      have h2 : ‖w‖ / r < n := lt_trans hN (by exact_mod_cast hn)
      have h3 : ‖w‖ < n * r := by rwa [div_lt_iff₀ hr] at h2
      calc s / n * ‖w‖ ≤ 1 / n * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < 1 / n * (n * r) := mul_lt_mul_of_pos_left h3 (by positivity)
        _ = r := by field_simp
    exact hδ this
  have hpre : ∀ s : ℝ, (fun x => x + (s / n) • w) ⁻¹' {x | Int.fract (n * ℓ x) < θ} =
      {x | Int.fract (n * ℓ x + s) < θ} := by
    intro s; ext x
    simp only [mem_preimage, mem_ofPred_eq, map_add, map_smul, hw, smul_eq_mul, mul_one]
    rw [mul_add, mul_div_cancel₀ _ hnpos.ne']
  have htrans : ∀ s : ℝ, volume (E ∩ {x | Int.fract (n * ℓ x) < θ}) =
      volume (((fun x => x + (s / n) • w) ⁻¹' E) ∩ {x | Int.fract (n * ℓ x + s) < θ}) := by
    intro s
    rw [← hpre s, ← preimage_inter, measure_preimage_add_right]
  have hvol1 : volume (Icc (0 : ℝ) 1) = 1 := by simp
  set A := volume (E ∩ {x | Int.fract (n * ℓ x) < θ})
  constructor
  · -- `θ|E| - ε ≤ A`.
    rw [tsub_le_iff_right]
    rw [← hfub n]
    calc ∫⁻ s in Icc (0 : ℝ) 1, volume (E ∩ {x | Int.fract (n * ℓ x + s) < θ})
        ≤ ∫⁻ s in Icc (0 : ℝ) 1, (A + ε) := by
          refine setLIntegral_mono measurable_const fun s hs => ?_
          refine (measure_inter_le_add_symmDiff volume ((fun x => x + (s / n) • w) ⁻¹' E) E _).trans ?_
          rw [← htrans s, symmDiff_comm]
          exact add_le_add le_rfl (hsmall s hs).le
      _ = A + ε := by rw [setLIntegral_const, hvol1, mul_one]
  · -- `A ≤ θ|E| + ε`.
    rw [← hfub n]
    calc A = ∫⁻ s in Icc (0 : ℝ) 1, A := by rw [setLIntegral_const, hvol1, mul_one]
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, (volume (E ∩ {x | Int.fract (n * ℓ x + s) < θ}) + ε) := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          rw [htrans s]
          exact (measure_inter_le_add_symmDiff volume E _ _).trans
            (add_le_add le_rfl (hsmall s hs).le)
      _ = (∫⁻ s in Icc (0 : ℝ) 1, volume (E ∩ {x | Int.fract (n * ℓ x + s) < θ})) + ε := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol1, mul_one]

/-- Distance de `frac(n ℓ(x))` aux « plis » `0` et `θ` de la dent de scie. -/
noncomputable def kinkDist (ℓ : Sp 2 →L[ℝ] ℝ) (n : ℕ) (θ : ℝ) (x : Sp 2) : ℝ :=
  min (Int.fract (n * ℓ x)) (min (1 - Int.fract (n * ℓ x)) |Int.fract (n * ℓ x) - θ|)

lemma measurable_kinkDist (ℓ : Sp 2 →L[ℝ] ℝ) (n : ℕ) (θ : ℝ) : Measurable (kinkDist ℓ n θ) := by
  have hf : Measurable fun x : Sp 2 => Int.fract (n * ℓ x) :=
    (measurable_fract (R := ℝ)).comp (ℓ.continuous.measurable.const_mul _)
  exact hf.min ((measurable_const.sub hf).min ((hf.sub measurable_const).abs))

lemma kinkDist_nonneg (ℓ : Sp 2 →L[ℝ] ℝ) (n : ℕ) (θ : ℝ) (x : Sp 2) : 0 ≤ kinkDist ℓ n θ x :=
  le_min (Int.fract_nonneg _) (le_min (by linarith [Int.fract_lt_one (n * ℓ x)]) (abs_nonneg _))

/-- Les points proches des plis forment un ensemble de mesure arbitrairement petite. -/
theorem exists_measure_kinkDist_lt {E : Set (Sp 2)} (hE : MeasurableSet E) (hEf : volume E ≠ ∞)
    (ℓ : Sp 2 →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {n : ℕ} (hn : n ≠ 0) (θ : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, volume (E ∩ {x | kinkDist ℓ n θ x < δ}) < ε := by
  set K : ℕ → Set (Sp 2) := fun m => E ∩ {x | kinkDist ℓ n θ x < 1 / ((m : ℝ) + 1)}
  have hanti : Antitone K := by
    intro m m' hmm x ⟨hx, hlt⟩
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    exact ⟨hx, show kinkDist ℓ n θ x < 1 / ((m : ℝ) + 1) from
      lt_of_lt_of_le hlt (one_div_le_one_div_of_le (by positivity) (by linarith))⟩
  have hnm : ∀ m, NullMeasurableSet (K m) := fun m =>
    (hE.inter (measurableSet_lt (measurable_kinkDist ℓ n θ) measurable_const)).nullMeasurableSet
  -- L'intersection est contenue dans une réunion dénombrable de droites.
  have hL : ((n : ℝ) • ℓ : Sp 2 →L[ℝ] ℝ).toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    have := congrArg (fun f : Sp 2 →ₗ[ℝ] ℝ => f x) h
    simp only [smul_eq_mul, LinearMap.zero_apply, ContinuousLinearMap.coe_coe,
      smul_apply] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (by exact_mod_cast h1) hn
    · simpa using h1
  have hsub : (⋂ m, K m) ⊆ (⋃ z : ℤ, {x : Sp 2 | ((n : ℝ) • ℓ : Sp 2 →L[ℝ] ℝ).toLinearMap x = z}) ∪
      (⋃ z : ℤ, {x : Sp 2 | ((n : ℝ) • ℓ : Sp 2 →L[ℝ] ℝ).toLinearMap x = z + θ}) := by
    intro x hx
    simp only [mem_iInter] at hx
    have h0 : kinkDist ℓ n θ x = 0 := by
      refine le_antisymm ?_ (kinkDist_nonneg ℓ n θ x)
      by_contra hpos
      push Not at hpos
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact absurd (hx m).2 (not_lt.2 hm.le)
    have hc := Int.floor_add_fract ((n : ℝ) * ℓ x)
    have hfl := Int.fract_lt_one ((n : ℝ) * ℓ x)
    simp only [ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul,
      mem_union, mem_iUnion, mem_ofPred_eq]
    unfold kinkDist at h0
    rcases min_choice (Int.fract ((n : ℝ) * ℓ x))
      (min (1 - Int.fract ((n : ℝ) * ℓ x)) |Int.fract ((n : ℝ) * ℓ x) - θ|) with h | h <;>
      rw [h] at h0
    · exact Or.inl ⟨⌊(n : ℝ) * ℓ x⌋, by linarith⟩
    · rcases min_choice (1 - Int.fract ((n : ℝ) * ℓ x)) |Int.fract ((n : ℝ) * ℓ x) - θ| with
        h' | h' <;> rw [h'] at h0
      · linarith
      · exact Or.inr ⟨⌊(n : ℝ) * ℓ x⌋, by
          have := abs_eq_zero.1 h0; linarith⟩
  have hnull : volume (⋂ m, K m) = 0 := by
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · exact measure_iUnion_null fun z => volume_levelSet_eq_zero _ hL _
    · exact measure_iUnion_null fun z => volume_levelSet_eq_zero _ hL _
  have ht := tendsto_measure_iInter_atTop hnm hanti
    ⟨0, ne_top_of_le_ne_top hEf (measure_mono inter_subset_left)⟩
  rw [hnull] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

end Sec3

end Det3D2D
