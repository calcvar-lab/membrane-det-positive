/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Géométrie des ouverts à bord lipschitzien : dans une carte (`Ω` sous-graphe strict d'une
fonction lipschitzienne après changement affine de variables), une translation vers l'intérieur
`v` de taille `≲ s`, perturbée par tout `z` de norme `≤ r`, garde les segments `[y - (v+z), y]`
dans `Ω` pour tout `y ∈ Ω` proche du point de bord (`exists_inward_shift`).
-/
import Det3D2D.Weak.Strong

open Set Filter Topology MeasureTheory Metric Homogenization
open scoped ENNReal NNReal Convolution

namespace Det3D2D

namespace Weak

variable {N : ℕ}

/-- **Translation vers l'intérieur dans une carte lipschitzienne.** -/
theorem exists_inward_shift [NeZero N] {Ω : Set (Sp N)} {x₀ : Sp N} (T : Sp N ≃L[ℝ] Sp N)
    (g : Sp N → ℝ) (K : ℝ≥0) (U : Set (Sp N)) (hU : U ∈ 𝓝 x₀) (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (Function.update z 0 0))
    (hchart : ∀ y ∈ U, (y ∈ Ω ↔ T (y - x₀) 0 < g (T (y - x₀)))) :
    ∃ R > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ v : Sp N, ∃ r > 0, ‖v‖ + r ≤ s ∧
      ∀ y ∈ Ω ∩ ball x₀ R, ∀ z ∈ closedBall (0 : Sp N) r, ∀ t ∈ Icc (0 : ℝ) 1,
        y - t • (v + z) ∈ Ω := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  set M : ℝ := ‖(T : Sp N →L[ℝ] Sp N)‖
  set Mi : ℝ := ‖(T.symm : Sp N →L[ℝ] Sp N)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hMi : 0 ≤ Mi := norm_nonneg _
  have hK : (0 : ℝ) ≤ K := K.2
  refine ⟨ρ / 2, half_pos hρ, ρ / 2, half_pos hρ, fun s hs hss => ?_⟩
  set r : ℝ := s / (2 * (1 + (K + 1) * M * Mi))
  have hden : 0 < 2 * (1 + ((K : ℝ) + 1) * M * Mi) := by positivity
  have hr : 0 < r := div_pos hs hden
  set h : ℝ := (K + 1) * M * r
  have hh : 0 ≤ h := by positivity
  set e : Sp N := T.symm (Pi.single 0 1)
  have he : ‖e‖ ≤ Mi := by
    have := (T.symm : Sp N →L[ℝ] Sp N).le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one] at this
    exact this
  have hTe : T e = Pi.single 0 1 := by simp [e]
  set v : Sp N := h • e
  have hv : ‖v‖ ≤ h * Mi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left he hh
  have hvr : ‖v‖ + r ≤ s / 2 := by
    have e1 : h * Mi + r = r * (1 + (K + 1) * M * Mi) := by simp only [h]; ring
    have e2 : r * (1 + (K + 1) * M * Mi) = s / 2 := by
      simp only [r]; field_simp
    linarith
  refine ⟨v, r, hr, by linarith, fun y ⟨hyΩ, hyB⟩ z hz t ht => ?_⟩
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball] at hyB
  set w := y - t • (v + z)
  have hwU : w ∈ U := by
    apply hρU
    rw [mem_ball]
    have : ‖t • (v + z)‖ ≤ ‖v‖ + r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖v + z‖ ≤ 1 * ‖v + z‖ := by gcongr; exact ht.2
        _ ≤ ‖v‖ + r := by rw [one_mul]; linarith [norm_add_le v z]
    calc dist w x₀ ≤ dist w y + dist y x₀ := dist_triangle _ _ _
      _ = ‖t • (v + z)‖ + dist y x₀ := by
          rw [dist_eq_norm, show w - y = -(t • (v + z)) by simp [w], norm_neg]
      _ < ρ := by linarith
  have hyU : y ∈ U := hρU (by rw [mem_ball]; linarith)
  have ha := (hchart y hyU).1 hyΩ
  rw [hchart w hwU]
  set a := T (y - x₀)
  have hTw : T (w - x₀) = a - (t * h) • (Pi.single 0 1 : Sp N) - t • T z := by
    simp only [w, a, v, map_sub, map_add, map_smul, hTe]
    module
  rw [hTw]
  have hTz : ‖T z‖ ≤ M * r := by
    calc ‖T z‖ ≤ M * ‖z‖ := (T : Sp N →L[ℝ] Sp N).le_opNorm z
      _ ≤ M * r := by gcongr
  have hg1 : g (a - (t * h) • (Pi.single 0 1 : Sp N) - t • T z) = g (a - t • T z) := by
    rw [hg0, hg0 (a - t • T z)]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  rw [hg1]
  have hg2 : g a - K * (t * (M * r)) ≤ g (a - t • T z) := by
    have := hg.dist_le_mul (a - t • T z) a
    rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at this
    have h3 : (K : ℝ) * (t * ‖T z‖) ≤ K * (t * (M * r)) := by gcongr; exact ht.1
    linarith [neg_abs_le (g (a - t • T z) - g a)]
  have hz0 : -(t * (T z 0)) ≤ t * (M * r) := by
    have : -(T z 0) ≤ ‖T z‖ := (neg_le_abs _).trans (by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (T z) 0)
    have : t * -(T z 0) ≤ t * (M * r) := by gcongr; exact ht.1; linarith
    linarith
  have hcoord : (a - (t * h) • (Pi.single 0 1 : Sp N) - t • T z) 0 =
      a 0 - t * h - t * T z 0 := by simp
  rw [hcoord]
  have hth : t * h = K * (t * (M * r)) + t * (M * r) := by simp only [h]; ring
  linarith [hg2, hz0, ha]

/-! ### Convergence faible + gradients bornés ⇒ convergence forte -/

variable {m : ℕ}

lemma lintegral_indicator_rpow {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) {E : Type*}
    [NormedAddCommGroup E] (f : Sp N → E) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖Ω.indicator f x‖ₑ ^ p = ∫⁻ x in Ω, ‖f x‖ₑ ^ p := by
  rw [← lintegral_indicator hΩ]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ω
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp]

/-- **Convergence forte dans `Lᵖ(Ω)`** pour `Ω` ouvert borné à bord lipschitzien : si `wₙ ⇀ 0`
faiblement, avec `∫_Ω |wₙ| ≤ M` et des gradients faibles bornés dans `Lᵖ(Ω)`, alors
`∫_Ω |wₙ|ᵖ → 0`. -/
theorem tendsto_lintegral_of_weak [NeZero N] {p : ℝ} (hp : 1 ≤ p) {q : ℝ≥0∞}
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hLip : HasLipschitzBoundary Ω) {w : ℕ → Sp N → Tgt m} {g : ℕ → Sp N → Mat m N}
    (hwm : ∀ n, Measurable (w n)) (hw : ∀ n, MemLp (w n) (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) (volume.restrict Ω))
    (hweak : ∀ n, HasWeakGrad Ω (w n) (g n))
    {B : ℝ≥0∞} (hBt : B ≠ ∞) (hB : ∀ n, ∫⁻ x in Ω, ‖g n x‖ₑ ^ p ≤ B)
    {M : ℝ≥0∞} (hMt : M ≠ ∞) (hM : ∀ n, ∫⁻ x in Ω, ‖w n x‖ₑ ≤ M)
    (hwk : WeakLpTendsto q Ω w 0) :
    Tendsto (fun n => ∫⁻ x in Ω, ‖w n x‖ₑ ^ p) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩf : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  set W : ℕ → Sp N → Tgt m := fun n => Ω.indicator (w n)
  set G : ℕ → Sp N → Mat m N := fun n => Ω.indicator (g n)
  have hWm : ∀ n, Measurable (W n) := fun n => (hwm n).indicator hΩm
  have hWL : ∀ n, MemLp (W n) (ENNReal.ofReal p) volume := fun n => by
    exact (memLp_indicator_iff_restrict (f := w n) (μ := volume) (p := ENNReal.ofReal p)
      hΩm).2 (hw n)
  have hGL : ∀ n, MemLp (G n) (ENNReal.ofReal p) volume := fun n => by
    exact (memLp_indicator_iff_restrict (f := g n) (μ := volume) (p := ENNReal.ofReal p)
      hΩm).2 (hg n)
  have hWweak : ∀ n, HasWeakGrad Ω (W n) (G n) := fun n => (hweak n).indicator
  have hGB : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ≤ B := fun n => by
    rw [lintegral_indicator_rpow hΩm _ hp0]; exact hB n
  have hWl : ∀ n, LocallyIntegrable (Ω.indicator (w n)) volume := fun n =>
    (hWL n).locallyIntegrable hP1
  -- recouvrement
  have hch : ∀ x ∈ frontier Ω, ∃ R > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ v : Sp N, ∃ r > 0,
      ‖v‖ + r ≤ s ∧ ∀ y ∈ Ω ∩ ball x R, ∀ z ∈ closedBall (0 : Sp N) r, ∀ t ∈ Icc (0 : ℝ) 1,
        y - t • (v + z) ∈ Ω := by
    intro x hx
    obtain ⟨T, gg, K, U, hU, hgK, hg0, hchart⟩ := hLip x hx
    exact exists_inward_shift T gg K U hU hgK hg0 hchart
  choose! R hR s₀ hs₀ hshift using hch
  have hFc : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht, hcover⟩ := hFc.elim_nhds_subcover (fun x => ball x (R x))
    fun x hx => ball_mem_nhds x (hR x hx)
  set K : Set (Sp N) := closure Ω \ ⋃ x ∈ t, ball x (R x)
  have hKc : IsCompact K := hΩb.isCompact_closure.diff
    (isOpen_biUnion fun x _ => isOpen_ball)
  have hKΩ : K ⊆ Ω := by
    intro x ⟨hxc, hxn⟩
    have : x ∉ frontier Ω := fun hf => hxn (hcover hf)
    have h := (closure_sdiff_frontier Ω) ▸ (show x ∈ closure Ω \ frontier Ω from ⟨hxc, this⟩)
    rwa [hΩo.interior_eq] at h
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open hΩo hKΩ
  -- les morceaux
  set ι := Option t
  set A : ι → Set (Sp N) := fun i => Option.elim i K fun x => Ω ∩ ball (x : Sp N) (R x)
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i; cases i with
    | none => exact hKc.isClosed.measurableSet
    | some x => exact hΩm.inter isOpen_ball.measurableSet
  have hAf : ∀ i, volume (A i) ≠ ∞ := by
    intro i; cases i with
    | none => exact ne_top_of_le_ne_top hΩf (measure_mono hKΩ)
    | some x => exact ne_top_of_le_ne_top hΩf (measure_mono inter_subset_left)
  have hΩA : Ω ⊆ ⋃ i, A i := by
    intro y hy
    by_cases hb : ∃ x ∈ t, y ∈ ball x (R x)
    · obtain ⟨x, hxt, hyx⟩ := hb
      exact mem_iUnion.2 ⟨some ⟨x, hxt⟩, hy, hyx⟩
    · refine mem_iUnion.2 ⟨none, subset_closure hy, ?_⟩
      simp only [mem_iUnion, not_exists] at hb ⊢
      exact fun x hxt hyx => hb x ⟨hxt, hyx⟩
  -- choix de l'échelle
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set J : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  have hJ : J ≠ ∞ := ENNReal.natCast_ne_top _
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hscale : Tendsto (fun s : ℝ => J * ((2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal s ^ p * B)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal s ^ p) (𝓝[>] 0) (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] using this
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const h0 (Or.inr hBt)) (Or.inr h2)) (Or.inr hJ)
    simpa using this
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 < s ∧ s ≤ δ ∧ ∀ x ∈ t, s ≤ s₀ x) ∧
      J * ((2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal s ^ p * B)) < ε := by
    refine Eventually.and ?_ (hscale.eventually (gt_mem_nhds hε))
    have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    refine (e1.and (e2.and
      ((Finset.eventually_all t).2 fun x hx => Ioo_mem_nhdsGT (hs₀ x (ht x hx))))).mono ?_
    rintro s ⟨hs0, hsδ, hsx⟩
    exact ⟨hs0, hsδ.2.le, fun x hx => (hsx x hx).2.le⟩
  obtain ⟨s, ⟨hs0, hsδ, hsx⟩, hsε⟩ := hev.exists
  -- données sur chaque morceau
  have hdata : ∀ i : ι, ∃ v : Sp N, ∃ r > 0, ‖v‖ + r ≤ s ∧ ∀ y ∈ A i,
      ∀ z ∈ closedBall (0 : Sp N) r, ∀ τ ∈ Icc (0 : ℝ) 1, y - τ • (v + z) ∈ Ω := by
    intro i; cases i with
    | none =>
      refine ⟨0, s, hs0, by simp, fun y hy z hz τ hτ => hδΩ ?_⟩
      refine Metric.mem_cthickening_of_dist_le _ y δ K hy ?_
      rw [dist_eq_norm, zero_add, show y - τ • z - y = -(τ • z) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hτ.1]
      rw [mem_closedBall, dist_zero_right] at hz
      calc τ * ‖z‖ ≤ 1 * s := mul_le_mul hτ.2 hz (norm_nonneg _) zero_le_one
        _ ≤ δ := by linarith
    | some x => exact hshift x (ht x x.2) s hs0 (hsx x x.2)
  choose v r hr hvr hseg using hdata
  set η : ι → ContDiffBump (0 : Sp N) := fun i => halfBump (hr i)
  have hηr : ∀ i, (η i).rOut = r i := fun i => rfl
  set TW : ι → ℕ → Sp N → Tgt m := fun i n y =>
    ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] W n) (y - v i)
  have hTWc : ∀ i n, Continuous (TW i n) := fun i n =>
    ((η i).hasCompactSupport_normed (μ := volume)).continuous_convolution_left _
      ((η i).continuous_normed (μ := volume)) (hWl n) |>.comp (continuous_id.sub continuous_const)
  -- borne sur chaque morceau
  have hpiece : ∀ i n, ∫⁻ y in A i, ‖W n y‖ₑ ^ p ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal s ^ p * B + ∫⁻ y in A i, ‖TW i n y‖ₑ ^ p) := by
    intro i n
    have h1 : ∫⁻ y in A i, ‖W n y - TW i n y‖ₑ ^ p ≤ ENNReal.ofReal s ^ p * B := by
      refine (lintegral_sub_conv_translate_le hp hΩo (hWm n) (hWL n) (hGL n) (hWweak n) (η i)
        (v i) (hAm i) (fun y hy z hz τ hτ => hseg i y hy z ((hηr i) ▸ hz) τ hτ)).trans ?_
      gcongr
      · rw [hηr, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (hr i).le]
        exact ENNReal.ofReal_le_ofReal (hvr i)
      · exact hGB n
    calc ∫⁻ y in A i, ‖W n y‖ₑ ^ p
        ≤ ∫⁻ y in A i, (2 : ℝ≥0∞) ^ (p - 1) *
            (‖W n y - TW i n y‖ₑ ^ p + ‖TW i n y‖ₑ ^ p) := by
          refine lintegral_mono fun y => ?_
          calc ‖W n y‖ₑ ^ p ≤ (‖W n y - TW i n y‖ₑ + ‖TW i n y‖ₑ) ^ p := by
                gcongr
                calc ‖W n y‖ₑ = ‖(W n y - TW i n y) + TW i n y‖ₑ := by rw [sub_add_cancel]
                  _ ≤ _ := enorm_add_le _ _
            _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = (2 : ℝ≥0∞) ^ (p - 1) * ((∫⁻ y in A i, ‖W n y - TW i n y‖ₑ ^ p) +
            ∫⁻ y in A i, ‖TW i n y‖ₑ ^ p) := by
          rw [lintegral_const_mul' _ _ h2, lintegral_add_right _
            ((hTWc i n).enorm.measurable.pow_const p)]
      _ ≤ _ := by gcongr
  -- somme
  have hsum : ∀ n, ∫⁻ x in Ω, ‖w n x‖ₑ ^ p ≤
      ∑ i, (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal s ^ p * B + ∫⁻ y in A i, ‖TW i n y‖ₑ ^ p) := by
    intro n
    calc ∫⁻ x in Ω, ‖w n x‖ₑ ^ p = ∫⁻ x in Ω, ‖W n x‖ₑ ^ p :=
          setLIntegral_congr_fun hΩm fun x hx => by simp [W, indicator_of_mem hx]
      _ ≤ ∫⁻ x in ⋃ i, A i, ‖W n x‖ₑ ^ p := lintegral_mono_set hΩA
      _ ≤ ∫⁻ x, ‖W n x‖ₑ ^ p ∂(Measure.sum fun i => volume.restrict (A i)) :=
          lintegral_mono' Measure.restrict_iUnion_le le_rfl
      _ = ∑ i, ∫⁻ y in A i, ‖W n y‖ₑ ^ p := by
          rw [lintegral_sum_measure, tsum_fintype]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hpiece i n
  have hlim : Tendsto (fun n => ∑ i, (2 : ℝ≥0∞) ^ (p - 1) *
      (ENNReal.ofReal s ^ p * B + ∫⁻ y in A i, ‖TW i n y‖ₑ ^ p)) atTop
      (𝓝 (J * ((2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal s ^ p * B)))) := by
    have : Tendsto (fun n => ∑ i : ι, (2 : ℝ≥0∞) ^ (p - 1) *
        (ENNReal.ofReal s ^ p * B + ∫⁻ y in A i, ‖TW i n y‖ₑ ^ p)) atTop
        (𝓝 (∑ _i : ι, (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal s ^ p * B + 0))) := by
      refine tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.const_mul
        (tendsto_const_nhds.add ?_) (Or.inr h2)
      exact tendsto_lintegral_conv_of_weak hΩm hΩf hWl hwk hMt hM (η i) (v i) (hAf i) hp0
    simpa [J, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  filter_upwards [hlim.eventually (gt_mem_nhds hsε)] with n hn
  exact (hsum n).trans hn.le

end Weak

end Det3D2D
