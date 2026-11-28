/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**L'égalité (`DimenSIONalReDuCTIonEqProof`) `𝒵[𝒵W]₀ = 𝒵W₀`** de la preuve du Théorème
`3D-2DTheoremBis` (`Zaff_W0_Zaff`), pour `W` borélienne. Preuve de l'article : on tranche une
fonction de `Aff₀(]−½,½[³)` selon `x₃` ; pour presque tout `x₃`, la tranche est dans
`Aff₀(]−½,½[²)` (`ae_slice_mem_Aff0`), puis Fubini.
-/
import Det3D2D.Section3.ZaffLinear
import Det3D2D.Section3.ExtConst

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-- `Y₃ = Σ₁` pour `Σ = Y₂`. -/
lemma thin_cube : thin (cube 1 (0 : Sp 2)) = cube 1 (0 : Sp 3) := by
  ext y
  simp only [thin, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo, Pi.zero_apply, hor,
    mem_ofPred_eq]
  constructor
  · rintro ⟨h, h2⟩ i
    fin_cases i
    · simpa using h 0
    · simpa using h 1
    · show 0 - 1 / 2 < y 2 ∧ y 2 < 0 + 1 / 2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · intro h
    refine ⟨fun i => h _, ?_⟩
    have := h 2
    constructor <;> linarith [this.1, this.2]

lemma measurePreserving_lift_swap :
    MeasurePreserving (fun q : ℝ × Sp 2 => lift q.2 q.1) volume volume :=
  measurePreserving_lift.comp (Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Sp 2))))

/-- Fubini pour les ensembles négligeables : presque toutes les tranches horizontales d'un
ensemble négligeable sont négligeables. -/
lemma ae_slice_null {A : Set (Sp 3)} (hA : MeasurableSet A) (h0 : volume A = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), volume {x : Sp 2 | lift x t ∈ A} = 0 := by
  have hm : MeasurableSet ((fun q : ℝ × Sp 2 => lift q.2 q.1) ⁻¹' A) :=
    measurePreserving_lift_swap.measurable hA
  have h : volume ((fun q : ℝ × Sp 2 => lift q.2 q.1) ⁻¹' A) = 0 := by
    rw [measurePreserving_lift_swap.measure_preimage hA.nullMeasurableSet, h0]
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm] at h
  filter_upwards [h] with t ht
  exact ht

lemma lipschitzWith_lift_left (t : ℝ) : LipschitzWith 1 (fun x : Sp 2 => lift x t) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [NNReal.coe_one, one_mul, lift_eq_incl12, lift_eq_incl12, dist_add_right]
  calc dist (incl12 x) (incl12 x') = ‖incl12 (x - x')‖ := by rw [dist_eq_norm, map_sub]
    _ ≤ ‖x - x'‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
        fin_cases i <;> simp [incl12] <;> exact norm_le_pi_norm (x - x') _
    _ = dist x x' := (dist_eq_norm _ _).symm

lemma continuous_lift_left (t : ℝ) : Continuous (fun x : Sp 2 => lift x t) :=
  (lipschitzWith_lift_left t).continuous

/-- **Tranches des fonctions affines par morceaux.** Pour `φ ∈ Aff₀(Y₃)` et presque tout
`t ∈ ]−½,½[`, la tranche `x ↦ φ(x,t)` est dans `Aff₀(Y₂)` et son gradient est
`∇φ(x,t)|_{ℝ²}` pour presque tout `x ∈ Y₂`. -/
lemma ae_slice_mem_Aff0 {φ : Sp 3 → Tgt 3} (hφ : φ ∈ Aff0 (cube 1 (0 : Sp 3))) :
    ∀ᵐ t ∂(volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))),
      (fun x => φ (lift x t)) ∈ Aff0 (cube 1 (0 : Sp 2)) ∧
      ∀ᵐ x ∂(volume.restrict (cube 1 (0 : Sp 2))),
        fderiv ℝ (fun x => φ (lift x t)) x = (fderiv ℝ φ (lift x t)).comp incl12 := by
  obtain ⟨K, n, V, ζ, hK, h0, hVo, hVU, hVd, hVf, hVc, hφV⟩ := Aff0.data hφ
  set Y2 : Set (Sp 2) := cube 1 0
  set Y3 : Set (Sp 3) := cube 1 0
  have hY : ∀ x t, t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) → (lift x t ∈ Y3 ↔ x ∈ Y2) := by
    intro x t ht
    change lift x t ∈ cube 1 (0 : Sp 3) ↔ x ∈ cube 1 (0 : Sp 2)
    rw [← thin_cube]
    simp only [mem_Ioo] at ht
    simp only [thin, mem_ofPred_eq, hor_lift, lift_two, mem_Ioo]
    exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  -- tranches négligeables
  have hfr : ∀ i, ∀ᵐ t ∂(volume : Measure ℝ), volume {x : Sp 2 | lift x t ∈ Y3 ∩ frontier (V i)} = 0 :=
    fun i => ae_slice_null ((isOpen_cube 1 0).measurableSet.inter isClosed_frontier.measurableSet)
      (hVf i)
  have hcov : ∀ᵐ t ∂(volume : Measure ℝ), volume {x : Sp 2 | lift x t ∈ Y3 \ ⋃ i, V i} = 0 :=
    ae_slice_null ((isOpen_cube 1 0).measurableSet.diff
      (MeasurableSet.iUnion fun i => (hVo i).measurableSet)) hVc
  have hall := ae_all_iff.2 hfr
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hall,
    ae_restrict_of_ae hcov] with t ht hft hct
  set V' : Fin n → Set (Sp 2) := fun i => {x | lift x t ∈ V i}
  have hd : ∀ i, ∀ x ∈ V' i, HasFDerivAt (fun x => φ (lift x t)) ((ζ i).comp incl12) x :=
    fun i x hx => (hφV i _ hx).comp x (hasFDerivAt_lift_left x t)
  have hcov' : volume (Y2 \ ⋃ i, V' i) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hct
    refine ⟨(hY x t ht).2 hx.1, fun h => hx.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, hi⟩
  have hLip : LipschitzWith (K * 1) (fun x => φ (lift x t)) := hK.comp (lipschitzWith_lift_left t)
  refine ⟨⟨⟨_, hLip⟩, fun x hx => h0 _ fun h => hx ((hY x t ht).1 h),
    ⟨⟨_, hLip.lipschitzOnWith⟩, n, V', fun i => (ζ i).comp incl12,
      fun i => (hVo i).preimage (continuous_lift_left t),
      fun i x hx => (hY x t ht).1 (hVU i hx),
      fun i j hij => (hVd hij).preimage _, fun i => ?_, hcov', hd⟩⟩, ?_⟩
  · refine measure_mono_null (fun x hx => ?_) (hft i)
    exact ⟨(hY x t ht).2 hx.1, (continuous_lift_left t).frontier_preimage_subset _ hx.2⟩
  · have : ∀ᵐ x ∂(volume.restrict Y2), x ∈ ⋃ i, V' i := by
      rw [ae_restrict_iff' (isOpen_cube 1 0).measurableSet]
      refine measure_mono_null (fun x hx => ?_) hcov'
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hx
      exact hx
    filter_upwards [this] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [(hd i x hi).fderiv, (hφV i _ hi).fderiv]

/-- Toute matrice `3×3` est `(H|_{ℝ²} | H e₃)`. -/
lemma aug_comp_incl12 (H : M33) : aug (H.comp incl12) (H e3) = H := by
  have h := scaleGrad_eq_aug 1 H
  have hd : diagScale 1 = ContinuousLinearMap.id ℝ (Sp 3) := by
    ext v i; fin_cases i <;> simp [diagScale]
  rw [scaleGrad, hd, ContinuousLinearMap.comp_id, inv_one, one_smul] at h
  exact h.symm

lemma W0_le_W_aug_add (W : M33 → ℝ≥0∞) (ξ : M32) (ζ : V3) (H : M33) :
    W0 W (ξ + H.comp incl12) ≤ W (aug ξ ζ + H) := by
  conv_rhs => rw [← aug_comp_incl12 H, aug_add]
  exact iInf_le _ _

/-- `𝒵W₀(ξ) ≤ 𝒵W(ξ | ζ)` pour `W` borélienne. -/
lemma Zaff_W0_le_Zaff_aug {W : M33 → ℝ≥0∞} (hW : Measurable W) (ξ : M32) (ζ : V3) :
    Zaff (W0 W) ξ ≤ Zaff W (aug ξ ζ) := by
  simp only [Zaff, Yt]
  refine le_iInf₂ fun φ hφ => ?_
  set I : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2)
  set G : Sp 2 → ℝ → ℝ≥0∞ := fun x t => W (aug ξ ζ + fderiv ℝ φ (lift x t))
  have hGm : Measurable (Function.uncurry G) :=
    hW.comp (measurable_const.add ((measurable_fderiv ℝ φ).comp
      (continuous_lift.comp continuous_swap).measurable))
  have h1 : ∫⁻ y in cube 1 (0 : Sp 3), W (aug ξ ζ + fderiv ℝ φ y) =
      ∫⁻ t in I, ∫⁻ x in cube 1 (0 : Sp 2), G x t := by
    rw [← lintegral_thin' (isOpen_cube 1 0).measurableSet G hGm, thin_cube]
    simp only [G, lift_hor]
  rw [h1]
  calc Yt (fun _ => W0 W) (cube 1 (0 : Sp 2)) ξ = ∫⁻ t in I, Yt (fun _ => W0 W) (cube 1 0) ξ := by
        rw [setLIntegral_const, volume_Ioo_half, mul_one]
    _ ≤ ∫⁻ t in I, ∫⁻ x in cube 1 (0 : Sp 2), G x t := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_slice_mem_Aff0 hφ] with t ⟨hmem, hder⟩
        refine (iInf₂_le _ hmem).trans (lintegral_mono_ae ?_)
        filter_upwards [hder] with x hx
        rw [hx]
        exact W0_le_W_aug_add W ξ ζ _

/-- **(`DimenSIONalReDuCTIonEqProof`) `𝒵[𝒵W]₀ = 𝒵W₀`** pour `W` borélienne. -/
theorem Zaff_W0_Zaff {W : M33 → ℝ≥0∞} (hW : Measurable W) :
    Zaff (W0 (Zaff W)) = Zaff (W0 W) := by
  refine le_antisymm (Zaff_mono fun ξ => iInf_mono fun ζ => Zaff_le W _) ?_
  have h : Zaff (W0 W) ≤ W0 (Zaff W) := fun ξ =>
    le_iInf fun ζ => Zaff_W0_le_Zaff_aug hW ξ ζ
  intro ξ
  calc Zaff (W0 W) ξ = Zaff (Zaff (W0 W)) ξ := (Zaff_Zaff _ ξ).symm
    _ ≤ Zaff (W0 (Zaff W)) ξ := Zaff_mono h ξ

end Sec3

end Det3D2D
