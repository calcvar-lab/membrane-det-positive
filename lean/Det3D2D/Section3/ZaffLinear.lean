/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**`𝒵` et les changements de variables linéaires** (outil pour le Théorème `3D-2DTheoremBis`) :
pour `T : ℝᴺ ≃ ℝᴺ` linéaire, `𝒵[W(· ∘ T)](G) = 𝒵W(G ∘ T)` (`Zaff_comp_clm`). On transporte
`Aff₀(Y)` par `φ ↦ φ ∘ T⁻¹` (`comp_mem_Aff0`) et on utilise l'indépendance de `𝒵` par rapport
au domaine (`Zaff_le_normalized_Yt`).
-/
import Det3D2D.Section3.AmpleTheorem

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {N m : ℕ}

/-- Le transport `φ ↦ φ ∘ S` préserve `Aff₀` (domaine `S⁻¹(U)`). -/
lemma comp_mem_Aff0 (S : Sp N ≃L[ℝ] Sp N) {U : Set (Sp N)} {φ : Sp N → Tgt m}
    (hφ : φ ∈ Aff0 U) : (fun x => φ (S x)) ∈ Aff0 (S ⁻¹' U) := by
  obtain ⟨K, n, V, ζ, hK, h0, hVo, hVU, hVd, hVf, hVc, hφV⟩ := Aff0.data hφ
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, ∀ A, volume (S ⁻¹' A) = c * volume A :=
    ⟨_, fun A => Measure.addHaar_preimage_continuousLinearEquiv volume S A⟩
  have hnull : ∀ A : Set (Sp N), volume A = 0 → volume (S ⁻¹' A) = 0 :=
    fun A hA => by rw [hc, hA, mul_zero]
  have hLip : LipschitzWith (K * ‖(S : Sp N →L[ℝ] Sp N)‖₊) (fun x => φ (S x)) :=
    hK.comp (S : Sp N →L[ℝ] Sp N).lipschitz
  refine ⟨⟨_, hLip⟩, fun x hx => h0 _ hx, ⟨⟨_, hLip.lipschitzOnWith⟩, n,
    (fun i => S ⁻¹' V i), fun i => (ζ i).comp (S : Sp N →L[ℝ] Sp N),
    fun i => (hVo i).preimage S.continuous, fun i => preimage_mono (hVU i),
    fun i j hij => (hVd hij).preimage _, fun i => ?_, ?_,
    fun i x hx => (hφV i (S x) hx).comp x S.hasFDerivAt⟩⟩
  · have hfr : frontier (S ⁻¹' V i) = S ⁻¹' frontier (V i) :=
      (S.toHomeomorph.preimage_frontier (V i)).symm
    show volume (S ⁻¹' U ∩ frontier (S ⁻¹' V i)) = 0
    rw [hfr, ← preimage_inter]
    exact hnull _ (hVf i)
  · rw [← preimage_iUnion, ← preimage_sdiff]
    exact hnull _ hVc

/-- `𝒵[W(· ∘ T)](G) ≤ 𝒵W(G ∘ T)`. -/
lemma Zaff_comp_clm_le (T : Sp N ≃L[ℝ] Sp N) (W : Mat m N → ℝ≥0∞) (G : Mat m N) :
    Zaff (fun H => W (H.comp (T : Sp N →L[ℝ] Sp N))) G ≤
      Zaff W (G.comp (T : Sp N →L[ℝ] Sp N)) := by
  set S : Sp N ≃L[ℝ] Sp N := T.symm
  set Tl : Sp N →L[ℝ] Sp N := (T : Sp N →L[ℝ] Sp N)
  set D : Set (Sp N) := S ⁻¹' cube 1 0
  -- la mesure image
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, Measure.map S volume = c • volume :=
    ⟨_, Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := ((S : Sp N →L[ℝ] Sp N) : Sp N →ₗ[ℝ] Sp N))
      (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero⟩
  have hvolD : volume D = c := by
    have h := congrArg (fun μ : Measure (Sp N) => μ (cube 1 0)) hc
    simp only [Measure.smul_apply, smul_eq_mul, volume_cube, ENNReal.ofReal_one, one_pow,
      mul_one] at h
    rw [← h, Measure.map_apply S.continuous.measurable (isOpen_cube 1 0).measurableSet]
  have hDo : IsOpen D := (isOpen_cube 1 0).preimage S.continuous
  have hDne : D.Nonempty := ⟨0, by simp only [D, mem_preimage, map_zero, cube, Set.mem_pi, mem_univ, Pi.zero_apply, mem_Ioo, true_implies]; intro i; norm_num⟩
  have hDb : Bornology.IsBounded D := by
    have : D = T '' cube 1 0 := (T.image_eq_preimage_symm _).symm
    rw [this]
    exact (T : Sp N →L[ℝ] Sp N).lipschitz.isBounded_image (isBounded_cube 1 0)
  have hDf : volume (frontier D) = 0 := by
    have hfr : frontier D = S ⁻¹' frontier (cube 1 0) :=
      (S.toHomeomorph.preimage_frontier _).symm
    rw [hfr]
    rw [← Measure.map_apply S.continuous.measurable (isClosed_frontier.measurableSet), hc]
    simp [volume_frontier_cube]
  have hc0 : c ≠ 0 := by
    rw [← hvolD]; exact (volume_pos_of_isOpen_nonempty hDo hDne).ne'
  have hct : c ≠ ⊤ := by rw [← hvolD]; exact hDb.measure_lt_top.ne
  -- changement de variables
  have hcv : ∀ F : Sp N → ℝ≥0∞, ∫⁻ x in D, F (S x) = c * ∫⁻ y in cube 1 0, F y := by
    intro F
    have h1 : ∫⁻ y in cube 1 0, F y ∂(Measure.map S volume) = c * ∫⁻ y in cube 1 0, F y := by
      rw [hc, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    rw [← h1]
    have h2 := S.toHomeomorph.toMeasurableEquiv.restrict_map (μ := volume) (cube 1 0)
    have h3 : ∫⁻ y in cube 1 0, F y ∂(Measure.map S volume) =
        ∫⁻ y, F y ∂((Measure.map S.toHomeomorph.toMeasurableEquiv volume).restrict
          (cube 1 0)) := rfl
    rw [h3, h2, lintegral_map_equiv]
    rfl
  have hYt : Yt (fun _ => fun H => W (H.comp Tl)) D G ≤ c * Zaff W (G.comp Tl) := by
    simp only [Zaff, Yt]
    rw [ENNReal.mul_iInf_of_ne hc0 hct]
    refine le_iInf fun φ => ?_
    rw [ENNReal.mul_iInf_of_ne hc0 hct]
    refine le_iInf fun hφ => ?_
    have hψ := comp_mem_Aff0 S hφ
    refine (iInf₂_le (fun x => φ (S x)) hψ).trans (le_of_eq ?_)
    rw [← hcv (fun y => W (G.comp Tl + fderiv ℝ φ y))]
    refine setLIntegral_congr_fun hDo.measurableSet fun x _ => ?_
    have hd : fderiv ℝ (fun x => φ (S x)) x = (fderiv ℝ φ (S x)).comp (S : Sp N →L[ℝ] Sp N) :=
      S.comp_right_fderiv
    simp only [hd]
    congr 1
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
    congr 1
    have : (S : Sp N →L[ℝ] Sp N).comp Tl = ContinuousLinearMap.id ℝ (Sp N) := by
      ext v; simp [S, Tl]
    rw [this, ContinuousLinearMap.comp_id]
  calc Zaff (fun H => W (H.comp Tl)) G
      ≤ (volume D)⁻¹ * Yt (fun _ => fun H => W (H.comp Tl)) D G :=
        Zaff_le_normalized_Yt _ hDo hDb hDne hDf G
    _ ≤ c⁻¹ * (c * Zaff W (G.comp Tl)) := by rw [hvolD]; gcongr
    _ = Zaff W (G.comp Tl) := ENNReal.inv_mul_cancel_left hc0 hct

/-- **`𝒵[W(· ∘ T)](G) = 𝒵W(G ∘ T)`.** -/
theorem Zaff_comp_clm (T : Sp N ≃L[ℝ] Sp N) (W : Mat m N → ℝ≥0∞) (G : Mat m N) :
    Zaff (fun H => W (H.comp (T : Sp N →L[ℝ] Sp N))) G =
      Zaff W (G.comp (T : Sp N →L[ℝ] Sp N)) := by
  refine le_antisymm (Zaff_comp_clm_le T W G) ?_
  have h := Zaff_comp_clm_le T.symm (fun H => W (H.comp (T : Sp N →L[ℝ] Sp N)))
    (G.comp (T : Sp N →L[ℝ] Sp N))
  have hid : ∀ H : Mat m N, (H.comp (T.symm : Sp N →L[ℝ] Sp N)).comp
      (T : Sp N →L[ℝ] Sp N) = H := fun H => by ext v; simp
  have hid' : (G.comp (T : Sp N →L[ℝ] Sp N)).comp (T.symm : Sp N →L[ℝ] Sp N) = G := by
    ext v; simp
  simp only [hid] at h
  rwa [hid'] at h

end Sec3

end Det3D2D
