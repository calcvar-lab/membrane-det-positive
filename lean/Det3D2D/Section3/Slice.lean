/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Tranches des fonctions de Sobolev** (utilisé dans la preuve de la Proposition `det>0Prop1`,
« `φ_ε^{x₃}(x) := φ̂_ε(x, x₃)` est dans `W^{1,p}(Σ;ℝ³)` ») : si `g` est un gradient faible de `w`
sur `Σ₁ = Σ × ]-1/2,1/2[`, alors pour presque tout `x₃`, la tranche `x ↦ w(x, x₃)` a pour gradient
faible sur `Σ` la partie horizontale `x ↦ g(x, x₃) ∘ ι` de `g` (`ι x = (x, 0)`).

Preuve : pour `ψ` test sur `Σ` et `χ` test sur `]-1/2,1/2[`, on teste avec `Ψ(y) = χ(y₃) ψ(y₁,y₂)`,
on applique Fubini puis le lemme fondamental du calcul des variations en `x₃`
(`ae_tranche_identity`) ; on passe ensuite de `ψ` fixée à toutes les `ψ` par une famille
dénombrable dense en norme `C¹` (séparabilité de `C(ℝ², ℝ × L(ℝ²,ℝ))`).
-/
import Det3D2D.Section3.RecoverySequence
import Det3D2D.Weak.Density
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Inclusion horizontale et découpage -/

/-- `ι : ℝ² → ℝ³`, `x ↦ (x, 0)`. -/
noncomputable def incl12 : Sp 2 →L[ℝ] Sp 3 :=
  ContinuousLinearMap.pi fun i : Fin 3 =>
    if h : (i : ℕ) < 2 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) ⟨i, h⟩
    else 0

lemma incl12_apply (x : Sp 2) : incl12 x = lift x 0 := by
  funext i
  fin_cases i <;> simp [incl12, lift, Fin.snoc]

lemma hor_incl12 (x : Sp 2) : hor (incl12 x) = x := by rw [incl12_apply, hor_lift]

lemma incl12_two (x : Sp 2) : incl12 x 2 = 0 := by rw [incl12_apply, lift_two]

lemma proj12_eq_hor (y : Sp 3) : proj12 y = hor y := rfl

lemma splitE_lift (x : Sp 2) (t : ℝ) : splitE (lift x t) = (t, x) := by
  rw [splitE_apply, lift_two, hor_lift]

lemma splitE_symm_apply (z : ℝ × Sp 2) : splitE.symm z = lift z.2 z.1 := by
  rw [MeasurableEquiv.symm_apply_eq, splitE_lift]

lemma lift_hor (y : Sp 3) : lift (hor y) (y 2) = y := by
  have := splitE_symm_apply (splitE y)
  rw [MeasurableEquiv.symm_apply_apply, splitE_apply] at this
  exact this.symm

lemma continuous_lift : Continuous fun z : ℝ × Sp 2 => lift z.2 z.1 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [lift, Fin.snoc]; simp; fun_prop
  · simp only [lift, Fin.snoc]; simp; fun_prop
  · simp only [lift, Fin.snoc]; simp; fun_prop

lemma measurePreserving_splitE_symm : MeasurePreserving splitE.symm volume volume :=
  measurePreserving_splitE.symm _

lemma splitE_symm_preimage_thin (S : Set (Sp 2)) :
    splitE.symm ⁻¹' thin S = Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ S := by
  rw [thin_eq_preimage, ← preimage_comp]
  simp

/-- Intégrabilité de `w ∘ lift` sur `]-1/2,1/2[ × Σ`. -/
lemma integrableOn_comp_lift {E : Type*} [NormedAddCommGroup E] {S : Set (Sp 2)}
    {w : Sp 3 → E} (hw : IntegrableOn w (thin S)) :
    Integrable (fun z : ℝ × Sp 2 => w (lift z.2 z.1))
      ((volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict S)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have h := (measurePreserving_splitE_symm.integrableOn_comp_preimage
    splitE.symm.measurableEmbedding (f := w) (s := thin S)).2 hw
  rw [splitE_symm_preimage_thin] at h
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp [splitE_symm_apply]

/-! ### Fonction test produit `Ψ(y) = χ(y₃) ψ(y₁, y₂)` -/

/-- `Ψ = (χ ∘ y₃) · (ψ ∘ hor)`. -/
noncomputable def testProd (χ : ℝ → ℝ) (ψ : Sp 2 → ℝ) (y : Sp 3) : ℝ := χ (y 2) * ψ (hor y)

lemma hasFDerivAt_testProd {χ : ℝ → ℝ} {ψ : Sp 2 → ℝ} (hχ : Differentiable ℝ χ)
    (hψ : Differentiable ℝ ψ) (y : Sp 3) :
    HasFDerivAt (testProd χ ψ)
      (χ (y 2) • (fderiv ℝ ψ (hor y)).comp proj12 +
        ψ (hor y) • (fderiv ℝ χ (y 2)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) y := by
  have h1 : HasFDerivAt (fun y : Sp 3 => χ (y 2)) ((fderiv ℝ χ (y 2)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) y :=
    (hχ (y 2)).hasFDerivAt.comp y (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Sp 3 => ψ (hor y)) ((fderiv ℝ ψ (hor y)).comp proj12) y :=
    (hψ (hor y)).hasFDerivAt.comp y proj12.hasFDerivAt
  exact h1.mul h2

lemma fderiv_testProd_incl12 {χ : ℝ → ℝ} {ψ : Sp 2 → ℝ} (hχ : Differentiable ℝ χ)
    (hψ : Differentiable ℝ ψ) (y : Sp 3) (v : Sp 2) :
    fderiv ℝ (testProd χ ψ) y (incl12 v) = χ (y 2) * fderiv ℝ ψ (hor y) v := by
  rw [(hasFDerivAt_testProd hχ hψ y).fderiv]
  simp [proj12_eq_hor, hor_incl12, incl12_two]

lemma contDiff_testProd {χ : ℝ → ℝ} {ψ : Sp 2 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : ContDiff ℝ (⊤ : ℕ∞) (testProd χ ψ) :=
  (hχ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff).mul
    (hψ.comp proj12.contDiff)

/-- Le compact `lift (supp χ × supp ψ)`. -/
lemma testProd_support_subset (χ : ℝ → ℝ) (ψ : Sp 2 → ℝ) :
    Function.support (testProd χ ψ) ⊆
      (fun z : ℝ × Sp 2 => lift z.2 z.1) '' (tsupport χ ×ˢ tsupport ψ) := by
  intro y hy
  refine ⟨(y 2, hor y), ⟨?_, ?_⟩, lift_hor y⟩
  · exact subset_tsupport _ (left_ne_zero_of_mul hy)
  · exact subset_tsupport _ (right_ne_zero_of_mul hy)

lemma hasCompactSupport_testProd {χ : ℝ → ℝ} {ψ : Sp 2 → ℝ} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) : HasCompactSupport (testProd χ ψ) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hχ.isCompact.prod hψ.isCompact).image continuous_lift) (testProd_support_subset χ ψ)

lemma tsupport_testProd_subset {χ : ℝ → ℝ} {ψ : Sp 2 → ℝ} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) {S : Set (Sp 2)} (hχI : tsupport χ ⊆ Ioo (-1 / 2 : ℝ) (1 / 2))
    (hψS : tsupport ψ ⊆ S) : tsupport (testProd χ ψ) ⊆ thin S := by
  have hK := (hχ.isCompact.prod hψ.isCompact).image continuous_lift
  refine (closure_minimal (testProd_support_subset χ ψ) hK.isClosed).trans ?_
  rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
  exact ⟨by simp only [hor_lift]; exact hψS hz2, by simp only [lift_two]; exact hχI hz1⟩

/-! ### Identité de Green sur presque toutes les tranches, à `ψ` et `v` fixés -/

lemma exists_bound_fderiv_apply {N : ℕ} {f : Sp N → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (v : Sp N) : ∃ C, ∀ y, ‖fderiv ℝ f y v‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support (hfc.fderiv (𝕜 := ℝ))
  exact ⟨C * ‖v‖, fun y => ((fderiv ℝ f y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))⟩

lemma continuous_fderiv_apply {N : ℕ} {f : Sp N → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : Sp N) :
    Continuous fun y => fderiv ℝ f y v :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Produit borné × intégrable sur `U`, nul hors de `U`. -/
lemma integrable_smul_of_integrableOn {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set α} {f : α → E} (hf : IntegrableOn f U μ)
    {c : α → ℝ} (hc : AEStronglyMeasurable c μ) {C : ℝ} (hC : ∀ y, ‖c y‖ ≤ C)
    (hcU : ∀ y ∉ U, c y = 0) : Integrable (fun y => c y • f y) μ := by
  have h : IntegrableOn (fun y => c y • f y) U μ :=
    hf.bdd_smul C hc.restrict (Eventually.of_forall hC)
  exact h.integrable_of_forall_notMem_eq_zero fun y hy => by simp [hcU y hy]

/-- **Identité de Green sur presque toutes les tranches** (pour `ψ` et `v` fixés). -/
theorem ae_slice_identity {m : ℕ} {S : Set (Sp 2)}
    {w : Sp 3 → Tgt m} {g : Sp 3 → Mat m 3} (hw : IntegrableOn w (thin S))
    (hg : IntegrableOn g (thin S)) (hweak : HasWeakGrad (thin S) w g)
    {ψ : Sp 2 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ S) (v : Sp 2) :
    ∀ᵐ t ∂(volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))),
      ∫ x in S, (fderiv ℝ ψ x v • w (lift x t) + ψ x • g (lift x t) (incl12 v)) = 0 := by
  set I : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2) with hI
  set ν : Measure (ℝ × Sp 2) := (volume.restrict I).prod (volume.restrict S)
  set G : ℝ × Sp 2 → Tgt m := fun z =>
    fderiv ℝ ψ z.2 v • w (lift z.2 z.1) + ψ z.2 • g (lift z.2 z.1) (incl12 v) with hGdef
  obtain ⟨C1, hC1⟩ := exists_bound_fderiv_apply hψ hψc v
  obtain ⟨C2, hC2⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hW' := integrableOn_comp_lift hw
  have hg' : Integrable (fun z : ℝ × Sp 2 => g (lift z.2 z.1) (incl12 v)) ν :=
    (ContinuousLinearMap.apply ℝ (Tgt m) (incl12 v)).integrable_comp (integrableOn_comp_lift hg)
  have hG : Integrable G ν := by
    refine Integrable.add ?_ ?_
    · exact hW'.bdd_smul C1 ((continuous_fderiv_apply hψ v).comp
        continuous_snd).aestronglyMeasurable (Eventually.of_forall fun z => hC1 z.2)
    · exact hg'.bdd_smul C2 (hψ.continuous.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun z => hC2 z.2)
  set F : ℝ → Tgt m := fun t => ∫ x, G (t, x) ∂(volume.restrict S) with hFdef
  have hF : Integrable F (volume.restrict I) := hG.integral_prod_left
  have hzero : ∀ᵐ t ∂volume, t ∈ I → F t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (s := I) hF) fun χ hχ hχc hχI => ?_
    have hχ' : ContDiff ℝ (⊤ : ℕ∞) χ := hχ.of_le (by exact_mod_cast le_top)
    obtain ⟨C3, hC3⟩ := hχ.continuous.bounded_above_of_compact_support hχc
    set Ψ := testProd χ ψ
    have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_testProd hχ' hψ
    have hΨc : HasCompactSupport Ψ := hasCompactSupport_testProd hχc hψc
    have hΨS : tsupport Ψ ⊆ thin S := tsupport_testProd_subset hχc hψc hχI hψS
    have hχG : Integrable (fun z : ℝ × Sp 2 => χ z.1 • G z) ν :=
      hG.bdd_smul C3 (hχ.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun z => hC3 z.1)
    -- le côté `3D`
    have hpt : ∀ y : Sp 3, χ (y 2) • G (y 2, hor y) =
        fderiv ℝ Ψ y (incl12 v) • w y + Ψ y • g y (incl12 v) := by
      intro y
      rw [fderiv_testProd_incl12 (hχ'.differentiable (by simp)) (hψ.differentiable (by simp))]
      simp only [hGdef, lift_hor, smul_add, smul_smul, Ψ, testProd]
    have hd0 : ∀ y ∉ thin S, fderiv ℝ Ψ y (incl12 v) = 0 := fun y hy => by
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hy (hΨS h)]; rfl
    have hΨ0 : ∀ y ∉ thin S, Ψ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hΨS h)
    obtain ⟨C4, hC4⟩ := exists_bound_fderiv_apply hΨ hΨc (incl12 v)
    obtain ⟨C5, hC5⟩ := hΨ.continuous.bounded_above_of_compact_support hΨc
    have hi1 : Integrable (fun y => fderiv ℝ Ψ y (incl12 v) • w y) volume :=
      integrable_smul_of_integrableOn hw (continuous_fderiv_apply hΨ _).aestronglyMeasurable hC4
        hd0
    have hi2 : Integrable (fun y => Ψ y • g y (incl12 v)) volume :=
      integrable_smul_of_integrableOn
        ((ContinuousLinearMap.apply ℝ (Tgt m) (incl12 v)).integrable_comp hg)
        hΨ.continuous.aestronglyMeasurable hC5 hΨ0
    have h3 := hweak Ψ hΨ hΨc hΨS (incl12 v)
    calc ∫ t, χ t • F t
        = ∫ t in I, χ t • F t := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
          rw [image_eq_zero_of_notMem_tsupport fun h => ht (hχI h), zero_smul]
      _ = ∫ t in I, ∫ x, χ t • G (t, x) ∂(volume.restrict S) := by
          simp_rw [hFdef, integral_smul]
      _ = ∫ z, χ z.1 • G z ∂ν := (integral_prod _ hχG).symm
      _ = ∫ z in I ×ˢ S, χ z.1 • G z := by simp only [ν]; rw [Measure.prod_restrict, Measure.volume_eq_prod]
      _ = ∫ y in thin S, χ (y 2) • G (y 2, hor y) := by
          rw [← measurePreserving_splitE.setIntegral_preimage_emb splitE.measurableEmbedding
            (fun z : ℝ × Sp 2 => χ z.1 • G z) (I ×ˢ S), ← thin_eq_preimage]
          simp only [splitE_apply]
      _ = ∫ y, (fderiv ℝ Ψ y (incl12 v) • w y + Ψ y • g y (incl12 v)) := by
          simp_rw [hpt]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          rw [hd0 y hy, hΨ0 y hy, zero_smul, zero_smul, add_zero]
      _ = 0 := by rw [integral_add hi1 hi2, h3, neg_add_cancel]
  have hzero' : ∀ᵐ t ∂(volume.restrict I), F t = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).2 hzero
  filter_upwards [hzero'] with t ht
  exact ht

/-! ### Famille dénombrable dense de fonctions test -/

/-- Les fonctions test à support dans `K`. -/
def testSet (K : Set (Sp 2)) : Set (Sp 2 → ℝ) :=
  {ψ | ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ K}

/-- Le `1`-jet `x ↦ (ψ(x), ∇ψ(x))`, élément de `C(ℝ², ℝ × L(ℝ²,ℝ))`. -/
noncomputable def jet (ψ : Sp 2 → ℝ) : C(Sp 2, ℝ × (Sp 2 →L[ℝ] ℝ)) :=
  haveI := Classical.propDecidable
  if h : ContDiff ℝ (⊤ : ℕ∞) ψ then
    ⟨fun x => (ψ x, fderiv ℝ ψ x), h.continuous.prodMk (h.continuous_fderiv (by simp))⟩
  else 0

lemma jet_apply {ψ : Sp 2 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Sp 2) :
    jet ψ x = (ψ x, fderiv ℝ ψ x) := by
  simp [jet, h]

/-- **Famille dénombrable dense en norme `C¹`** des fonctions test à support dans un compact. -/
theorem exists_dense_testSeq {K : Set (Sp 2)} (hK : IsCompact K) :
    ∃ s : ℕ → Sp 2 → ℝ, (∀ k, s k ∈ testSet K) ∧ ∀ ψ ∈ testSet K, ∃ φ : ℕ → ℕ,
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖s (φ n) x - ψ x‖ < ε ∧
        ‖fderiv ℝ (s (φ n)) x - fderiv ℝ ψ x‖ < ε := by
  set A : Set C(Sp 2, ℝ × (Sp 2 →L[ℝ] ℝ)) := jet '' testSet K
  have h0 : (0 : Sp 2 → ℝ) ∈ testSet K :=
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  have : Nonempty A := ⟨⟨jet 0, 0, h0, rfl⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq A
  have hsel : ∀ k, ∃ ψ ∈ testSet K, jet ψ = (u k : C(Sp 2, ℝ × (Sp 2 →L[ℝ] ℝ))) :=
    fun k => (u k).2
  choose s hs hsj using hsel
  refine ⟨s, hs, fun ψ hψ => ?_⟩
  have hmem : (⟨jet ψ, ψ, hψ, rfl⟩ : A) ∈ closure (range u) := by
    rw [hu.closure_range]; trivial
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose φ hφ using hx
  refine ⟨φ, fun ε hε => ?_⟩
  have hT : Tendsto (fun n => jet (s (φ n))) atTop (𝓝 (jet ψ)) := by
    have := (continuous_subtype_val.tendsto _).comp hlim
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, ← hφ n, hsj]
  have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hT) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hU
  filter_upwards [hU ε hε] with n hn
  intro y
  obtain ⟨hsn, -, hsnK⟩ := hs (φ n)
  by_cases hy : y ∈ K
  · have h := hn y hy
    rw [jet_apply hψ.1, jet_apply hsn, dist_comm, Prod.dist_eq] at h
    exact ⟨by rw [← dist_eq_norm]; exact (le_max_left _ _).trans_lt h,
      by rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt h⟩
  · have h1 : y ∉ tsupport (s (φ n)) := fun h => hy (hsnK h)
    have h2 : y ∉ tsupport ψ := fun h => hy (hψ.2.2 h)
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      fderiv_of_notMem_tsupport (𝕜 := ℝ) h1, fderiv_of_notMem_tsupport (𝕜 := ℝ) h2]
    simpa using hε

/-- Un compact de l'ouvert `Ω` est contenu dans un `K_j` de l'exhaustion. -/
lemma exists_exhaust_superset {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) {C : Set (Sp 2)}
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) : ∃ j, C ⊆ Weak.exhaust Ω j := by
  obtain ⟨δ, hδ, hδC⟩ := hC.exists_cthickening_subset_open hΩ hCΩ
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt (1 / δ)
  obtain ⟨j₂, hj₂⟩ := exists_nat_ge R
  refine ⟨max j₁ j₂, fun x hx => ⟨fun hth => ?_, ?_⟩⟩
  · obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.1 hth
    have hlt : 1 / ((max j₁ j₂ : ℕ) + 1 : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hj₁
      have : (j₁ : ℝ) ≤ (max j₁ j₂ : ℕ) := by exact_mod_cast le_max_left _ _
      nlinarith
    exact hz (hδC (Metric.mem_cthickening_of_dist_le z x δ C hx
      (by rw [dist_comm]; exact (hdz.trans hlt).le)))
  · have := hR hx
    rw [Metric.mem_closedBall] at this ⊢
    have : (j₂ : ℝ) ≤ (max j₁ j₂ : ℕ) := by exact_mod_cast le_max_right _ _
    linarith

lemma tendsto_clm_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℕ → E →L[ℝ] F} {A₀ : E →L[ℝ] F}
    {a : ℕ → E} {a₀ : E} (hA : Tendsto A atTop (𝓝 A₀)) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n => A n (a n)) atTop (𝓝 (A₀ a₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (A₀, a₀)).comp (hA.prodMk_nhds ha)

/-! ### Les tranches sont dans `W^{1,1}_loc`, de gradient la partie horizontale -/

/-- **Tranches d'une fonction faiblement dérivable.** Si `g` est un gradient faible de `w` sur
`Σ₁`, avec `w, g` intégrables sur `Σ₁`, alors pour presque tout `x₃ ∈ ]-1/2,1/2[`, la tranche
`x ↦ w(x, x₃)` est intégrable sur `Σ` et a pour gradient faible `x ↦ g(x, x₃) ∘ ι`. -/
theorem ae_hasWeakGrad_slice {m : ℕ} {S : Set (Sp 2)} (hS : IsOpen S)
    {w : Sp 3 → Tgt m} {g : Sp 3 → Mat m 3} (hw : IntegrableOn w (thin S))
    (hg : IntegrableOn g (thin S)) (hweak : HasWeakGrad (thin S) w g) :
    ∀ᵐ t ∂(volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))),
      IntegrableOn (fun x => w (lift x t)) S ∧ IntegrableOn (fun x => g (lift x t)) S ∧
        HasWeakGrad S (fun x => w (lift x t)) (fun x => (g (lift x t)).comp incl12) := by
  have hdense := fun j => exists_dense_testSeq (Weak.isCompact_exhaust S j)
  choose s hs hsd using hdense
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Sp 2)
  have hid : ∀ j k l, ∀ᵐ t ∂(volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))),
      ∫ x in S, (fderiv ℝ (s j k) x (d l) • w (lift x t) +
        s j k x • g (lift x t) (incl12 (d l))) = 0 := fun j k l =>
    ae_slice_identity hw hg hweak (hs j k).1 (hs j k).2.1
      ((hs j k).2.2.trans (Weak.exhaust_subset S j)) (d l)
  have hall := ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun l => hid j k l
  have hiw := (integrableOn_comp_lift hw).prod_right_ae
  have hig := (integrableOn_comp_lift hg).prod_right_ae
  filter_upwards [hall, hiw, hig] with t ht htw htg
  refine ⟨htw, htg, fun ψ hψ hψc hψS v => ?_⟩
  set wt : Sp 2 → Tgt m := fun x => w (lift x t)
  set gt : Sp 2 → Mat m 3 := fun x => g (lift x t)
  obtain ⟨j, hj⟩ := exists_exhaust_superset hS hψc.isCompact hψS
  obtain ⟨φ, hφ⟩ := hsd j ψ ⟨hψ, hψc, hj⟩
  have hmem : v ∈ closure (range d) := by rw [hd.closure_range]; trivial
  obtain ⟨vs, hvs, hvlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose ℓ hℓ using hvs
  set F : ℕ → Sp 2 → Tgt m := fun n x =>
    fderiv ℝ (s j (φ n)) x (vs n) • wt x + s j (φ n) x • gt x (incl12 (vs n))
  set F₀ : Sp 2 → Tgt m := fun x => fderiv ℝ ψ x v • wt x + ψ x • gt x (incl12 v)
  have hF0 : ∀ n, ∫ x in S, F n x = 0 := fun n => by
    have := ht j (φ n) (ℓ n)
    rwa [hℓ n] at this
  -- bornes uniformes
  obtain ⟨C1, hC1⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv (𝕜 := ℝ))
  obtain ⟨C2, hC2⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  set bound : Sp 2 → ℝ := fun x =>
    (C1 + 1) * (‖v‖ + 1) * ‖wt x‖ + (C2 + 1) * (‖incl12‖ * (‖v‖ + 1)) * ‖gt x‖
  have hbound_int : Integrable bound (volume.restrict S) :=
    (htw.norm.const_mul _).add (htg.norm.const_mul _)
  have hvb : ∀ᶠ n in atTop, ‖vs n‖ < ‖v‖ + 1 :=
    (hvlim.norm).eventually (gt_mem_nhds (lt_add_one _))
  have hFb : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume.restrict S), ‖F n x‖ ≤ bound x := by
    filter_upwards [hφ 1 one_pos, hvb] with n hn hvn
    refine Eventually.of_forall fun x => ?_
    have h1 : ‖fderiv ℝ (s j (φ n)) x‖ ≤ C1 + 1 := by
      have := norm_le_norm_add_norm_sub' (fderiv ℝ (s j (φ n)) x) (fderiv ℝ ψ x)
      linarith [(hn x).2, hC1 x, norm_sub_rev (fderiv ℝ (s j (φ n)) x) (fderiv ℝ ψ x)]
    have h2 : ‖s j (φ n) x‖ ≤ C2 + 1 := by
      have := norm_le_norm_add_norm_sub' (s j (φ n) x) (ψ x)
      linarith [(hn x).1, hC2 x, norm_sub_rev (s j (φ n) x) (ψ x)]
    have hC1' : 0 ≤ C1 + 1 := by linarith [hC1 x, norm_nonneg (fderiv ℝ ψ x)]
    have hC2' : 0 ≤ C2 + 1 := by linarith [hC2 x, norm_nonneg (ψ x)]
    calc ‖F n x‖ ≤ ‖fderiv ℝ (s j (φ n)) x (vs n) • wt x‖ +
          ‖s j (φ n) x • gt x (incl12 (vs n))‖ := norm_add_le _ _
      _ ≤ (C1 + 1) * (‖v‖ + 1) * ‖wt x‖ + (C2 + 1) * (‖incl12‖ * (‖v‖ + 1)) * ‖gt x‖ := by
          rw [norm_smul, norm_smul]
          have e1 : ‖fderiv ℝ (s j (φ n)) x (vs n)‖ ≤ (C1 + 1) * (‖v‖ + 1) :=
            ((fderiv ℝ (s j (φ n)) x).le_opNorm _).trans (by gcongr)
          have e2 : ‖gt x (incl12 (vs n))‖ ≤ (‖incl12‖ * (‖v‖ + 1)) * ‖gt x‖ := by
            calc ‖gt x (incl12 (vs n))‖ ≤ ‖gt x‖ * ‖incl12 (vs n)‖ := (gt x).le_opNorm _
              _ ≤ ‖gt x‖ * (‖incl12‖ * (‖v‖ + 1)) := by
                  gcongr
                  exact (incl12.le_opNorm _).trans (by gcongr)
              _ = (‖incl12‖ * (‖v‖ + 1)) * ‖gt x‖ := mul_comm _ _
          have e3 := mul_le_mul e1 (le_refl ‖wt x‖) (norm_nonneg _) (by positivity)
          have e4 := mul_le_mul h2 e2 (norm_nonneg _) hC2'
          rw [mul_assoc (C2 + 1)]
          exact add_le_add e3 e4
  have hFm : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) (volume.restrict S) :=
    Eventually.of_forall fun n =>
      (((continuous_fderiv_apply (hs j (φ n)).1 (vs n)).aestronglyMeasurable.smul
        htw.aestronglyMeasurable).add
        ((hs j (φ n)).1.continuous.aestronglyMeasurable.smul
          ((ContinuousLinearMap.apply ℝ (Tgt m) (incl12 (vs n))).continuous.comp_aestronglyMeasurable
            htg.aestronglyMeasurable)))
  have hlimpt : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (F₀ x)) := by
    intro x
    have hA : Tendsto (fun n => fderiv ℝ (s j (φ n)) x) atTop (𝓝 (fderiv ℝ ψ x)) :=
      Metric.tendsto_nhds.2 fun ε hε => (hφ ε hε).mono fun n hn => by
        rw [dist_eq_norm]; exact (hn x).2
    have hB : Tendsto (fun n => s j (φ n) x) atTop (𝓝 (ψ x)) :=
      Metric.tendsto_nhds.2 fun ε hε => (hφ ε hε).mono fun n hn => by
        rw [dist_eq_norm]; exact (hn x).1
    have hC : Tendsto (fun n => gt x (incl12 (vs n))) atTop (𝓝 (gt x (incl12 v))) :=
      ((gt x).continuous.comp incl12.continuous).tendsto v |>.comp hvlim
    exact ((tendsto_clm_apply' hA hvlim).smul_const (wt x)).add (hB.smul hC)
  have hT := tendsto_integral_filter_of_dominated_convergence bound hFm hFb hbound_int
    (Eventually.of_forall hlimpt)
  have hI0 : ∫ x in S, F₀ x = 0 := by
    have : Tendsto (fun n => ∫ x in S, F n x) atTop (𝓝 0) := by
      simp_rw [hF0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hT this
  -- découpage
  obtain ⟨C3, hC3⟩ := exists_bound_fderiv_apply hψ hψc v
  have hi1 : Integrable (fun x => fderiv ℝ ψ x v • wt x) (volume.restrict S) :=
    htw.bdd_smul C3 (continuous_fderiv_apply hψ v).aestronglyMeasurable
      (Eventually.of_forall hC3)
  have hi2 : Integrable (fun x => ψ x • gt x (incl12 v)) (volume.restrict S) :=
    ((ContinuousLinearMap.apply ℝ (Tgt m) (incl12 v)).integrable_comp htg).bdd_smul C2
      hψ.continuous.aestronglyMeasurable (Eventually.of_forall hC2)
  have hz1 : ∀ x ∉ S, fderiv ℝ ψ x v • wt x = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hψS h)]; simp
  have hz2 : ∀ x ∉ S, ψ x • gt x (incl12 v) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψS h), zero_smul]
  rw [integral_add hi1 hi2, setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2] at hI0
  exact eq_neg_of_add_eq_zero_left hI0

end Sec3

end Det3D2D
