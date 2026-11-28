import BenBelgacemBennequin.GEImmersion

/-!
# Parametric transversality in codimension `> 2`

Let `F : ℝ² × P → ℝᵏ` be `C¹` on an open set `U`, with `k > 2`, such that the
partial derivative in the parameter is onto at every zero of `F` in `U`. Then
the set of parameters `a` for which `F(·, a)` has a zero in `U` is Lebesgue-null.

Near a zero, the inverse function theorem applied to `Θ(x,a) = (x, F(x,a), π a)`
(`π` a projection onto `ker ∂ₐF`) shows that the bad parameters are a `C¹` image
of `ℝ² × ker ∂ₐF`, of dimension `2 + dim P − k < dim P`; such images are null.
Lindelöf's lemma globalises. This replaces Thom's transversality theorem (and
the general Sard theorem) in the proof of Whitney's density theorem.
-/

namespace BenBelgacemBennequin

open Set Filter Topology MeasureTheory Module

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- `C¹` images of lower-dimensional spaces are null. -/
theorem addHaar_image_eq_zero_of_finrank_lt (μ : Measure P) [μ.IsAddHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E < finrank ℝ P) {g : E → P} {W : Set E} (hg : DifferentiableOn ℝ g W) :
    μ (g '' W) = 0 := by
  set d := finrank ℝ E
  set n := finrank ℝ P
  have hle : d ≤ n := hdim.le
  let eE := (Module.finBasis ℝ E).equivFun
  let eP := (Module.finBasis ℝ P).equivFun
  let ι0 : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun j => if h : (j : ℕ) < d then LinearMap.proj ⟨j, h⟩ else 0
  let ρ0 : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castLE hle)
  have hρι : ∀ v, ρ0 (ι0 v) = v := by
    intro v; funext i
    simp [ι0, ρ0, LinearMap.funLeft_apply, i.2]
  let ι : E →ₗ[ℝ] P := eP.symm.toLinearMap ∘ₗ ι0 ∘ₗ eE.toLinearMap
  let ρl : P →ₗ[ℝ] E := eE.symm.toLinearMap ∘ₗ ρ0 ∘ₗ eP.toLinearMap
  have hρι' : ∀ w, ρl (ι w) = w := by
    intro w; simp [ι, ρl, hρι]
  let ρ : P →L[ℝ] E := LinearMap.toContinuousLinearMap ρl
  have hrange : LinearMap.range ι ≠ ⊤ := by
    intro htop
    have h1 := LinearMap.finrank_range_le ι
    rw [htop, finrank_top] at h1
    omega
  set s := (LinearMap.range ι : Set P) ∩ ρ ⁻¹' W
  have hs : μ s = 0 := measure_mono_null inter_subset_left (Measure.addHaar_submodule μ _ hrange)
  have hfd : DifferentiableOn ℝ (g ∘ ρ) s :=
    hg.comp ρ.differentiableOn (fun a ha => ha.2)
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hfd hs)
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨ι w, ⟨⟨w, rfl⟩, ?_⟩, ?_⟩
  · show ρl (ι w) ∈ W; rw [hρι']; exact hw
  · show g (ρl (ι w)) = g w; rw [hρι']

variable {k : ℕ}

/-- The bad set of parameters attached to a set `V` of pairs. -/
def badParams (F : E2 × P → (Fin k → ℝ)) (V : Set (E2 × P)) : Set P :=
  {a | ∃ x, (x, a) ∈ V ∧ F (x, a) = 0}

/-- Local version near a zero. -/
theorem exists_nhds_badParams_null (μ : Measure P) [μ.IsAddHaarMeasure] (hk : 2 < k)
    {U : Set (E2 × P)} (hU : IsOpen U) {F : E2 × P → (Fin k → ℝ)} (hF : ContDiffOn ℝ 1 F U)
    {q₀ : E2 × P} (hq₀ : q₀ ∈ U)
    (hsurj : Function.Surjective (fderiv ℝ (fun a => F (q₀.1, a)) q₀.2)) :
    ∃ V ∈ 𝓝 q₀, μ (badParams F V) = 0 := by
  classical
  set Λ := fderiv ℝ (fun a => F (q₀.1, a)) q₀.2
  set K := LinearMap.ker (Λ : P →ₗ[ℝ] (Fin k → ℝ))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  let π : P →L[ℝ] K := LinearMap.toContinuousLinearMap (Submodule.linearProjOfIsCompl K C hC)
  have hπK : ∀ v : K, π v = v := fun v => Submodule.linearProjOfIsCompl_apply_left hC v
  set Θ : E2 × P → E2 × ((Fin k → ℝ) × K) := fun q => (q.1, F q, π q.2)
  have hFd : ∀ q ∈ U, HasFDerivAt F (fderiv ℝ F q) q := fun q hq =>
    ((hF.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  let D : (E2 × P →L[ℝ] (Fin k → ℝ)) → (E2 × P →L[ℝ] E2 × ((Fin k → ℝ) × K)) := fun L =>
    (ContinuousLinearMap.fst ℝ E2 P).prod (L.prod (π.comp (ContinuousLinearMap.snd ℝ E2 P)))
  have hΘd : ∀ q ∈ U, HasFDerivAt Θ (D (fderiv ℝ F q)) q := fun q hq =>
    hasFDerivAt_fst.prodMk ((hFd q hq).prodMk (π.hasFDerivAt.comp q hasFDerivAt_snd))
  -- `∂ₐF = DF ∘ inr`
  have hΛ : Λ = (fderiv ℝ F q₀).comp (ContinuousLinearMap.inr ℝ E2 P) := by
    have h1 : HasFDerivAt (fun a : P => (q₀.1, a)) (ContinuousLinearMap.inr ℝ E2 P) q₀.2 :=
      (hasFDerivAt_const q₀.1 q₀.2).prodMk (hasFDerivAt_id q₀.2)
    exact ((hFd q₀ hq₀).comp q₀.2 h1).fderiv
  -- invertibility of `DΘ(q₀)`
  have hdimK : finrank ℝ K + k = finrank ℝ P := by
    have h := LinearMap.finrank_range_add_finrank_ker (Λ : P →ₗ[ℝ] (Fin k → ℝ))
    have hr : LinearMap.range (Λ : P →ₗ[ℝ] (Fin k → ℝ)) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hr, finrank_top, Module.finrank_fin_fun] at h
    have hK : finrank ℝ K = finrank ℝ (LinearMap.ker (Λ : P →ₗ[ℝ] (Fin k → ℝ))) := rfl
    omega
  have hinj : Function.Injective (D (fderiv ℝ F q₀)) := by
    intro p p' hpp
    have hz : D (fderiv ℝ F q₀) (p - p') = 0 := by rw [map_sub, hpp, sub_self]
    set v := p - p'
    simp only [D, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_snd', Function.comp_apply,
      Prod.mk_eq_zero] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    have hv : v = (0, v.2) := Prod.ext h1 rfl
    have hΛv : Λ v.2 = 0 := by
      rw [hΛ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      rw [hv] at h2; simpa using h2
    have hvK : v.2 ∈ K := hΛv
    have : v.2 = 0 := by
      have := hπK ⟨v.2, hvK⟩
      rw [h3] at this
      exact congrArg Subtype.val this.symm
    have hv0 : v = 0 := Prod.ext h1 this
    exact sub_eq_zero.mp hv0
  have hfin : finrank ℝ (E2 × P) = finrank ℝ (E2 × ((Fin k → ℝ) × K)) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
  have hbij : Function.Bijective (D (fderiv ℝ F q₀)) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (D (fderiv ℝ F q₀) : E2 × P →ₗ[ℝ] _))).mp hinj⟩
  set e₀ := (LinearEquiv.ofBijective (D (fderiv ℝ F q₀) : E2 × P →ₗ[ℝ] _) (by exact hbij)).toContinuousLinearEquiv
  have he₀ : (e₀ : E2 × P →L[ℝ] _) = D (fderiv ℝ F q₀) := by ext v <;> rfl
  have hstrict : HasStrictFDerivAt Θ (e₀ : E2 × P →L[ℝ] _) q₀ := by
    rw [he₀]
    have hFs : HasStrictFDerivAt F (fderiv ℝ F q₀) q₀ := by
      have := (hF.contDiffAt (hU.mem_nhds hq₀)).hasStrictFDerivAt one_ne_zero
      exact this
    exact hasStrictFDerivAt_fst.prodMk (hFs.prodMk
      (π.hasStrictFDerivAt.comp q₀ hasStrictFDerivAt_snd))
  set PH := hstrict.toOpenPartialHomeomorph Θ
  -- shrink to where `DΘ` is invertible
  have hDc : ContinuousOn (fun q => D (fderiv ℝ F q)) U := by
    have hc : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
    have hDl : Continuous D := by
      have : D = fun L => (ContinuousLinearMap.fst ℝ E2 P).prod
          (L.prod (π.comp (ContinuousLinearMap.snd ℝ E2 P))) := rfl
      rw [this]
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk
        ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_id.prodMk continuous_const)))
    exact hDl.comp_continuousOn hc
  set S₀ := U ∩ (fun q => D (fderiv ℝ F q)) ⁻¹'
    range (ContinuousLinearEquiv.toContinuousLinearMap :
      ((E2 × P) ≃L[ℝ] (E2 × ((Fin k → ℝ) × K))) → (E2 × P →L[ℝ] E2 × ((Fin k → ℝ) × K)))
  have hS₀ : IsOpen S₀ := hDc.isOpen_inter_preimage hU (by exact ContinuousLinearEquiv.isOpen)
  have hq₀S : q₀ ∈ S₀ := ⟨hq₀, e₀, he₀⟩
  set PH' := PH.restrOpen S₀ hS₀
  have hsrc : PH'.source = PH.source ∩ S₀ := PH.restrOpen_source S₀ hS₀
  have hq₀' : q₀ ∈ PH'.source := by
    rw [hsrc]; exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hq₀S⟩
  refine ⟨PH'.source, PH'.open_source.mem_nhds hq₀', ?_⟩
  -- the bad parameters are a `C¹` image of `E2 × K`
  set W : Set (E2 × K) := {p | (p.1, ((0 : Fin k → ℝ), p.2)) ∈ PH'.target}
  have hemb : Continuous fun p : E2 × K => (p.1, ((0 : Fin k → ℝ), p.2)) := by fun_prop
  have hW : IsOpen W := PH'.open_target.preimage hemb
  set g : E2 × K → P := fun p => (PH'.symm (p.1, ((0 : Fin k → ℝ), p.2))).2
  have hsymm : ∀ y ∈ PH'.target, DifferentiableAt ℝ PH'.symm y := by
    intro y hy
    have hy' := PH'.map_target hy
    rw [hsrc] at hy'
    obtain ⟨e, he⟩ := hy'.2.2
    have hd : HasFDerivAt PH' e.toContinuousLinearMap (PH'.symm y) := by
      have := hΘd _ hy'.2.1
      have he' : D (fderiv ℝ F (PH'.symm y)) = e.toContinuousLinearMap := he.symm
      rw [he'] at this
      exact this
    exact (PH'.hasFDerivAt_symm hy hd).differentiableAt
  have hgd : DifferentiableOn ℝ g W := by
    intro p hp
    have h1 : DifferentiableAt ℝ (fun p : E2 × K => PH'.symm (p.1, ((0 : Fin k → ℝ), p.2))) p :=
      (hsymm _ hp).comp p
        (differentiableAt_fst.prodMk ((differentiableAt_const _).prodMk differentiableAt_snd))
    exact (differentiableAt_snd.comp p h1).differentiableWithinAt
  have hdimE : finrank ℝ (E2 × K) < finrank ℝ P := by
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]; omega
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_finrank_lt μ hdimE hgd)
  rintro a ⟨x, hxV, hF0⟩
  refine ⟨(x, π a), ?_, ?_⟩
  · show (x, ((0 : Fin k → ℝ), π a)) ∈ PH'.target
    have h1 : PH' (x, a) = (x, ((0 : Fin k → ℝ), π a)) := by
      change Θ (x, a) = _; simp [Θ, hF0]
    rw [← h1]; exact PH'.map_source hxV
  · show (PH'.symm (x, ((0 : Fin k → ℝ), π a))).2 = a
    have h1 : PH' (x, a) = (x, ((0 : Fin k → ℝ), π a)) := by
      change Θ (x, a) = _; simp [Θ, hF0]
    rw [← h1, PH'.left_inv hxV]

/-- **Parametric transversality in codimension `> 2`.** -/
theorem volume_bad_parameters_eq_zero (μ : Measure P) [μ.IsAddHaarMeasure] (hk : 2 < k)
    {U : Set (E2 × P)} (hU : IsOpen U) {F : E2 × P → (Fin k → ℝ)} (hF : ContDiffOn ℝ 1 F U)
    (hsurj : ∀ q ∈ U, F q = 0 → Function.Surjective (fderiv ℝ (fun a => F (q.1, a)) q.2)) :
    μ {a | ∃ x, (x, a) ∈ U ∧ F (x, a) = 0} = 0 := by
  set Z := {q ∈ U | F q = 0}
  choose! V hV hV0 using fun q (hq : q ∈ Z) =>
    exists_nhds_badParams_null μ hk hU hF hq.1 (hsurj q hq.1 hq.2)
  obtain ⟨u, huZ, huc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := Z) (f := V) (fun q hq => mem_nhdsWithin_of_mem_nhds (hV q hq))
  have hsub : {a | ∃ x, (x, a) ∈ U ∧ F (x, a) = 0} ⊆ ⋃ q ∈ u, badParams F (V q) := by
    rintro a ⟨x, hxU, hx0⟩
    obtain ⟨q, hqu, hq⟩ := mem_iUnion₂.mp (hcov ⟨hxU, hx0⟩)
    exact mem_iUnion₂.mpr ⟨q, hqu, x, hq, hx0⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff huc]
  intro q hq
  exact hV0 q (huZ hq)

end

end BenBelgacemBennequin
