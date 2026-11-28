/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Convergence faible des gradients.

* `integral_grad_mul_eq` : intégration par parties contre un `ψ` lisse à support compact
  dans `Ω` ;
* `tendsto_integral_grad_mul_of_strong` : si `fₖ → f` dans `Lᵖ(Ω)` et les gradients faibles
  `gₖ` sont bornés dans `Lᵖ(Ω)`, alors `∫_Ω (gₖ)_{ij} φ → ∫_Ω g_{ij} φ` pour tout
  `φ ∈ L^q(Ω)` (`q < ∞` conjugué de `p`).
-/
import Det3D2D.Weak.Density

open Set Filter Topology MeasureTheory Metric Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Weak

variable {N m : ℕ}

/-- Coefficient `(i, j)` d'une matrice : `(A eⱼ)ᵢ`. -/
def mcoef (A : Mat m N) (i : Fin m) (j : Fin N) : ℝ := A (Pi.single j 1) i

lemma abs_mcoef_le (A : Mat m N) (i : Fin m) (j : Fin N) : |mcoef A i j| ≤ ‖A‖ := by
  rw [mcoef, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm (A (Pi.single j 1)) i).trans ?_
  have := A.le_opNorm (Pi.single j 1)
  rwa [Pi.norm_single, norm_one, mul_one] at this

lemma memLp_mcoef {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {G : α → Mat m N} (hG : MemLp G p μ) (i : Fin m) (j : Fin N) :
    MemLp (fun x => mcoef (G x) i j) p μ := by
  have : (fun x => mcoef (G x) i j) =
      fun x => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
        ((ContinuousLinearMap.apply ℝ (Tgt m) (Pi.single j 1 : Sp N)) (G x)) := rfl
  rw [this]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp_memLp'
    ((ContinuousLinearMap.apply ℝ (Tgt m) (Pi.single j 1 : Sp N)).comp_memLp' hG)

lemma eLpNorm_mcoef_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (G : α → Mat m N) (i : Fin m) (j : Fin N) :
    eLpNorm (fun x => mcoef (G x) i j) p μ ≤ eLpNorm G p μ :=
  eLpNorm_mono fun x => by rw [Real.norm_eq_abs]; exact abs_mcoef_le _ i j

/-- Linear-equivalence pullback preserves `MemLp`; the pushforward measure differs
from Haar measure by the constant absolute inverse determinant. -/
theorem MemLp.comp_continuousLinearEquiv {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f : Sp N → E} (hf : MemLp f p volume)
    (L : Sp N ≃L[ℝ] Sp N) : MemLp (fun x => f (L x)) p volume := by
  let Lₗ : Sp N ≃ₗ[ℝ] Sp N := L.toLinearEquiv
  let c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det Lₗ.toLinearMap)⁻¹|
  have hdet : LinearMap.det Lₗ.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' Lₗ).ne_zero
  have hmap : Measure.map Lₗ.toLinearMap volume = c • volume := by
    simpa [c] using
      (MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := volume) hdet)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hfmap : MemLp f p (Measure.map Lₗ.toLinearMap volume) := by
    rw [hmap]
    exact hf.smul_measure hc
  exact hfmap.comp_of_map L.continuous.aemeasurable

lemma exists_bound_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E] {ψ : Sp N → E}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) : ∃ C, ∀ x, ‖ψ x‖ ≤ C :=
  hψ.bounded_above_of_compact_support hc

/-- **Intégration par parties.** -/
theorem integral_grad_mul_eq {Ω : Set (Sp N)} (hΩf : volume Ω ≠ ∞)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (hweak : HasWeakGrad Ω f g) {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (i : Fin m) (j : Fin N) :
    ∫ x in Ω, mcoef (g x) i j * ψ x = -∫ x in Ω, f x i * fderiv ℝ ψ x (Pi.single j 1) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩf.lt_top]⟩
  set v : Sp N := Pi.single j 1
  have h := hweak ψ hψ hψc hψΩ v
  have hdψ : Continuous fun y => fderiv ℝ ψ y v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C1, hC1⟩ := exists_bound_of_hasCompactSupport hdψ (hψc.fderiv_apply (𝕜 := ℝ) v)
  obtain ⟨C2, hC2⟩ := exists_bound_of_hasCompactSupport hψ.continuous hψc
  have hfi := hf.integrable hp1
  have hgv : Integrable (fun y => g y v) (volume.restrict Ω) :=
    ((ContinuousLinearMap.apply ℝ (Tgt m) v).comp_memLp' hg).integrable hp1
  have hI1 : Integrable (fun y => fderiv ℝ ψ y v • f y) (volume.restrict Ω) :=
    hfi.bdd_smul C1 hdψ.aestronglyMeasurable (Eventually.of_forall hC1)
  have hI2 : Integrable (fun y => ψ y • g y v) (volume.restrict Ω) :=
    hgv.bdd_smul C2 hψ.continuous.aestronglyMeasurable (Eventually.of_forall hC2)
  have hz1 : ∀ y ∉ Ω, fderiv ℝ ψ y v • f y = 0 := fun y hy => by
    have : fderiv ℝ ψ y = 0 := by
      by_contra h'
      exact hy (hψΩ (support_fderiv_subset ℝ h'))
    simp [this]
  have hz2 : ∀ y ∉ Ω, ψ y • g y v = 0 := fun y hy => by
    have : ψ y = 0 := by
      by_contra h'; exact hy (hψΩ (subset_tsupport _ h'))
    simp [this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz2] at h
  have e1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).integral_comp_comm
    hI1
  have e2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).integral_comp_comm
    hI2
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
  have := congrFun h i
  rw [Pi.neg_apply, ← e1, ← e2] at this
  simp only [mcoef, v] at this ⊢
  rw [show (fun x => g x (Pi.single j 1) i * ψ x) = fun x => ψ x * g x (Pi.single j 1) i by
    funext x; ring, show (fun x => f x i * fderiv ℝ ψ x (Pi.single j 1)) =
    fun x => fderiv ℝ ψ x (Pi.single j 1) * f x i by funext x; ring]
  linarith

/-- A weak-gradient identity is invariant under a continuous linear
equivalence, with the gradient pulled back by precomposition. -/
theorem HasWeakGrad.comp_continuousLinearEquiv {U : Set (Sp N)}
    {f : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hfg : HasWeakGrad U f g) (L : Sp N ≃L[ℝ] Sp N) :
    HasWeakGrad (L ⁻¹' U) (fun y => f (L y))
      (fun y => (g (L y)).comp L.toContinuousLinearMap) := by
  intro ψ hψ hcs hsupp v
  let Lₗ : Sp N ≃ₗ[ℝ] Sp N := L.toLinearEquiv
  let c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det Lₗ.toLinearMap)⁻¹|
  have hdet : LinearMap.det Lₗ.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' Lₗ).ne_zero
  have hmap : Measure.map Lₗ.toLinearMap volume = c • volume := by
    simpa [c] using
      (MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := volume) hdet)
  have hchange (F : Sp N → Tgt m) :
      ∫ z, F (L z) = c.toReal • ∫ x, F x := by
    calc
      ∫ z, F (L z) = ∫ x, F x ∂Measure.map Lₗ.toLinearMap volume := by
        symm
        simpa [Lₗ] using
          (MeasureTheory.integral_map_equiv L.toHomeomorph.toMeasurableEquiv F)
      _ = c.toReal • ∫ x, F x := by rw [hmap, MeasureTheory.integral_smul_measure]
  let ψ' : Sp N → ℝ := fun x => ψ (L.symm x)
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := by
    exact hψ.comp L.symm.contDiff
  have hcs' : HasCompactSupport ψ' := hcs.comp_homeomorph L.symm.toHomeomorph
  have hsupp' : tsupport ψ' ⊆ U := by
    have hts := tsupport_comp_eq_preimage ψ L.symm.toHomeomorph
    intro x hx
    have hx' : L.symm x ∈ tsupport ψ := by
      have hcomp : x ∈ tsupport (ψ ∘ L.symm.toHomeomorph) := by
        change x ∈ tsupport (ψ ∘ L.symm) at hx
        exact hx
      rw [hts] at hcomp
      exact hcomp
    have hxu := hsupp hx'
    simpa using hxu
  have hder (x : Sp N) :
      fderiv ℝ ψ' x =
        (fderiv ℝ ψ (L.symm x)).comp L.symm.toContinuousLinearMap := by
    have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
    have hcomp := (hψd (L.symm x)).hasFDerivAt.comp x
      L.symm.hasFDerivAt
    change fderiv ℝ (ψ ∘ L.symm) x = _
    exact hcomp.fderiv
  have htest (z : Sp N) : fderiv ℝ ψ' (L z) (L v) = fderiv ℝ ψ z v := by
    rw [hder]
    simp
  let A : Sp N → Tgt m := fun x => fderiv ℝ ψ' x (L v) • f x
  let B : Sp N → Tgt m := fun x => ψ' x • g x (L v)
  have hweak := hfg ψ' hψ' hcs' hsupp' (L v)
  have hweak' : ∫ x, A x = -∫ x, B x := by
    simpa [A, B] using hweak
  have hleft : ∫ z, fderiv ℝ ψ z v • f (L z) = c.toReal • ∫ x, A x := by
    calc
      ∫ z, fderiv ℝ ψ z v • f (L z) = ∫ z, A (L z) := by
        congr 1
        funext z
        simp [A, htest]
      _ = c.toReal • ∫ x, A x := hchange A
  have hright : ∫ z, ψ z • g (L z) (L v) = c.toReal • ∫ x, B x := by
    calc
      ∫ z, ψ z • g (L z) (L v) = ∫ z, B (L z) := by
        congr 1
        funext z
        simp [B, ψ']
      _ = c.toReal • ∫ x, B x := hchange B
  rw [hleft]
  calc
    c.toReal • ∫ x, A x = c.toReal • (-∫ x, B x) := congrArg (fun z => c.toReal • z) hweak'
    _ = -(c.toReal • ∫ x, B x) := by rw [smul_neg]
    _ = -∫ y, ψ y • (g (L y)).comp L.toContinuousLinearMap v := by
      change -(c.toReal • ∫ x, B x) = -∫ y, ψ y • g (L y) (L v)
      exact congrArg Neg.neg hright.symm

/-! ### Uniqueness of weak gradients -/

/-- Uniqueness of the weak gradient: on an open set, two locally integrable weak
gradients of almost-everywhere equal functions coincide almost everywhere. -/
theorem HasWeakGrad.ae_eq_of_ae_eq {U : Set (Sp N)} (hU : IsOpen U)
    {f₁ f₂ : Sp N → Tgt m} {g₁ g₂ : Sp N → Mat m N}
    (hf : f₁ =ᵐ[volume.restrict U] f₂)
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume)
    (h₁ : HasWeakGrad U f₁ g₁) (h₂ : HasWeakGrad U f₂ g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  let g : Sp N → Mat m N := fun x => g₁ x - g₂ x
  have hg : LocallyIntegrable g volume := hg₁.sub hg₂
  have hcomponent : ∀ j : Fin N, ∀ᵐ x ∂volume, x ∈ U →
      g x (Pi.single j (1 : ℝ)) = 0 := by
    intro j
    let z : Sp N := Pi.single j (1 : ℝ)
    let L : Mat m N →L[ℝ] Tgt m := ContinuousLinearMap.apply ℝ (Tgt m) z
    let q : Sp N → Tgt m := fun x => L (g x)
    have hqLocOn : LocallyIntegrableOn q Set.univ volume := by
      have h := L.locallyIntegrableOn_comp (hg.locallyIntegrableOn Set.univ)
      change LocallyIntegrableOn (fun x => g x z) Set.univ volume
      exact h
    have hqLoc : LocallyIntegrable q volume := locallyIntegrableOn_univ.1 hqLocOn
    have hqzero : ∀ᵐ x ∂volume, x ∈ U → q x = 0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hqLoc.locallyIntegrableOn U)
      intro η hη hcs hsub
      have hleft : (fun x => fderiv ℝ η x z • f₁ x) =ᵐ[volume]
          fun x => fderiv ℝ η x z • f₂ x := by
        have hf' : ∀ᵐ x ∂volume, x ∈ U → f₁ x = f₂ x :=
          (ae_restrict_iff' hU.measurableSet).1 hf
        filter_upwards [hf'] with x hx
        by_cases hxu : x ∈ U
        · rw [hx hxu]
        · have hder : fderiv ℝ η x z = 0 := by
            by_contra h
            have hder' : fderiv ℝ η x ≠ 0 := by
              intro hz
              apply h
              rw [hz]
              simp
            exact hxu (hsub (support_fderiv_subset ℝ
              (by simpa [Function.mem_support] using hder')))
          rw [hder]
          simp
      have hg₁z : LocallyIntegrable (fun x => g₁ x z) volume := by
        apply locallyIntegrableOn_univ.1
        exact (ContinuousLinearMap.apply ℝ (Tgt m) z).locallyIntegrableOn_comp
          (hg₁.locallyIntegrableOn Set.univ)
      have hg₂z : LocallyIntegrable (fun x => g₂ x z) volume := by
        apply locallyIntegrableOn_univ.1
        exact (ContinuousLinearMap.apply ℝ (Tgt m) z).locallyIntegrableOn_comp
          (hg₂.locallyIntegrableOn Set.univ)
      have hI₁ : Integrable (fun x => η x • g₁ x z) volume :=
        hg₁z.integrable_smul_left_of_hasCompactSupport hη.continuous hcs
      have hI₂ : Integrable (fun x => η x • g₂ x z) volume :=
        hg₂z.integrable_smul_left_of_hasCompactSupport hη.continuous hcs
      have hweak₁ := h₁ η hη hcs hsub z
      have hweak₂ := h₂ η hη hcs hsub z
      have hleftInt :
          (∫ x, fderiv ℝ η x z • f₁ x) = ∫ x, fderiv ℝ η x z • f₂ x :=
        integral_congr_ae hleft
      have hrightEq : (∫ x, η x • g₁ x z) = ∫ x, η x • g₂ x z := by
        apply neg_injective
        calc
          -(∫ x, η x • g₁ x z) = ∫ x, fderiv ℝ η x z • f₁ x := hweak₁.symm
          _ = ∫ x, fderiv ℝ η x z • f₂ x := hleftInt
          _ = -(∫ x, η x • g₂ x z) := hweak₂
      have htest : ∫ x, η x • q x = 0 := by
        have hqEq : (fun x => η x • q x) = fun x => η x • (g₁ x z - g₂ x z) := by
          funext x
          simp [q, L, g]
        calc
          ∫ x, η x • q x = ∫ x, η x • (g₁ x z - g₂ x z) := by rw [hqEq]
          _ = ∫ x, (η x • g₁ x z) - (η x • g₂ x z) := by
            congr 1
            funext x
            simp [smul_sub]
          _ = (∫ x, η x • g₁ x z) - ∫ x, η x • g₂ x z := integral_sub hI₁ hI₂
          _ = 0 := sub_eq_zero.mpr hrightEq
      exact htest
    filter_upwards [hqzero] with x hx hxu
    simpa [q, L, g] using hx hxu
  have hcomponents : ∀ᵐ x ∂volume, ∀ j : Fin N, x ∈ U →
      g x (Pi.single j (1 : ℝ)) = 0 := ae_all_iff.2 hcomponent
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hcomponents] with x hx hxu
  have hgx : g x = 0 := by
    apply (matCoordEquiv m N).injective
    funext ij
    rcases ij with ⟨i, j⟩
    rw [matCoordEquiv_apply]
    have hvec := hx j hxu
    simpa using congrFun hvec i
  change g₁ x - g₂ x = 0 at hgx
  exact sub_eq_zero.mp hgx

lemma memLp_of_continuous_hasCompactSupport {Ω : Set (Sp N)} (hΩf : volume Ω ≠ ∞)
    {q : ℝ≥0∞} {ψ : Sp N → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    MemLp ψ q (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩf.lt_top]⟩
  obtain ⟨C, hC⟩ := exists_bound_of_hasCompactSupport hψ hc
  exact MemLp.of_bound hψ.aestronglyMeasurable C (Eventually.of_forall hC)

/-- **Convergence faible des gradients** : si `fₖ → f₀` dans `Lᵖ(Ω)` et `‖gₖ‖_p ≤ B`, alors
`∫_Ω (gₖ)_{ij} φ → ∫_Ω (g₀)_{ij} φ` pour tout `φ ∈ L^q(Ω)`, `q < ∞`. -/
theorem tendsto_integral_grad_mul_of_strong {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hΩf : volume Ω ≠ ∞) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q ≠ ∞)
    {f : ℕ → Sp N → Tgt m} {g : ℕ → Sp N → Mat m N} {f₀ : Sp N → Tgt m} {g₀ : Sp N → Mat m N}
    (hf : ∀ k, MemLp (f k) p (volume.restrict Ω)) (hg : ∀ k, MemLp (g k) p (volume.restrict Ω))
    (hweak : ∀ k, HasWeakGrad Ω (f k) (g k)) (hf₀ : MemLp f₀ p (volume.restrict Ω))
    (hg₀ : MemLp g₀ p (volume.restrict Ω)) (hweak₀ : HasWeakGrad Ω f₀ g₀)
    (hconv : Tendsto (fun k => eLpNorm (f k - f₀) p (volume.restrict Ω)) atTop (𝓝 0))
    {B : ℝ≥0∞} (hBt : B ≠ ∞) (hB : ∀ k, eLpNorm (g k) p (volume.restrict Ω) ≤ B)
    (i : Fin m) (j : Fin N) {φ : Sp N → ℝ} (hφ : MemLp φ q (volume.restrict Ω)) :
    Tendsto (fun k => ∫ x in Ω, mcoef (g k x) i j * φ x) atTop
      (𝓝 (∫ x in Ω, mcoef (g₀ x) i j * φ x)) := by
  set μ := volume.restrict Ω
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le (p := p) (q := q)
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le (p := q) (q := p)
  set C : ℝ := (B + eLpNorm g₀ p μ).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨ψ, hψs, hψc, hψΩ, hψφ⟩ := exists_smooth_eLpNorm_sub_le_of_open hΩ hq hq1 hφ hδ
  set dψ : Sp N → ℝ := fun x => fderiv ℝ ψ x (Pi.single j 1)
  have hdψc : Continuous dψ := (hψs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ : MemLp dψ q μ := memLp_of_continuous_hasCompactSupport hΩf hdψc
    (hψc.fderiv_apply (𝕜 := ℝ) _)
  have hψL : MemLp ψ q μ := memLp_of_continuous_hasCompactSupport hΩf hψs.continuous hψc
  -- terme lisse
  have hsmooth : Tendsto (fun k => ∫ x in Ω, (f k x i - f₀ x i) * dψ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => (eLpNorm dψ q μ).toReal *
      (eLpNorm (f k - f₀) p μ).toReal) (fun k => ?_) ?_
    · rw [Real.norm_eq_abs]
      have hfk : MemLp (fun x => f k x i - f₀ x i) p μ :=
        (memLp_apply (hf k) i).sub (memLp_apply hf₀ i)
      refine (abs_integral_mul_le hfk hdψ).trans ?_
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ((hf k).sub hf₀).eLpNorm_ne_top
          (eLpNorm_mono fun x => norm_le_pi_norm ((f k - f₀) x) i)) ENNReal.toReal_nonneg
    · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
      simpa using this.const_mul (eLpNorm dψ q μ).toReal
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hsmooth (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  have hGk := memLp_mcoef (hg k) i j
  have hG0 := memLp_mcoef hg₀ i j
  have i1 := integrable_mul_of_holder hGk hφ
  have i2 := integrable_mul_of_holder hG0 hφ
  have i3 := integrable_mul_of_holder hGk hψL
  have i4 := integrable_mul_of_holder hG0 hψL
  have hIBP := integral_grad_mul_eq hΩf hp1 (hf k) (hg k) (hweak k) hψs hψc hψΩ i j
  have hIBP0 := integral_grad_mul_eq hΩf hp1 hf₀ hg₀ hweak₀ hψs hψc hψΩ i j
  have hfi : Integrable (fun x => f k x i * dψ x) μ :=
    integrable_mul_of_holder (memLp_apply (hf k) i) hdψ
  have hfi0 : Integrable (fun x => f₀ x i * dψ x) μ :=
    integrable_mul_of_holder (memLp_apply hf₀ i) hdψ
  have hsplit : (∫ x in Ω, mcoef (g k x) i j * φ x) - ∫ x in Ω, mcoef (g₀ x) i j * φ x =
      (∫ x in Ω, (mcoef (g k x) i j - mcoef (g₀ x) i j) * (φ x - ψ x)) -
        ∫ x in Ω, (f k x i - f₀ x i) * dψ x := by
    have e1 : ∫ x in Ω, (mcoef (g k x) i j - mcoef (g₀ x) i j) * (φ x - ψ x) =
        ((∫ x in Ω, mcoef (g k x) i j * φ x) - ∫ x in Ω, mcoef (g₀ x) i j * φ x) -
          ((∫ x in Ω, mcoef (g k x) i j * ψ x) - ∫ x in Ω, mcoef (g₀ x) i j * ψ x) := by
      have i12 : Integrable (fun x => mcoef (g k x) i j * φ x - mcoef (g₀ x) i j * φ x) μ :=
        i1.sub i2
      have i34 : Integrable (fun x => mcoef (g k x) i j * ψ x - mcoef (g₀ x) i j * ψ x) μ :=
        i3.sub i4
      calc ∫ x in Ω, (mcoef (g k x) i j - mcoef (g₀ x) i j) * (φ x - ψ x)
          = ∫ x in Ω, ((mcoef (g k x) i j * φ x - mcoef (g₀ x) i j * φ x) -
              (mcoef (g k x) i j * ψ x - mcoef (g₀ x) i j * ψ x)) := by
            congr 1; funext x; ring
        _ = _ := by rw [integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4]
    have e2 : ∫ x in Ω, (f k x i - f₀ x i) * dψ x =
        (∫ x in Ω, f k x i * dψ x) - ∫ x in Ω, f₀ x i * dψ x := by
      rw [← integral_sub hfi hfi0]; congr 1; funext x; ring
    rw [e1, e2, hIBP, hIBP0]
    ring
  rw [Real.dist_eq, hsplit]
  have hb1 : |∫ x in Ω, (mcoef (g k x) i j - mcoef (g₀ x) i j) * (φ x - ψ x)| ≤ δ * C := by
    have hd := abs_integral_mul_le (hGk.sub hG0) (hφ.sub hψL)
    refine hd.trans ?_
    refine mul_le_mul ?_ ?_ ENNReal.toReal_nonneg hδ.le
    · refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hψφ).trans ?_
      rw [ENNReal.toReal_ofReal hδ.le]
    · refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hBt, hg₀.eLpNorm_ne_top⟩) ?_
      refine (eLpNorm_sub_le hGk.1 hG0.1 hp1).trans ?_
      gcongr
      · exact (eLpNorm_mcoef_le (g k) i j).trans (hB k)
      · exact eLpNorm_mcoef_le g₀ i j
  have hb2 := hK k hk
  rw [Real.dist_eq, sub_zero] at hb2
  have hδC : δ * C < ε / 2 := by
    have : δ * C = ε / 2 * (C / (C + 1)) := by simp only [δ]; field_simp
    rw [this]
    have : C / (C + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    nlinarith
  calc |(∫ x in Ω, (mcoef (g k x) i j - mcoef (g₀ x) i j) * (φ x - ψ x)) -
        ∫ x in Ω, (f k x i - f₀ x i) * dψ x|
      ≤ |∫ x in Ω, (mcoef (g k x) i j - mcoef (g₀ x) i j) * (φ x - ψ x)| +
          |∫ x in Ω, (f k x i - f₀ x i) * dψ x| := abs_sub _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end Weak

end Det3D2D
