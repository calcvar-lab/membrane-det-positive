import BenBelgacemBennequin.GEImmersion

/-!
# Regular zero sets are null

If `J : ℝ² → ℝ` is `C¹` and `∇J ≠ 0` on `K ∩ {J = 0}` with `K` compact, then
`K ∩ {J = 0}` is Lebesgue-null. Near a regular zero `z`, the map
`Φ = (J, ℓ)` is a local diffeomorphism sending `{J = 0}` into the null line
`{y₀ = 0}`; the change of variables formula then gives zero measure.
This is what makes the cutoff argument of Lemma `capacite` work on the
singular curve of a typical map.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The complementary linear form `ℓ v = -G e₁ v₀ + G e₀ v₁`. -/
def complForm (G : E2 →L[ℝ] ℝ) : E2 →L[ℝ] ℝ :=
  (-G (basisVector 1)) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) +
    (G (basisVector 0)) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)

/-- Derivative of `Φ = (J, ℓ)`. -/
def chartDeriv (D G : E2 →L[ℝ] ℝ) : E2 →L[ℝ] E2 :=
  D.smulRight (basisVector 0) + (complForm G).smulRight (basisVector 1)

theorem det22_chartDeriv (D G : E2 →L[ℝ] ℝ) :
    det22 (chartDeriv D G) = D (basisVector 0) * G (basisVector 0) +
      G (basisVector 1) * D (basisVector 1) := by
  simp [det22, chartDeriv, complForm, basisVector_apply]

theorem volume_inter_zero_null_local {J : E2 → ℝ} (hJ : ContDiff ℝ 1 J) {z : E2}
    (hz : fderiv ℝ J z ≠ 0) : ∃ U ∈ 𝓝 z, volume (U ∩ J ⁻¹' {0}) = 0 := by
  set G := fderiv ℝ J z
  set Φ : E2 → E2 := fun x => J x • basisVector 0 + complForm G x • basisVector 1
  have hJd : Differentiable ℝ J := hJ.differentiable one_ne_zero
  have hΦd : ∀ x, HasFDerivAt Φ (chartDeriv (fderiv ℝ J x) G) x := by
    intro x
    exact ((hJd x).hasFDerivAt.smul_const _).add
      ((complForm G).hasFDerivAt.smul_const _)
  have hΦc : ContDiff ℝ 1 Φ :=
    (hJ.smul contDiff_const).add ((complForm G).contDiff.smul contDiff_const)
  have hdetz : 0 < det22 (chartDeriv G G) := by
    rw [det22_chartDeriv]
    have : G (basisVector 0) ≠ 0 ∨ G (basisVector 1) ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      ext v
      rw [linear_form_expansion, h.1, h.2]; simp
    rcases this with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (G (basisVector 1))]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (G (basisVector 0))]
  have hinj : Function.Injective (chartDeriv G G) := by
    intro a b hab
    have := eq_zero_of_det22_ne_zero hdetz.ne' (v := a - b) (by rw [map_sub, hab, sub_self])
    exact sub_eq_zero.mp this
  set e : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofInjectiveEndo (chartDeriv G G : E2 →ₗ[ℝ] E2) hinj).toContinuousLinearEquiv
  have he : (e : E2 →L[ℝ] E2) = chartDeriv G G := by ext v; rfl
  have hstrict : HasStrictFDerivAt Φ (e : E2 →L[ℝ] E2) z := by
    rw [he]
    have := (hΦc.contDiffAt (x := z)).hasStrictFDerivAt one_ne_zero
    rwa [(hΦd z).fderiv] at this
  set PH := hstrict.toOpenPartialHomeomorph Φ
  have hdetcont : Continuous fun x => det22 (chartDeriv (fderiv ℝ J x) G) := by
    simp only [det22_chartDeriv]
    have hc := hJ.continuous_fderiv one_ne_zero
    fun_prop
  set U := PH.source ∩ {x | 0 < det22 (chartDeriv (fderiv ℝ J x) G)}
  have hUo : IsOpen U := PH.open_source.inter (isOpen_lt continuous_const hdetcont)
  have hzU : z ∈ U := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hdetz⟩
  refine ⟨U, hUo.mem_nhds hzU, ?_⟩
  set s := U ∩ J ⁻¹' {0}
  have hsm : MeasurableSet s :=
    hUo.measurableSet.inter (isClosed_singleton.preimage hJ.continuous).measurableSet
  have hcv := lintegral_abs_det_fderiv_eq_addHaar_image volume hsm
    (fun x _ => (hΦd x).hasFDerivWithinAt) (PH.injOn.mono fun x hx => hx.1.1)
  have himg : Φ '' s ⊆ ((LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ) : E2 →ₗ[ℝ] ℝ)) : Set E2) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    have : J x = 0 := hx.2
    simp [Φ, this, complForm, basisVector_apply]
  have hker : (LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ) : E2 →ₗ[ℝ] ℝ)) ≠ ⊤ := by
    intro htop
    have : basisVector 0 ∈ (LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ) : E2 →ₗ[ℝ] ℝ)) := by
      rw [htop]; trivial
    simp [basisVector_apply] at this
  have hnull : volume (Φ '' s) = 0 :=
    measure_mono_null himg (Measure.addHaar_submodule volume _ hker)
  rw [hnull] at hcv
  have hmeas : Measurable fun x =>
      ENNReal.ofReal |(chartDeriv (fderiv ℝ J x) G).det| := by
    have : Continuous fun x => (chartDeriv (fderiv ℝ J x) G).det := by
      have h1 : (fun x => (chartDeriv (fderiv ℝ J x) G).det) =
          fun x => det22 (chartDeriv (fderiv ℝ J x) G) := by
        funext x; exact linearMap_det_eq_det22 _
      rw [h1]; exact hdetcont
    exact (ENNReal.continuous_ofReal.comp this.abs).measurable
  rw [setLIntegral_eq_zero_iff hsm hmeas] at hcv
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hcv] with x hx hxs
  have h0 := hx hxs
  have hpos : 0 < (chartDeriv (fderiv ℝ J x) G).det := by
    have : (chartDeriv (fderiv ℝ J x) G).det = det22 (chartDeriv (fderiv ℝ J x) G) :=
      linearMap_det_eq_det22 _
    rw [this]; exact hxs.1.2
  rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff] at h0
  exact hpos.ne' h0

/-- **Regular zero sets are null.** -/
theorem volume_regular_zero_set {J : E2 → ℝ} (hJ : ContDiff ℝ 1 J) {K : Set E2}
    (hK : IsCompact K) (hreg : ∀ x ∈ K, J x = 0 → fderiv ℝ J x ≠ 0) :
    volume (K ∩ J ⁻¹' {0}) = 0 := by
  have hZc : IsCompact (K ∩ J ⁻¹' {0}) :=
    hK.inter_right (isClosed_singleton.preimage hJ.continuous)
  choose! U hU hU0 using fun z (hz : z ∈ K ∩ J ⁻¹' {0}) =>
    volume_inter_zero_null_local hJ (hreg z hz.1 hz.2)
  obtain ⟨t, htZ, hcover⟩ := hZc.elim_nhds_subcover U hU
  have hsub : K ∩ J ⁻¹' {0} ⊆ ⋃ z ∈ t, U z ∩ J ⁻¹' {0} := by
    intro x hx
    have := hcover hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨z, hzt, hxz⟩ := this
    exact ⟨z, hzt, hxz, hx.2⟩
  refine measure_mono_null hsub ?_
  show volume (⋃ z ∈ (t : Set E2), U z ∩ J ⁻¹' {0}) = 0
  rw [measure_biUnion_null_iff t.countable_toSet]
  intro z hz
  exact hU0 z (htZ z hz)

end

end BenBelgacemBennequin
