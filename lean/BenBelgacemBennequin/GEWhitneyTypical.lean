import BenBelgacemBennequin.GEVectorField

/-!
# Genericity conditions imply typicality

Near a singular point where row `i` of `Dh` is nonzero, cusp points are exactly
the zeros of `Φᵢ = (J, ∇J · wᵢ)` with `wᵢ = perpVec (row i)`. If `DΦᵢ` is
invertible at its zeros, the inverse function theorem makes `Φᵢ` injective near
each zero, so cusp points are isolated. Together with `Dh ≠ 0` and the
regularity of `{J = 0}` this gives `IsTypical`.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric Homogenization

noncomputable section

/-- `Φᵢ = (J, ∇J · perpVec (row i of Dh))`. -/
def cuspFun (h : E2 → E2) (i : Fin 2) (x : E2) : E2 :=
  toSp2.symm ![planeJac h x, fderiv ℝ (planeJac h) x (perpVec (rowForm (fderiv ℝ h x) i))]

/-- Two linear forms of the plane vanishing on a common nonzero vector. -/
theorem form_perpVec_eq_zero {G ℓ : E2 →L[ℝ] ℝ} {v : E2} (hv : v ≠ 0) (hG : G v = 0)
    (hℓ : ℓ v = 0) : G (perpVec ℓ) = 0 := by
  have hG' := hG; have hℓ' := hℓ
  rw [linear_form_expansion] at hG' hℓ'
  have hp : G (perpVec ℓ) = ℓ (basisVector 1) * G (basisVector 0) -
      ℓ (basisVector 0) * G (basisVector 1) := by
    simp only [perpVec, map_sub, map_smul, smul_eq_mul]
  rw [hp]
  have e0 : (ℓ (basisVector 1) * G (basisVector 0) - ℓ (basisVector 0) * G (basisVector 1)) *
      v 0 = 0 := by
    linear_combination ℓ (basisVector 1) * hG' - G (basisVector 1) * hℓ'
  have e1 : (ℓ (basisVector 1) * G (basisVector 0) - ℓ (basisVector 0) * G (basisVector 1)) *
      v 1 = 0 := by
    linear_combination -ℓ (basisVector 0) * hG' + G (basisVector 0) * hℓ'
  by_contra hne
  apply hv
  have h0 : v 0 = 0 := (mul_eq_zero.mp e0).resolve_left hne
  have h1 : v 1 = 0 := (mul_eq_zero.mp e1).resolve_left hne
  rw [plane_vector_expansion v, h0, h1]; simp

theorem cuspFun_eq_zero_of_isCuspPoint {h : E2 → E2} {y : E2} (hy : IsCuspPoint h y)
    (i : Fin 2) : cuspFun h i y = 0 := by
  obtain ⟨hJ, v, hv, hMv, hGv⟩ := hy
  have hℓ : rowForm (fderiv ℝ h y) i v = 0 := by simp [hMv]
  have h2 := form_perpVec_eq_zero hv hGv hℓ
  ext j; fin_cases j
  · simp [cuspFun, hJ, toSp2]
  · simp [cuspFun, h2, toSp2]

theorem perpVec_rowForm_eq (A : E2 →L[ℝ] E2) (i : Fin 2) :
    perpVec (rowForm A i) = A (basisVector 1) i • basisVector 0 -
      A (basisVector 0) i • basisVector 1 := by
  simp [perpVec]

theorem contDiff_cuspFun {h : E2 → E2} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (cuspFun h i) := by
  have hJ := contDiff_planeJac hh
  have hDJ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (planeJac h)) :=
    hJ.fderiv_right (m := (⊤ : ℕ∞)) (by exact le_of_eq (by rfl))
  have hc : ∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ h x (basisVector j) i :=
    fun j => (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff.comp
      (contDiff_top_fderiv_apply hh (basisVector j))
  have hw : ContDiff ℝ (⊤ : ℕ∞) fun x => perpVec (rowForm (fderiv ℝ h x) i) := by
    simp only [perpVec_rowForm_eq]
    exact ((hc 1).smul contDiff_const).sub ((hc 0).smul contDiff_const)
  have hsec : ContDiff ℝ (⊤ : ℕ∞)
      fun x => fderiv ℝ (planeJac h) x (perpVec (rowForm (fderiv ℝ h x) i)) :=
    hDJ.clm_apply hw
  have hpair : ContDiff ℝ (⊤ : ℕ∞) fun x =>
      (![planeJac h x, fderiv ℝ (planeJac h) x (perpVec (rowForm (fderiv ℝ h x) i))] :
        Fin 2 → ℝ) := by
    rw [contDiff_pi]
    intro j; fin_cases j
    · simpa using hJ
    · simpa using hsec
  exact (toSp2.symm : Sp 2 →L[ℝ] E2).contDiff.comp hpair

/-- A `C¹` map of the plane with invertible derivative at `x` is injective near `x`. -/
theorem exists_ball_injOn_of_det22_ne_zero {Φ : E2 → E2} (hΦ : ContDiff ℝ 1 Φ) {x : E2}
    (hx : det22 (fderiv ℝ Φ x) ≠ 0) : ∃ r > 0, InjOn Φ (ball x r) := by
  have hinj : Function.Injective (fderiv ℝ Φ x) := by
    intro a b hab
    have := eq_zero_of_det22_ne_zero hx (v := a - b) (by rw [map_sub, hab, sub_self])
    exact sub_eq_zero.mp this
  set e : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ x : E2 →ₗ[ℝ] E2) hinj).toContinuousLinearEquiv
  have he : (e : E2 →L[ℝ] E2) = fderiv ℝ Φ x := by ext v; rfl
  have hstrict : HasStrictFDerivAt Φ (e : E2 →L[ℝ] E2) x := by
    rw [he]; exact (hΦ.contDiffAt (x := x)).hasStrictFDerivAt one_ne_zero
  set PH := hstrict.toOpenPartialHomeomorph Φ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp PH.open_source x
    hstrict.mem_toOpenPartialHomeomorph_source
  exact ⟨r, hr, PH.injOn.mono hball⟩

/-- **Genericity conditions imply typicality.** -/
theorem isTypical_of_conditions {h : E2 → E2} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (h1 : ∀ x, fderiv ℝ h x ≠ 0)
    (h2 : ∀ x, planeJac h x = 0 → fderiv ℝ (planeJac h) x ≠ 0)
    (h3 : ∀ i x, rowForm (fderiv ℝ h x) i ≠ 0 → cuspFun h i x = 0 →
      det22 (fderiv ℝ (cuspFun h i) x) ≠ 0) :
    IsTypical h := by
  refine ⟨hh, h1, h2, fun x => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, rowForm (fderiv ℝ h x) i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h1 x (rowForm_eq_zero _ (hcon 0) (hcon 1))
  have hΦ := contDiff_cuspFun hh i
  by_cases hx0 : cuspFun h i x = 0
  · obtain ⟨r, hr, hinj⟩ := exists_ball_injOn_of_det22_ne_zero
      (hΦ.of_le (by exact_mod_cast le_top)) (h3 i x hi hx0)
    refine ⟨r, hr, fun y hy hcy => hinj hy (mem_ball_self hr) ?_⟩
    rw [cuspFun_eq_zero_of_isCuspPoint hcy, hx0]
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hΦ.continuous.continuousAt.eventually_ne hx0)
    exact ⟨r, hr, fun y hy hcy => absurd (cuspFun_eq_zero_of_isCuspPoint hcy i) (hball y hy)⟩

end

end BenBelgacemBennequin
