import BenBelgacemBennequin.HopfUmlaufsatz
import BenBelgacemBennequin.WhitneyGraustein

/-!
# Simple closed curves are regularly homotopic to a round circle

Combining Hopf's Umlaufsatz with Whitney–Graustein: a closed regular C¹
plane curve of period `P`, injective on one period, is joined by a jointly C¹
regular homotopy, stationary near both ends, to the round unit circle of
period `P` traversed counterclockwise (`ε = 1`) or clockwise (`ε = -1`).
-/

namespace BenBelgacemBennequin

open Set Real

/-- The unit circle of period `P`, traversed `ε` times. -/
noncomputable def circleCurve (P ε : ℝ) (θ : ℝ) : E2 :=
  angleDirection (ε * (2 * π / P) * θ)

theorem hasDerivAt_circleCurve (P ε θ : ℝ) :
    HasDerivAt (circleCurve P ε)
      ((ε * (2 * π / P)) • angleDirection (ε * (2 * π / P) * θ + π / 2)) θ := by
  have h := (hasDerivAt_angleDirection (ε * (2 * π / P) * θ)).scomp θ
    ((hasDerivAt_id θ).const_mul (ε * (2 * π / P)))
  unfold circleCurve
  convert h using 1
  all_goals first | rfl | simp

theorem contDiff_circleCurve (P ε : ℝ) : ContDiff ℝ 1 (circleCurve P ε) :=
  contDiff_angleDirection.comp (contDiff_const.mul contDiff_id)

theorem circleCurve_regular {P ε : ℝ} (hP : 0 < P) (hε : ε ≠ 0) (θ : ℝ) :
    deriv (circleCurve P ε) θ ≠ 0 := by
  rw [(hasDerivAt_circleCurve P ε θ).deriv]
  apply smul_ne_zero
  · exact mul_ne_zero hε (by positivity)
  · intro h
    have := norm_angleDirection (ε * (2 * π / P) * θ + π / 2)
    rw [h, norm_zero] at this
    exact zero_ne_one this

theorem circleCurve_periodic {P : ℝ} (hP : 0 < P) {ε : ℤ} :
    Function.Periodic (circleCurve P ε) P := by
  intro θ
  have h : (ε : ℝ) * (2 * π / P) * (θ + P) =
      (ε : ℝ) * (2 * π / P) * θ + (ε : ℝ) * (2 * π) := by
    field_simp
  simp only [circleCurve, h]
  apply (angleDirection_eq_iff_exp_eq _ _).mpr
  exact Circle.exp_eq_exp.mpr ⟨ε, by push_cast; ring⟩

/-- The circle traversed counterclockwise has index `1`. -/
theorem circleCurve_increment_one {P : ℝ} (hP : 0 < P) :
    HasAngleIncrement (normalizedVelocity (circleCurve P 1)) P 1 := by
  set c := 2 * π / P with hc
  have hcpos : 0 < c := by positivity
  refine ⟨fun θ => c * θ + π / 2, (continuous_const.mul continuous_id).add continuous_const,
    fun θ => ?_, fun θ => ?_⟩
  · simp only [normalizedVelocity, (hasDerivAt_circleCurve P 1 θ).deriv, one_mul]
    rw [secant_unitDirection_smul_pos hcpos]
    simp [unitDirection, norm_angleDirection, hc]
  · simp only [Int.cast_one, one_mul]
    rw [hc]; field_simp; ring

/-- The circle traversed clockwise has index `-1`. -/
theorem circleCurve_increment_neg_one {P : ℝ} (hP : 0 < P) :
    HasAngleIncrement (normalizedVelocity (circleCurve P (-1))) P (-1) := by
  set c := 2 * π / P with hc
  have hcpos : 0 < c := by positivity
  refine ⟨fun θ => -c * θ + π / 2 + π,
    ((continuous_const.mul continuous_id).add continuous_const).add continuous_const,
    fun θ => ?_, fun θ => ?_⟩
  · simp only [normalizedVelocity, (hasDerivAt_circleCurve P (-1) θ).deriv]
    rw [secant_unitDirection_smul_neg (by linarith), angleDirection_add_pi]
    simp [unitDirection, norm_angleDirection, neg_mul, hc]
  · push_cast
    rw [hc]; field_simp; ring

/-- **Classification of simple closed curves up to regular homotopy.** -/
theorem exists_regular_homotopy_to_circle {f : ℝ → E2} {P : ℝ}
    (hf : ContDiff ℝ 1 f) (hreg : ∀ θ, deriv f θ ≠ 0) (hP : 0 < P)
    (hp : Function.Periodic f P) (hinj : InjOn f (Ico 0 P)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ G : ℝ × ℝ → E2, ∃ η > 0,
      ContDiff ℝ 1 G ∧
      (∀ s ≤ η, ∀ θ, G (s, θ) = f θ) ∧
      (∀ s, 1 - η ≤ s → ∀ θ, G (s, θ) = circleCurve P ε θ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (fun t => G (s, t)) θ ≠ 0) ∧
      (∀ s, Function.Periodic (fun θ => G (s, θ)) P) := by
  rcases hopf_umlaufsatz hf hreg hP hp hinj with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    have := whitney_graustein hf (contDiff_circleCurve P 1) hreg
      (circleCurve_regular hP one_ne_zero) hP hp
      (by simpa using circleCurve_periodic hP (ε := 1)) one_ne_zero h
      (circleCurve_increment_one hP)
    simpa using this
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have := whitney_graustein hf (contDiff_circleCurve P (-1)) hreg
      (circleCurve_regular hP (by norm_num)) hP hp
      (by simpa using circleCurve_periodic hP (ε := -1)) (by norm_num) h
      (circleCurve_increment_neg_one hP)
    simpa using this

end BenBelgacemBennequin
