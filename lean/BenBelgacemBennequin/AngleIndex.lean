import BenBelgacemBennequin.AngleInterpolation
import BenBelgacemBennequin.CurveCentering

/-!
# Integer angle increments and regular centered families

Existence and uniqueness of the integer increment are proved for every
periodic continuous unit field. This includes normalized velocities of
closed regular plane curves. Simplicity is not used and no ±1 conclusion
is claimed. Equal nonzero increments give a continuous family of centered
closed regular curves, also continuous in the spatial derivative.
-/

namespace BenBelgacemBennequin

/-- A real continuous angle lift with integer increment over the period P. -/
def HasAngleIncrement (q : ℝ → E2) (P : ℝ) (k : ℤ) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ t, angleDirection (φ t) = q t) ∧
    (∀ t, φ (t + P) = φ t + (k : ℝ) * (2 * Real.pi))

theorem HasAngleIncrement.unique {q : ℝ → E2} {P : ℝ} {k l : ℤ}
    (hk : HasAngleIncrement q P k) (hl : HasAngleIncrement q P l) : k = l := by
  obtain ⟨φ, hcφ, heφ, hiφ⟩ := hk
  obtain ⟨ψ, hcψ, heψ, hiψ⟩ := hl
  exact angle_increment_unique hcφ hcψ (fun t => (heφ t).trans (heψ t).symm) hiφ hiψ

theorem existsUnique_angle_increment {q : ℝ → E2} (hq : Continuous q)
    (hnorm : ∀ t, ‖q t‖ = 1) {P : ℝ} (hp : Function.Periodic q P) :
    ∃! k : ℤ, HasAngleIncrement q P k := by
  obtain ⟨φ, k, hc, he, hi⟩ := exists_periodic_angle_lift hq hnorm hp
  refine ⟨k, ⟨φ, hc, he, hi⟩, fun l hl => ?_⟩
  exact hl.unique ⟨φ, hc, he, hi⟩

theorem existsUnique_velocity_angle_increment {f : ℝ → E2} (hf : ContDiff ℝ 1 f)
    (hreg : ∀ t, deriv f t ≠ 0) {P : ℝ} (hp : Function.Periodic f P) :
    ∃! k : ℤ, HasAngleIncrement (normalizedVelocity f) P k :=
  existsUnique_angle_increment (continuous_normalizedVelocity hf hreg)
    (norm_normalizedVelocity hreg) (periodic_normalizedVelocity hp)

/-- Our convention assigns increment +1 to the counterclockwise unit circle. -/
theorem angleIncrement_standard_circle :
    HasAngleIncrement (normalizedVelocity angleDirection) (2 * Real.pi) 1 := by
  refine ⟨fun t => t + Real.pi / 2, continuous_id.add continuous_const, ?_, ?_⟩
  · intro t
    simp only [normalizedVelocity, deriv_angleDirection, unitDirection,
      norm_angleDirection, inv_one, one_smul]
  · intro t
    simp only [Int.cast_one, one_mul]
    ring

/-- Equal nonzero increments suffice to connect the centered primitives.
The family is C¹ in the spatial variable and continuous with its spatial
derivative; differentiability in the time variable remains a separate step. -/
theorem exists_centered_family_of_common_angle_increment {q₀ q₁ : ℝ → E2}
    {P : ℝ} (hP : 0 < P) {k : ℤ} (hk : k ≠ 0)
    (h₀ : HasAngleIncrement q₀ P k) (h₁ : HasAngleIncrement q₁ P k) :
    ∃ H : ℝ × ℝ → E2,
      Continuous H ∧
      Continuous (fun p : ℝ × ℝ => deriv (fun t => H (p.1, t)) p.2) ∧
      (∀ s, ContDiff ℝ 1 (fun t => H (s, t))) ∧
      (∀ s, Function.Periodic (fun t => H (s, t)) P) ∧
      (∀ s t, deriv (fun θ => H (s, θ)) t ≠ 0) ∧
      (∀ t, H (0, t) = centeredPrimitive q₀ P t) ∧
      (∀ t, H (1, t) = centeredPrimitive q₁ P t) := by
  obtain ⟨φ₀, hc₀, he₀, hi₀⟩ := h₀
  obtain ⟨φ₁, hc₁, he₁, hi₁⟩ := h₁
  let q := interpolatedDirections φ₀ φ₁
  have hcq : Continuous q := continuous_interpolatedDirections hc₀ hc₁
  have hr := centeredAngleFamily_regular hc₀ hc₁ hP hk hi₀ hi₁
  refine ⟨centeredFamily q P, continuous_centeredFamily hcq P,
    continuous_deriv_centeredFamily hcq P,
    fun s => (hr s).1, fun s => (hr s).2.1, fun s => (hr s).2.2, ?_, ?_⟩
  · intro t
    change centeredFamily (interpolatedDirections φ₀ φ₁) P (0, t) = _
    rw [centeredAngleFamily_start]
    have he : (fun θ => angleDirection (φ₀ θ)) = q₀ := funext he₀
    rw [he]
  · intro t
    change centeredFamily (interpolatedDirections φ₀ φ₁) P (1, t) = _
    rw [centeredAngleFamily_end]
    have he : (fun θ => angleDirection (φ₁ θ)) = q₁ := funext he₁
    rw [he]

end BenBelgacemBennequin
