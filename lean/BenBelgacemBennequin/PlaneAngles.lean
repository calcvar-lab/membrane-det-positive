import BenBelgacemBennequin.EuclideanPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuous angle lifts for plane unit directions

A continuous unit-vector field on the real line has a continuous real angle
lift. For a periodic field its angle increment is a fixed integer multiple
of 2π. This does not determine the integer or prove the turning theorem.
-/

namespace BenBelgacemBennequin

open Set

noncomputable def angleDirection (a : ℝ) : E2 :=
  Real.cos a • basisVector 0 + Real.sin a • basisVector 1

@[simp] theorem angleDirection_zero_coord (a : ℝ) : angleDirection a 0 = Real.cos a := by
  simp [angleDirection, basisVector]

@[simp] theorem angleDirection_one_coord (a : ℝ) : angleDirection a 1 = Real.sin a := by
  simp [angleDirection, basisVector]

theorem norm_angleDirection (a : ℝ) : ‖angleDirection a‖ = 1 := by
  have h : ‖angleDirection a‖ ^ 2 = 1 := by
    rw [norm_sq_plane, angleDirection_zero_coord, angleDirection_one_coord]
    nlinarith [Real.sin_sq_add_cos_sq a]
  nlinarith [norm_nonneg (angleDirection a)]

theorem continuous_angleDirection : Continuous angleDirection :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem contDiff_angleDirection {n : WithTop ℕ∞} : ContDiff ℝ n angleDirection :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem hasDerivAt_angleDirection (a : ℝ) :
    HasDerivAt angleDirection (angleDirection (a + Real.pi / 2)) a := by
  have hfun : (fun t => Real.cos t • basisVector 0 + Real.sin t • basisVector 1) =
      angleDirection := rfl
  have hd : HasDerivAt (fun t => Real.cos t • basisVector 0 + Real.sin t • basisVector 1)
      (-Real.sin a • basisVector 0 + Real.cos a • basisVector 1) a :=
    ((Real.hasDerivAt_cos a).smul_const (basisVector 0)).add
      ((Real.hasDerivAt_sin a).smul_const (basisVector 1))
  convert hd using 1
  · exact hfun
  · simp [angleDirection, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem deriv_angleDirection (a : ℝ) :
    deriv angleDirection a = angleDirection (a + Real.pi / 2) :=
  (hasDerivAt_angleDirection a).deriv

theorem angleDirection_regular (a : ℝ) : deriv angleDirection a ≠ 0 := by
  rw [deriv_angleDirection]
  exact norm_ne_zero_iff.mp (by rw [norm_angleDirection]; norm_num)

noncomputable def planeToComplex (x : E2) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

@[simp] theorem planeToComplex_re (x : E2) : (planeToComplex x).re = x 0 := by
  simp [planeToComplex]

@[simp] theorem planeToComplex_im (x : E2) : (planeToComplex x).im = x 1 := by
  simp [planeToComplex]

theorem norm_planeToComplex (x : E2) : ‖planeToComplex x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, norm_sq_plane]
  simp only [planeToComplex_re, planeToComplex_im, pow_two]

theorem continuous_planeToComplex : Continuous planeToComplex := by
  exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
    ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).mul
      continuous_const)

theorem planeToComplex_injective : Function.Injective planeToComplex := by
  intro x y h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change x 0 = y 0
    simpa only [planeToComplex_re] using hr
  · change x 1 = y 1
    simpa only [planeToComplex_im] using hi

theorem planeToComplex_angleDirection (a : ℝ) :
    planeToComplex (angleDirection a) = (Circle.exp a : ℂ) := by
  apply Complex.ext
  · simp only [planeToComplex_re, angleDirection_zero_coord,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · simp only [planeToComplex_im, angleDirection_one_coord,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem angleDirection_eq_iff_exp_eq (a b : ℝ) :
    angleDirection a = angleDirection b ↔ Circle.exp a = Circle.exp b := by
  constructor
  · intro h
    apply Circle.coe_injective
    rw [← planeToComplex_angleDirection, ← planeToComplex_angleDirection, h]
  · intro h
    apply planeToComplex_injective
    rw [planeToComplex_angleDirection, planeToComplex_angleDirection, h]

theorem exists_circle_angle_lift (Q : C(ℝ, Circle)) :
    ∃ φ : C(ℝ, ℝ), ∀ t, Circle.exp (φ t) = Q t := by
  obtain ⟨φ, hφ, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts Q 0
    (Complex.arg (Q 0)) (Circle.exp_arg (Q 0))
  exact ⟨φ, fun t => congrFun hφ.2 t⟩

noncomputable def unitPlaneCircle (x : E2) (hx : ‖x‖ = 1) : Circle :=
  ⟨planeToComplex x, by
    change dist (planeToComplex x) 0 = 1
    simpa only [dist_zero_right, norm_planeToComplex] using hx⟩

/-- Continuous angle lift from the covering-space lifting theorem. -/
theorem exists_continuous_angle_lift {q : ℝ → E2} (hq : Continuous q)
    (hnorm : ∀ t, ‖q t‖ = 1) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t, angleDirection (φ t) = q t := by
  let Q : C(ℝ, Circle) :=
    ⟨fun t => unitPlaneCircle (q t) (hnorm t),
      (continuous_planeToComplex.comp hq).subtype_mk (fun t =>
        (unitPlaneCircle (q t) (hnorm t)).property)⟩
  obtain ⟨φ, hφ⟩ := exists_circle_angle_lift Q
  refine ⟨φ, φ.continuous, fun t => ?_⟩
  apply planeToComplex_injective
  rw [planeToComplex_angleDirection]
  exact congrArg (fun z : Circle => (z : ℂ)) (hφ t)

/-- Uniqueness of a lift makes its period increment constant. -/
theorem angle_lift_period_increment {Q : ℝ → Circle}
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hlift : ∀ t, Circle.exp (φ t) = Q t)
    {P : ℝ} (hp : Function.Periodic Q P) :
    ∃ k : ℤ, ∀ t, φ (t + P) = φ t + (k : ℝ) * (2 * Real.pi) := by
  have hstart : Circle.exp (φ P) = Circle.exp (φ 0) := by
    rw [hlift, hlift]
    simpa only [zero_add] using hp 0
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hstart
  refine ⟨k, fun t => ?_⟩
  have he : (fun t => φ (t + P)) = (fun t => φ t + (k : ℝ) * (2 * Real.pi)) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (hφ.comp (continuous_id.add continuous_const)) (hφ.add continuous_const)
      (a := (0 : ℝ))
    · funext θ
      change Circle.exp (φ (θ + P)) = Circle.exp (φ θ + (k : ℝ) * (2 * Real.pi))
      rw [(Circle.exp_eq_exp.mpr ⟨k, rfl⟩ :
        Circle.exp (φ θ + (k : ℝ) * (2 * Real.pi)) = Circle.exp (φ θ)), hlift, hlift, hp]
    · change φ (0 + P) = φ 0 + (k : ℝ) * (2 * Real.pi)
      simpa only [zero_add] using hk
  exact congrFun he t

/-- Every periodic continuous unit direction has an angle lift with a
fixed integer increment. The integer is not assumed to be nonzero. -/
theorem exists_periodic_angle_lift {q : ℝ → E2} (hq : Continuous q)
    (hnorm : ∀ t, ‖q t‖ = 1) {P : ℝ} (hp : Function.Periodic q P) :
    ∃ φ : ℝ → ℝ, ∃ k : ℤ, Continuous φ ∧
      (∀ t, angleDirection (φ t) = q t) ∧
      (∀ t, φ (t + P) = φ t + (k : ℝ) * (2 * Real.pi)) := by
  obtain ⟨φ, hφ, hlift⟩ := exists_continuous_angle_lift hq hnorm
  have hperiod : Function.Periodic (fun t => Circle.exp (φ t)) P := by
    intro t
    apply (angleDirection_eq_iff_exp_eq _ _).mp
    rw [hlift, hlift, hp]
  obtain ⟨k, hk⟩ := angle_lift_period_increment hφ (fun _ => rfl) hperiod
  exact ⟨φ, k, hφ, hlift, hk⟩

/-- Two continuous real angle lifts of the same field differ by a single
integer multiple of 2π on the whole real line. -/
theorem angle_lifts_differ_by_constant {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (he : ∀ t, angleDirection (φ t) = angleDirection (ψ t)) :
    ∃ n : ℤ, ∀ t, φ t = ψ t + (n : ℝ) * (2 * Real.pi) := by
  have he0 := (angleDirection_eq_iff_exp_eq _ _).mp (he 0)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp he0
  refine ⟨n, fun t => ?_⟩
  have hfun : φ = (fun t => ψ t + (n : ℝ) * (2 * Real.pi)) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq hφ (hψ.add continuous_const) (a := (0 : ℝ))
    · funext t
      change Circle.exp (φ t) = Circle.exp (ψ t + (n : ℝ) * (2 * Real.pi))
      have hnexp : Circle.exp (ψ t + (n : ℝ) * (2 * Real.pi)) = Circle.exp (ψ t) :=
        Circle.exp_eq_exp.mpr ⟨n, rfl⟩
      rw [hnexp]
      exact (angleDirection_eq_iff_exp_eq _ _).mp (he t)
    · exact hn
  exact congrFun hfun t

/-- The integer increment is independent of the chosen continuous angle lift. -/
theorem angle_increment_unique {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (he : ∀ t, angleDirection (φ t) = angleDirection (ψ t))
    {P : ℝ} {k l : ℤ}
    (hk : ∀ t, φ (t + P) = φ t + (k : ℝ) * (2 * Real.pi))
    (hl : ∀ t, ψ (t + P) = ψ t + (l : ℝ) * (2 * Real.pi)) : k = l := by
  obtain ⟨n, hn⟩ := angle_lifts_differ_by_constant hφ hψ he
  have hkp := hk 0
  have hlp := hl 0
  simp only [zero_add] at hkp hlp
  rw [hn P, hn 0] at hkp
  have heq : (k : ℝ) = l := by nlinarith [Real.pi_pos]
  exact_mod_cast heq

end BenBelgacemBennequin
