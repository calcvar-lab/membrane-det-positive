import BenBelgacemBennequin.SO3Paths
import BenBelgacemBennequin.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Smooth paths of rotations

Explicit smooth paths in `SO(3)` built from rotations about the coordinate
axes (Euler angles): a path from the identity to a rotation sending a given
unit vector to the north pole, and a path from the identity to the half-turn
about the first axis. These are the two rotation paths used in the proof of
(T). Rotations act on `E3` by matrix multiplication and are isometries.
-/

namespace BenBelgacemBennequin

open Real Matrix

noncomputable section

/-- Rotation by `θ` about the third axis. -/
def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1]

/-- Rotation by `θ` about the second axis. -/
def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos θ, 0, sin θ; 0, 1, 0; -sin θ, 0, cos θ]

/-- Rotation by `θ` about the first axis. -/
def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, cos θ, -sin θ; 0, sin θ, cos θ]

theorem rotZ_mem (θ : ℝ) : rotZ θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [sin_sq_add_cos_sq θ]
  · simp [rotZ, Matrix.det_fin_three]; nlinarith [sin_sq_add_cos_sq θ]

theorem rotY_mem (θ : ℝ) : rotY θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotY, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [sin_sq_add_cos_sq θ]
  · simp [rotY, Matrix.det_fin_three]; nlinarith [sin_sq_add_cos_sq θ]

theorem rotX_mem (θ : ℝ) : rotX θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [sin_sq_add_cos_sq θ]
  · simp [rotX, Matrix.det_fin_three]; nlinarith [sin_sq_add_cos_sq θ]

theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ]
theorem rotY_zero : rotY 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotY]
theorem rotX_zero : rotX 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotX]

/-- Matrix action on `E3`. -/
def rotApply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)

@[simp] theorem rotApply_one (x : E3) : rotApply 1 x = x := by
  simp [rotApply]

theorem rotApply_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    rotApply (A * B) x = rotApply A (rotApply B x) := by
  simp [rotApply, mulVec_mulVec]

theorem rotApply_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) (i : Fin 3) :
    rotApply A x i = ∑ j, A i j * x j := by
  simp [rotApply, mulVec, dotProduct]

/-- Orthogonal matrices act by isometries. -/
theorem norm_rotApply {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ orthogonalGroup (Fin 3) ℝ) (x : E3) : ‖rotApply A x‖ = ‖x‖ := by
  have hAA : Aᵀ * A = 1 := by rw [Matrix.mem_orthogonalGroup_iff'] at hA; exact hA
  have hinner : inner ℝ (rotApply A x) (rotApply A x) = inner ℝ x x := by
    simp only [rotApply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hAA, one_mulVec]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hinner

/-- A smooth family of matrices acts smoothly on `E3`, jointly in time and
space. -/
theorem contDiff_rotApply_family {n : WithTop ℕ∞} {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, ContDiff ℝ n (fun t => M t i j)) :
    ContDiff ℝ n (fun p : ℝ × E3 => rotApply (M p.1) p.2) := by
  rw [contDiff_piLp]
  intro i
  simp only [rotApply_apply]
  refine ContDiff.sum (fun j _ => ?_)
  exact ((hM i j).comp contDiff_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd)

/-- Entrywise smoothness is stable under products of matrix families. -/
theorem contDiff_mul_family {n : WithTop ℕ∞} {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun t => A t i j))
    (hB : ∀ i j, ContDiff ℝ n (fun t => B t i j)) :
    ∀ i j, ContDiff ℝ n (fun t => (A t * B t) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun k _ => (hA i k).mul (hB k j))

theorem contDiff_rotZ_family {n : WithTop ℕ∞} (c : ℝ) :
    ∀ i j, ContDiff ℝ n (fun t => rotZ (c * t) i j) := by
  have hcos : ContDiff ℝ n (fun t : ℝ => cos (c * t)) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ n (fun t : ℝ => sin (c * t)) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotZ] <;> first
    | exact hcos | exact hsin | exact hsin.neg | exact contDiff_const

theorem contDiff_rotY_family {n : WithTop ℕ∞} (c : ℝ) :
    ∀ i j, ContDiff ℝ n (fun t => rotY (c * t) i j) := by
  have hcos : ContDiff ℝ n (fun t : ℝ => cos (c * t)) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ n (fun t : ℝ => sin (c * t)) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotY] <;> first
    | exact hcos | exact hsin | exact hsin.neg | exact contDiff_const

theorem contDiff_rotX_family {n : WithTop ℕ∞} (c : ℝ) :
    ∀ i j, ContDiff ℝ n (fun t => rotX (c * t) i j) := by
  have hcos : ContDiff ℝ n (fun t : ℝ => cos (c * t)) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ n (fun t : ℝ => sin (c * t)) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotX] <;> first
    | exact hcos | exact hsin | exact hsin.neg | exact contDiff_const

/-- The north pole `N = (0, 0, 1)`. -/
def northPole : E3 := EuclideanSpace.single 2 1

theorem norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

/-- **Rotation path to the north pole.** For every unit vector `p` there is
a smooth path of rotations from the identity to a rotation sending `p` to the
north pole. -/
theorem exists_rotation_path_to_north {p : E3} (hp : ‖p‖ = 1) :
    ∃ M : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ t, M t ∈ specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ n : WithTop ℕ∞, ∀ i j, ContDiff ℝ n (fun t => M t i j)) ∧
      M 0 = 1 ∧ rotApply (M 1) p = northPole := by
  -- spherical coordinates through two complex arguments
  set z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I with hz
  set r : ℝ := ‖z‖ with hr
  set w : ℂ := (p 2 : ℂ) + (r : ℂ) * Complex.I with hw
  set lam := Complex.arg z
  set phi := Complex.arg w
  have hzre : z.re = p 0 := by simp [hz]
  have hzim : z.im = p 1 := by simp [hz]
  have hwre : w.re = p 2 := by simp [hw]
  have hwim : w.im = r := by simp [hw]
  have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply, hzre, hzim]; ring
  have hw1 : ‖w‖ = 1 := by
    have h2 : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hwre, hwim]
      have := norm_sq_E3 p
      rw [hp] at this
      nlinarith
    nlinarith [norm_nonneg w]
  have hc1 : r * cos lam = p 0 := by rw [hr, Complex.norm_mul_cos_arg, hzre]
  have hs1 : r * sin lam = p 1 := by rw [hr, Complex.norm_mul_sin_arg, hzim]
  have hc2 : cos phi = p 2 := by
    have := Complex.norm_mul_cos_arg w; rw [hw1, one_mul, hwre] at this; exact this
  have hs2 : sin phi = r := by
    have := Complex.norm_mul_sin_arg w; rw [hw1, one_mul, hwim] at this; exact this
  have hrp : r ^ 2 + p 2 ^ 2 = 1 := by
    have := norm_sq_E3 p; rw [hp] at this; nlinarith
  refine ⟨fun t => rotY (-phi * t) * rotZ (-lam * t), fun t => ?_, fun n => ?_, ?_, ?_⟩
  · exact Submonoid.mul_mem _ (rotY_mem _) (rotZ_mem _)
  · exact contDiff_mul_family (contDiff_rotY_family _) (contDiff_rotZ_family _)
  · simp [rotY_zero, rotZ_zero]
  · rw [rotApply_mul]
    have hsc := sin_sq_add_cos_sq lam
    ext i
    fin_cases i <;>
      simp [rotApply_apply, rotY, rotZ, Fin.sum_univ_three, northPole, cos_neg, sin_neg]
    · rw [hc2, hs2, ← hc1, ← hs1]; linear_combination p 2 * r * hsc
    · rw [← hc1, ← hs1]; ring
    · rw [hc2, hs2, ← hc1, ← hs1]; linear_combination r ^ 2 * hsc + hrp

/-- **Half-turn path.** A smooth path of rotations from the identity to the
half-turn about the first axis, which maps `(cos θ, -sin θ, 0)` to
`(cos θ, sin θ, 0)`. -/
theorem halfTurn_path :
    (∀ t, rotX (π * t) ∈ specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ n : WithTop ℕ∞, ∀ i j, ContDiff ℝ n (fun t => rotX (π * t) i j)) ∧
      rotX (π * 0) = 1 ∧
      ∀ θ : ℝ, rotApply (rotX (π * 1))
          (WithLp.toLp 2 ![cos θ, -sin θ, 0]) = WithLp.toLp 2 ![cos θ, sin θ, 0] := by
  refine ⟨fun t => rotX_mem _, fun n => contDiff_rotX_family _, by simp [rotX_zero], ?_⟩
  intro θ
  ext i
  fin_cases i <;> simp [rotApply_apply, rotX, Fin.sum_univ_three]

/-- A continuous matrix family in `SO(3)` gives a path in Codex's `SO3` type. -/
def so3PathOfFamily (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ t, M t ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hc : ∀ i j, Continuous (fun t => M t i j)) :
    SO3Path ⟨M 0, hM 0⟩ ⟨M 1, hM 1⟩ where
  toFun t := ⟨M t, hM t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi; intro i; apply continuous_pi; intro j
    exact (hc i j).comp continuous_subtype_val
  source' := rfl
  target' := rfl

end

end BenBelgacemBennequin
