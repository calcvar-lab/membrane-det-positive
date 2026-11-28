import BenBelgacemBennequin.GEStatement

/-!
# Finite polynomial perturbations for Whitney's theorem

The eighteen parameters are the coefficients of the nine nonconstant
monomials of degree at most three in each of the two target coordinates.
-/

namespace BenBelgacemBennequin

open scoped BigOperators

noncomputable section

abbrev WhitneyParameter := Fin 18 → ℝ

def whitneyMonomial (j : Fin 9) (x : E2) : ℝ :=
  match j.val with
  | 0 => x 0
  | 1 => x 1
  | 2 => (x 0) ^ 2
  | 3 => x 0 * x 1
  | 4 => (x 1) ^ 2
  | 5 => (x 0) ^ 3
  | 6 => (x 0) ^ 2 * x 1
  | 7 => x 0 * (x 1) ^ 2
  | 8 => (x 1) ^ 3
  | _ => 0

def whitneyCoeffIndex (i : Fin 2) (j : Fin 9) : Fin 18 :=
  ⟨i.val * 9 + j.val, by omega⟩

def whitneyScalarPerturbation (a : WhitneyParameter) (i : Fin 2) (x : E2) : ℝ :=
  ∑ j : Fin 9, a (whitneyCoeffIndex i j) * whitneyMonomial j x

def whitneyPerturbation (a : WhitneyParameter) (x : E2) : E2 :=
  WithLp.toLp 2 (fun i : Fin 2 => whitneyScalarPerturbation a i x)

theorem whitneyPerturbation_apply (a : WhitneyParameter) (x : E2) (i : Fin 2) :
    whitneyPerturbation a x i = whitneyScalarPerturbation a i x := by
  simp [whitneyPerturbation]

theorem whitneyScalarPerturbation_add (a b : WhitneyParameter) (i : Fin 2) (x : E2) :
    whitneyScalarPerturbation (a + b) i x =
      whitneyScalarPerturbation a i x + whitneyScalarPerturbation b i x := by
  unfold whitneyScalarPerturbation
  change (∑ j : Fin 9, (a (whitneyCoeffIndex i j) + b (whitneyCoeffIndex i j)) *
      whitneyMonomial j x) = _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem whitneyScalarPerturbation_smul (r : ℝ) (a : WhitneyParameter)
    (i : Fin 2) (x : E2) :
    whitneyScalarPerturbation (r • a) i x =
      r * whitneyScalarPerturbation a i x := by
  unfold whitneyScalarPerturbation
  change (∑ j : Fin 9, (r * a (whitneyCoeffIndex i j)) *
      whitneyMonomial j x) = _
  calc
    (∑ j : Fin 9, (r * a (whitneyCoeffIndex i j)) * whitneyMonomial j x) =
        ∑ j : Fin 9, r * (a (whitneyCoeffIndex i j) * whitneyMonomial j x) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = r * ∑ j : Fin 9, a (whitneyCoeffIndex i j) * whitneyMonomial j x := by
          rw [Finset.mul_sum]

theorem whitneyPerturbation_add (a b : WhitneyParameter) (x : E2) :
    whitneyPerturbation (a + b) x = whitneyPerturbation a x + whitneyPerturbation b x := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [whitneyPerturbation, whitneyScalarPerturbation_add]

theorem whitneyPerturbation_smul (r : ℝ) (a : WhitneyParameter) (x : E2) :
    whitneyPerturbation (r • a) x = r • whitneyPerturbation a x := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [whitneyPerturbation, whitneyScalarPerturbation_smul]

@[fun_prop]
theorem contDiff_whitneyMonomial (j : Fin 9) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyMonomial j) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => whitneyMonomial j x)
  fin_cases j <;> simp only [whitneyMonomial] <;> fun_prop

theorem contDiff_whitneyPerturbation_joint :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : E2 × WhitneyParameter => whitneyPerturbation q.2 q.1) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : E2 × WhitneyParameter => WithLp.toLp 2
    (fun i : Fin 2 => whitneyScalarPerturbation q.2 i q.1))
  apply PiLp.contDiff_toLp.comp
  rw [contDiff_pi]
  intro i
  unfold whitneyScalarPerturbation
  fun_prop

theorem contDiff_whitneyPerturbation (a : WhitneyParameter) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyPerturbation a) := by
  exact contDiff_whitneyPerturbation_joint.comp (contDiff_id.prodMk contDiff_const)

def whitneyJointPerturbation (q : E2 × WhitneyParameter) : E2 :=
  whitneyPerturbation q.2 q.1

def whitneyPartialXDerivative (q : E2 × WhitneyParameter) : E2 →L[ℝ] E2 :=
  (fderiv ℝ whitneyJointPerturbation q).comp (ContinuousLinearMap.inl ℝ E2 WhitneyParameter)

theorem contDiff_whitneyJointPerturbation :
    ContDiff ℝ (⊤ : ℕ∞) whitneyJointPerturbation :=
  contDiff_whitneyPerturbation_joint

theorem fderiv_whitneyPerturbation_eq_partial (a : WhitneyParameter) (x : E2) :
    fderiv ℝ (whitneyPerturbation a) x = whitneyPartialXDerivative (x, a) := by
  have hpair : HasFDerivAt (fun y : E2 => (y, a))
      (ContinuousLinearMap.inl ℝ E2 WhitneyParameter) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
  have hjointC1 : ContDiff ℝ 1 whitneyJointPerturbation :=
    contDiff_whitneyJointPerturbation.of_le (by exact_mod_cast le_top)
  have hjoint : HasFDerivAt whitneyJointPerturbation
      (fderiv ℝ whitneyJointPerturbation (x, a)) (x, a) :=
    ((hjointC1.contDiffAt (x := (x, a))).differentiableAt one_ne_zero).hasFDerivAt
  have h := hjoint.comp x hpair
  change HasFDerivAt (whitneyPerturbation a)
    (whitneyPartialXDerivative (x, a)) x at h
  exact h.fderiv

theorem continuous_whitneyPartialXDerivative :
    Continuous whitneyPartialXDerivative := by
  have hfd : Continuous (fderiv ℝ whitneyJointPerturbation) :=
    contDiff_whitneyJointPerturbation.continuous_fderiv (by simp)
  unfold whitneyPartialXDerivative
  fun_prop

/-- Uniform C¹ bounds for the parameter-linear polynomial family on each compact.
The same constant controls values and operator norms of spatial derivatives. -/
theorem exists_whitney_compact_C1_bound {K : Set E2} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : WhitneyParameter) (x : E2), x ∈ K →
      ‖whitneyPerturbation a x‖ ≤ C * ‖a‖ ∧
      ‖fderiv ℝ (whitneyPerturbation a) x‖ ≤ C * ‖a‖ := by
  let B : E2 × WhitneyParameter → ℝ := fun q =>
    ‖whitneyJointPerturbation q‖ + ‖whitneyPartialXDerivative q‖
  have hBc : Continuous B := by
    unfold B
    exact contDiff_whitneyJointPerturbation.continuous.norm.add
      (continuous_whitneyPartialXDerivative.norm)
  let S : Set (E2 × WhitneyParameter) := K ×ˢ Metric.sphere (0 : WhitneyParameter) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hImageCompact : IsCompact (B '' S) := hS.image hBc
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    hImageCompact.isBounded
  let C := max R 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro a x hx
  by_cases ha : a = 0
  · subst a
    have hzero : whitneyPerturbation (0 : WhitneyParameter) = 0 := by
      funext y
      have h := whitneyPerturbation_smul (0 : ℝ) (0 : WhitneyParameter) y
      simpa using h
    rw [hzero]
    have hdzero : fderiv ℝ (whitneyPerturbation (0 : WhitneyParameter)) x = 0 := by
      rw [hzero]
      simp
    simp [hzero, hdzero, C]
  · let u : WhitneyParameter := ‖a‖⁻¹ • a
    have hnorm : ‖u‖ = 1 := by
      have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      simp [u, norm_smul, hna]
    have hmem : (x, u) ∈ S := ⟨hx, by simp [hnorm]⟩
    have hBu : B (x, u) ≤ C := by
      have hball := hR ⟨(x, u), hmem, rfl⟩
      have hnonneg : 0 ≤ B (x, u) := by positivity
      have habs : |B (x, u)| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hball
      have hBR : B (x, u) ≤ R := by rwa [abs_of_nonneg hnonneg] at habs
      exact hBR.trans (le_max_left _ _)
    have hdecomp : a = ‖a‖ • u := by
      have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      calc
        a = (‖a‖ * ‖a‖⁻¹) • a := by simp [mul_inv_cancel₀ hna]
        _ = ‖a‖ • (‖a‖⁻¹ • a) := by rw [smul_smul]
        _ = ‖a‖ • u := rfl
    have hval : ‖whitneyPerturbation a x‖ =
        ‖a‖ * ‖whitneyPerturbation u x‖ := by
      have hvalFun : whitneyPerturbation a x = whitneyPerturbation (‖a‖ • u) x :=
        congrArg (fun b => whitneyPerturbation b x) hdecomp
      calc
        ‖whitneyPerturbation a x‖ = ‖whitneyPerturbation (‖a‖ • u) x‖ := by rw [hvalFun]
        _ = ‖‖a‖ • whitneyPerturbation u x‖ := by rw [whitneyPerturbation_smul]
        _ = ‖a‖ * ‖whitneyPerturbation u x‖ := by simp [norm_smul, Real.norm_eq_abs]
    have hderFun : whitneyPerturbation a = ‖a‖ • whitneyPerturbation u := by
      calc
        whitneyPerturbation a = whitneyPerturbation (‖a‖ • u) :=
          congrArg whitneyPerturbation hdecomp
        _ = ‖a‖ • whitneyPerturbation u := by
          funext y
          exact whitneyPerturbation_smul ‖a‖ u y
    have hder : ‖fderiv ℝ (whitneyPerturbation a) x‖ =
        ‖a‖ * ‖fderiv ℝ (whitneyPerturbation u) x‖ := by
      calc
        ‖fderiv ℝ (whitneyPerturbation a) x‖ =
            ‖(‖a‖ • fderiv ℝ (whitneyPerturbation u)) x‖ := by
              rw [hderFun, fderiv_const_smul_field]
        _ = ‖a‖ * ‖fderiv ℝ (whitneyPerturbation u) x‖ := by
              simp [norm_smul, Real.norm_eq_abs]
    have hvalBound : ‖whitneyPerturbation u x‖ ≤ C := by
      have := hBu
      dsimp [B, whitneyJointPerturbation] at this
      nlinarith [norm_nonneg (whitneyPartialXDerivative (x, u))]
    have hderBound : ‖fderiv ℝ (whitneyPerturbation u) x‖ ≤ C := by
      rw [fderiv_whitneyPerturbation_eq_partial]
      have := hBu
      dsimp [B, whitneyJointPerturbation] at this
      nlinarith [norm_nonneg (whitneyPerturbation u x)]
    constructor
    · rw [hval]
      calc ‖a‖ * ‖whitneyPerturbation u x‖ ≤ ‖a‖ * C := mul_le_mul_of_nonneg_left hvalBound (norm_nonneg _)
        _ = C * ‖a‖ := by ring
    · rw [hder]
      calc ‖a‖ * ‖fderiv ℝ (whitneyPerturbation u) x‖ ≤ ‖a‖ * C := mul_le_mul_of_nonneg_left hderBound (norm_nonneg _)
        _ = C * ‖a‖ := by ring

private def centeredScalarCoefficients (d : Fin 3) (A B C : ℝ) : Fin 9 → ℝ :=
  match d.val with
  | 0 => ![A, B, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![2 * C * A, 2 * C * B, A ^ 2, 2 * A * B, B ^ 2, 0, 0, 0, 0]
  | _ => ![3 * C ^ 2 * A, 3 * C ^ 2 * B, 3 * C * A ^ 2, 6 * C * A * B,
    3 * C * B ^ 2, A ^ 3, 3 * A ^ 2 * B, 3 * A * B ^ 2, B ^ 3]

private theorem centeredPolynomial_identity (d : Fin 3) (A B C X Y : ℝ) :
    (∑ j : Fin 9, centeredScalarCoefficients d A B C j * whitneyMonomial j
      (WithLp.toLp 2 ![X, Y])) =
      (A * X + B * Y + C) ^ (d.val + 1) - C ^ (d.val + 1) := by
  fin_cases d <;> norm_num [centeredScalarCoefficients, whitneyMonomial,
    Fin.sum_univ_succ] <;> ring

/-- The basis contains each translated polynomial needed in the transversality
argument: a centered linear form to powers one, two, and three. -/
theorem exists_whitneyPerturbation_centered (α : E2) (ℓ : E2 →ₗ[ℝ] ℝ)
    (d : Fin 3) (x : E2) :
    ∃ a : WhitneyParameter, ∀ y : E2,
      whitneyPerturbation a y =
        ((ℓ (y - x)) ^ (d.val + 1) - (ℓ (-x)) ^ (d.val + 1)) • α := by
  let A := ℓ (basisVector 0)
  let B := ℓ (basisVector 1)
  let C := -(A * x 0 + B * x 1)
  let c : Fin 2 → Fin 9 → ℝ := fun i j => α i * centeredScalarCoefficients d A B C j
  let a : WhitneyParameter := fun k =>
    if h : k.val < 9 then c 0 ⟨k.val, by omega⟩ else c 1 ⟨k.val - 9, by omega⟩
  refine ⟨a, ?_⟩
  intro y
  apply WithLp.ofLp_injective 2
  funext i
  rw [whitneyPerturbation_apply]
  change whitneyScalarPerturbation a i y = _
  have hcoeff : ∀ j : Fin 9, a (whitneyCoeffIndex i j) =
      α i * centeredScalarCoefficients d A B C j := by
    intro j
    fin_cases i <;> simp [a, c, whitneyCoeffIndex]
  simp only [whitneyScalarPerturbation]
  rw [Finset.sum_congr rfl (fun j _ => by rw [hcoeff j])]
  calc
    (∑ j : Fin 9, (α i * centeredScalarCoefficients d A B C j) *
        whitneyMonomial j y) =
        α i * ∑ j : Fin 9, centeredScalarCoefficients d A B C j * whitneyMonomial j y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = α i * ((A * y 0 + B * y 1 + C) ^ (d.val + 1) - C ^ (d.val + 1)) := by
          have hy : y = WithLp.toLp 2 ![y 0, y 1] := by
            apply WithLp.ofLp_injective 2
            funext j
            fin_cases j <;> simp
          have hpoly := centeredPolynomial_identity d A B C (y 0) (y 1)
          have hsum : (∑ j : Fin 9, centeredScalarCoefficients d A B C j *
              whitneyMonomial j y) =
              (A * y 0 + B * y 1 + C) ^ (d.val + 1) - C ^ (d.val + 1) := by
            rw [hy]
            exact hpoly
          rw [hsum]
    _ = ((ℓ (y - x)) ^ (d.val + 1) - (ℓ (-x)) ^ (d.val + 1)) * α i := by
          have hℓ : ℓ (y - x) = A * y 0 + B * y 1 + C := by
            rw [plane_vector_expansion (y - x), map_add, map_smul, map_smul]
            simp [A, B, C]
            ring
          have hℓ0 : ℓ (-x) = C := by
            rw [plane_vector_expansion (-x), map_add, map_smul, map_smul]
            simp [A, B, C]
            ring
          rw [hℓ, hℓ0]
          ring

end

end BenBelgacemBennequin
