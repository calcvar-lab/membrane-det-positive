import BenBelgacemBennequin.GEWhitneyJets
import BenBelgacemBennequin.GEWhitneyFamily
import BenBelgacemBennequin.GEWhitneyTransversality
import BenBelgacemBennequin.GEWhitneyDensity

/-!
# Parameterized Whitney jet maps

This file begins the explicit verification of the three transversality maps.
The first map records the four entries of the spatial derivative of
`h + whitneyPerturbation a`.  We package the perturbation jointly in `(x,a)`;
its spatial derivative is therefore a smooth function of both variables.
-/

namespace BenBelgacemBennequin

open MeasureTheory

noncomputable section

def whitneyPerturbedJoint (h : E2 → E2) (q : E2 × WhitneyParameter) : E2 :=
  h q.1 + whitneyPerturbation q.2 q.1

theorem contDiff_whitneyPerturbedJoint {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyPerturbedJoint h) := by
  unfold whitneyPerturbedJoint
  exact (hh.comp contDiff_fst).add contDiff_whitneyPerturbation_joint

def whitneyPerturbedSpatialDerivative (h : E2 → E2)
    (q : E2 × WhitneyParameter) : E2 →L[ℝ] E2 :=
  (fderiv ℝ (whitneyPerturbedJoint h) q).comp
    (ContinuousLinearMap.inl ℝ E2 WhitneyParameter)

def whitneyMatrixCoordinate (k : Fin 4) : Fin 2 × Fin 2 :=
  (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)

def whitneyMatrixLinearMap (v : Fin 4 → ℝ) : E2 →L[ℝ] E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
    v ⟨2 * i.val, by omega⟩ • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E2 →L[ℝ] ℝ) +
      v ⟨2 * i.val + 1, by omega⟩ •
        (EuclideanSpace.proj (𝕜 := ℝ) 1 : E2 →L[ℝ] ℝ))

theorem whitneyMatrixLinearMap_apply_basis (v : Fin 4 → ℝ) (i j : Fin 2) :
    whitneyMatrixLinearMap v (basisVector j) i = v ⟨2 * i.val + j.val, by omega⟩ := by
  fin_cases i <;> fin_cases j <;>
    simp [whitneyMatrixLinearMap, basisVector, EuclideanSpace.proj]

/-- The four first-order degeneracy equations, as a map to `Fin 4 → ℝ`. -/
def whitneyBad1Map (h : E2 → E2) (q : E2 × WhitneyParameter) : Fin 4 → ℝ :=
  fun k => whitneyPerturbedSpatialDerivative h q
    (basisVector (whitneyMatrixCoordinate k).2) (whitneyMatrixCoordinate k).1


/-- Every linear map of the plane occurs as the first jet of a member of the
parameter family. The constant term needed to center the linear form is
already represented by the degree-one coefficients through `exists_...centered`. -/
theorem exists_whitney_parameter_with_linear_perturbation (A : E2 →L[ℝ] E2) :
    ∃ a : WhitneyParameter, ∀ y : E2, whitneyPerturbation a y = A y := by
  let ℓ₀ : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 0 : E2 →L[ℝ] ℝ).toLinearMap
  let ℓ₁ : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 1 : E2 →L[ℝ] ℝ).toLinearMap
  obtain ⟨a₀, ha₀⟩ := exists_whitneyPerturbation_centered (A (basisVector 0)) ℓ₀ 0 0
  obtain ⟨a₁, ha₁⟩ := exists_whitneyPerturbation_centered (A (basisVector 1)) ℓ₁ 0 0
  refine ⟨a₀ + a₁, ?_⟩
  intro y
  have h₀ : whitneyPerturbation a₀ y = y 0 • A (basisVector 0) := by
    simpa [ℓ₀] using ha₀ y
  have h₁ : whitneyPerturbation a₁ y = y 1 • A (basisVector 1) := by
    simpa [ℓ₁] using ha₁ y
  calc
    whitneyPerturbation (a₀ + a₁) y =
        y 0 • A (basisVector 0) + y 1 • A (basisVector 1) := by
          rw [whitneyPerturbation_add, h₀, h₁]
    _ = A y := by
      rw [plane_vector_expansion y]
      simp [map_add, map_smul, basisVector]

theorem contDiff_whitneyPerturbedSpatialDerivative {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyPerturbedSpatialDerivative h) := by
  unfold whitneyPerturbedSpatialDerivative
  have hD := (contDiff_whitneyPerturbedJoint hh).fderiv_right
    (m := (⊤ : ℕ∞)) (by exact le_of_eq (by rfl))
  exact hD.clm_comp contDiff_const

theorem contDiff_whitneyBad1Map {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyBad1Map h) := by
  unfold whitneyBad1Map
  rw [contDiff_pi]
  intro k
  let ij := whitneyMatrixCoordinate k
  have hEval' : ContDiff ℝ (⊤ : ℕ∞) (fun q : E2 × WhitneyParameter =>
      whitneyPerturbedSpatialDerivative h q (basisVector ij.2) ij.1) := by
    have hc : ContDiff ℝ (⊤ : ℕ∞)
        (fun _ : E2 × WhitneyParameter => basisVector ij.2) := contDiff_const
    have h := (contDiff_whitneyPerturbedSpatialDerivative hh).clm_apply hc
    exact (EuclideanSpace.proj ij.1).contDiff.comp h
  simpa [ij] using hEval'

theorem contDiffOn_whitneyBad1Map {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (U : Set (E2 × WhitneyParameter)) :
    ContDiffOn ℝ 1 (whitneyBad1Map h) U :=
  (contDiff_whitneyBad1Map hh).contDiffOn.of_le (by exact_mod_cast le_top)

def whitneyDeterminantJoint (h : E2 → E2) (q : E2 × WhitneyParameter) : ℝ :=
  whitneyBad1Map h q 0 * whitneyBad1Map h q 3 -
    whitneyBad1Map h q 1 * whitneyBad1Map h q 2

def whitneyDeterminantLinearVariation (h : E2 → E2) (a b : WhitneyParameter)
    (x : E2) : ℝ :=
  whitneyBad1Map h (x, a) 0 *
      fderiv ℝ (whitneyPerturbation b) x (basisVector 1) 1 +
    fderiv ℝ (whitneyPerturbation b) x (basisVector 0) 0 *
      whitneyBad1Map h (x, a) 3 -
    (whitneyBad1Map h (x, a) 1 *
      fderiv ℝ (whitneyPerturbation b) x (basisVector 0) 1 +
    fderiv ℝ (whitneyPerturbation b) x (basisVector 1) 0 *
      whitneyBad1Map h (x, a) 2)

def whitneyDeterminantQuadraticVariation (b : WhitneyParameter) (x : E2) : ℝ :=
  fderiv ℝ (whitneyPerturbation b) x (basisVector 0) 0 *
      fderiv ℝ (whitneyPerturbation b) x (basisVector 1) 1 -
    fderiv ℝ (whitneyPerturbation b) x (basisVector 1) 0 *
      fderiv ℝ (whitneyPerturbation b) x (basisVector 0) 1

private theorem contDiff_whitneyDirectionDerivativeEntry (b : WhitneyParameter)
    (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E2 => fderiv ℝ (whitneyPerturbation b) x (basisVector j) i) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E2 => fderiv ℝ (whitneyPerturbation b) x) :=
    (contDiff_whitneyPerturbation b).fderiv_right
      (m := (⊤ : ℕ∞)) (by exact le_of_eq (by rfl))
  have hApp : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E2 => fderiv ℝ (whitneyPerturbation b) x (basisVector j)) :=
    hD.clm_apply contDiff_const
  exact (EuclideanSpace.proj i).contDiff.comp hApp

private theorem contDiff_whitneyBad1Map_slice {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => whitneyBad1Map h (x, a)) := by
  exact (contDiff_whitneyBad1Map hh).comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_whitneyDeterminantLinearVariation {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a b : WhitneyParameter) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyDeterminantLinearVariation h a b) := by
  have hM := contDiff_whitneyBad1Map_slice hh a
  have hM0 := (contDiff_pi.mp hM) (0 : Fin 4)
  have hM1 := (contDiff_pi.mp hM) (1 : Fin 4)
  have hM2 := (contDiff_pi.mp hM) (2 : Fin 4)
  have hM3 := (contDiff_pi.mp hM) (3 : Fin 4)
  have hN00 := contDiff_whitneyDirectionDerivativeEntry b 0 0
  have hN01 := contDiff_whitneyDirectionDerivativeEntry b 0 1
  have hN10 := contDiff_whitneyDirectionDerivativeEntry b 1 0
  have hN11 := contDiff_whitneyDirectionDerivativeEntry b 1 1
  change ContDiff ℝ (⊤ : ℕ∞) (fun x =>
    whitneyBad1Map h (x, a) 0 * fderiv ℝ (whitneyPerturbation b) x
        (basisVector 1) 1 +
    fderiv ℝ (whitneyPerturbation b) x (basisVector 0) 0 *
        whitneyBad1Map h (x, a) 3 -
    (whitneyBad1Map h (x, a) 1 * fderiv ℝ (whitneyPerturbation b) x
        (basisVector 0) 1 +
      fderiv ℝ (whitneyPerturbation b) x (basisVector 1) 0 *
        whitneyBad1Map h (x, a) 2))
  exact (hM0.mul hN11).add (hN00.mul hM3) |>.sub
    ((hM1.mul hN10).add (hN01.mul hM2))

theorem contDiff_whitneyDeterminantQuadraticVariation (b : WhitneyParameter) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyDeterminantQuadraticVariation b) := by
  have hN00 := contDiff_whitneyDirectionDerivativeEntry b 0 0
  have hN01 := contDiff_whitneyDirectionDerivativeEntry b 0 1
  have hN10 := contDiff_whitneyDirectionDerivativeEntry b 1 0
  have hN11 := contDiff_whitneyDirectionDerivativeEntry b 1 1
  change ContDiff ℝ (⊤ : ℕ∞) (fun x =>
    fderiv ℝ (whitneyPerturbation b) x (basisVector 0) 0 *
      fderiv ℝ (whitneyPerturbation b) x (basisVector 1) 1 -
    fderiv ℝ (whitneyPerturbation b) x (basisVector 1) 0 *
      fderiv ℝ (whitneyPerturbation b) x (basisVector 0) 1)
  exact (hN00.mul hN11).sub (hN01.mul hN10)

def whitneyDeterminantXDerivative (h : E2 → E2)
    (q : E2 × WhitneyParameter) (k : Fin 2) : ℝ :=
  fderiv ℝ (whitneyDeterminantJoint h) q
    (ContinuousLinearMap.inl ℝ E2 WhitneyParameter (basisVector k))

/-- The three equations `(J, J₀, J₁)` for the second genericity condition. -/
def whitneyBad2Map (h : E2 → E2) (q : E2 × WhitneyParameter) : Fin 3 → ℝ :=
  fun k => if hk : k.val = 0 then whitneyDeterminantJoint h q
    else whitneyDeterminantXDerivative h q ⟨k.val - 1, by omega⟩

/-- The open region where the first jet of the perturbed map is nonzero. -/
def whitneyBad2Domain (h : E2 → E2) : Set (E2 × WhitneyParameter) :=
  {q | whitneyBad1Map h q ≠ 0}

private theorem isOpen_preimage_ne {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {f : X → Y} {y : Y} (hf : Continuous f) :
    IsOpen {x | f x ≠ y} := by
  have hopen : IsOpen ({y}ᶜ : Set Y) := isClosed_singleton.isOpen_compl
  change IsOpen (f ⁻¹' ({y}ᶜ : Set Y))
  exact hopen.preimage hf

theorem isOpen_whitneyBad2Domain {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : IsOpen (whitneyBad2Domain h) := by
  change IsOpen {q | whitneyBad1Map h q ≠ 0}
  exact isOpen_preimage_ne (contDiff_whitneyBad1Map hh).continuous

theorem contDiff_whitneyDeterminantJoint {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyDeterminantJoint h) := by
  have hF := contDiff_whitneyBad1Map hh
  have h0 := (contDiff_pi.mp hF) 0
  have h1 := (contDiff_pi.mp hF) 1
  have h2 := (contDiff_pi.mp hF) 2
  have h3 := (contDiff_pi.mp hF) 3
  change ContDiff ℝ (⊤ : ℕ∞)
      (fun q => whitneyBad1Map h q 0 * whitneyBad1Map h q 3 -
        whitneyBad1Map h q 1 * whitneyBad1Map h q 2)
  exact (h0.mul h3).sub (h1.mul h2)

theorem contDiff_whitneyDeterminantXDerivative {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (k : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => whitneyDeterminantXDerivative h q k) := by
  have hD := (contDiff_whitneyDeterminantJoint hh).fderiv_right
    (m := (⊤ : ℕ∞)) (by exact le_of_eq (by rfl))
  have hv : ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : E2 × WhitneyParameter =>
        ContinuousLinearMap.inl ℝ E2 WhitneyParameter (basisVector k)) := contDiff_const
  exact hD.clm_apply hv

theorem contDiff_whitneyBad2Map {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyBad2Map h) := by
  rw [contDiff_pi]
  intro k
  fin_cases k
  · simpa [whitneyBad2Map] using contDiff_whitneyDeterminantJoint hh
  · simpa [whitneyBad2Map] using contDiff_whitneyDeterminantXDerivative hh 0
  · simpa [whitneyBad2Map] using contDiff_whitneyDeterminantXDerivative hh 1

theorem contDiffOn_whitneyBad2Map {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (U : Set (E2 × WhitneyParameter)) :
    ContDiffOn ℝ 1 (whitneyBad2Map h) U :=
  (contDiff_whitneyBad2Map hh).contDiffOn.of_le (by exact_mod_cast le_top)

def whitneyBad3PsiJoint (h : E2 → E2) (i : Fin 2)
    (q : E2 × WhitneyParameter) : ℝ :=
  -whitneyBad1Map h q (⟨2 * i.val + 1, by omega⟩ : Fin 4) *
      whitneyDeterminantXDerivative h q 0 +
    whitneyBad1Map h q (⟨2 * i.val, by omega⟩ : Fin 4) *
      whitneyDeterminantXDerivative h q 1

def whitneyBad3PsiXDerivative (h : E2 → E2) (i : Fin 2)
    (q : E2 × WhitneyParameter) (l : Fin 2) : ℝ :=
  fderiv ℝ (whitneyBad3PsiJoint h i) q
    (ContinuousLinearMap.inl ℝ E2 WhitneyParameter (basisVector l))

def whitneyBad3DeltaJoint (h : E2 → E2) (i : Fin 2)
    (q : E2 × WhitneyParameter) : ℝ :=
  whitneyDeterminantXDerivative h q 0 * whitneyBad3PsiXDerivative h i q 1 -
    whitneyDeterminantXDerivative h q 1 * whitneyBad3PsiXDerivative h i q 0

/-- The three equations `(J, ψᵢ, Δᵢ)` for the cusp genericity condition. -/
def whitneyBad3Map (h : E2 → E2) (i : Fin 2)
    (q : E2 × WhitneyParameter) : Fin 3 → ℝ := fun k =>
  if hk : k.val = 0 then whitneyDeterminantJoint h q
  else if hk : k.val = 1 then whitneyBad3PsiJoint h i q
  else whitneyBad3DeltaJoint h i q

/-- The natural open set for the `i`th cusp transversality map: row `i` of
the derivative and the gradient of the Jacobian are both nonzero. -/
def whitneyBad3Domain (h : E2 → E2) (i : Fin 2) : Set (E2 × WhitneyParameter) :=
  {q | (whitneyBad1Map h q ⟨2 * i.val, by omega⟩ ≠ 0 ∨
        whitneyBad1Map h q ⟨2 * i.val + 1, by omega⟩ ≠ 0) ∧
       (whitneyDeterminantXDerivative h q 0 ≠ 0 ∨
        whitneyDeterminantXDerivative h q 1 ≠ 0)}

theorem isOpen_whitneyBad3Domain {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2) :
    IsOpen (whitneyBad3Domain h i) := by
  have hM : Continuous (whitneyBad1Map h) := (contDiff_whitneyBad1Map hh).continuous
  have hM0 : Continuous (fun q => whitneyBad1Map h q ⟨2 * i.val, by omega⟩) :=
    by simpa [Function.comp_def] using
      (continuous_apply (⟨2 * i.val, by omega⟩ : Fin 4)).comp hM
  have hM1 : Continuous (fun q => whitneyBad1Map h q ⟨2 * i.val + 1, by omega⟩) :=
    by simpa [Function.comp_def] using
      (continuous_apply (⟨2 * i.val + 1, by omega⟩ : Fin 4)).comp hM
  have hJ0 : Continuous (fun q => whitneyDeterminantXDerivative h q 0) :=
    (contDiff_whitneyDeterminantXDerivative hh 0).continuous
  have hJ1 : Continuous (fun q => whitneyDeterminantXDerivative h q 1) :=
    (contDiff_whitneyDeterminantXDerivative hh 1).continuous
  change IsOpen
    (({q | whitneyBad1Map h q ⟨2 * i.val, by omega⟩ ≠ 0} ∪
      {q | whitneyBad1Map h q ⟨2 * i.val + 1, by omega⟩ ≠ 0}) ∩
     ({q | whitneyDeterminantXDerivative h q 0 ≠ 0} ∪
      {q | whitneyDeterminantXDerivative h q 1 ≠ 0}))
  exact ((isOpen_preimage_ne hM0).union (isOpen_preimage_ne hM1)).inter
    ((isOpen_preimage_ne hJ0).union (isOpen_preimage_ne hJ1))

private theorem nonzero_continuousLinearMap_toReal_iff_basis
    (L : E2 →L[ℝ] ℝ) :
    L ≠ 0 ↔ L (basisVector 0) ≠ 0 ∨ L (basisVector 1) ≠ 0 := by
  constructor
  · intro hL
    by_contra h
    push Not at h
    apply hL
    ext v
    rw [plane_vector_expansion v]
    simp [map_add, map_smul, h.1, h.2]
  · rintro (h | h) hz
    · exact h (by simpa using congrArg (fun M : E2 →L[ℝ] ℝ => M (basisVector 0)) hz)
    · exact h (by simpa using congrArg (fun M : E2 →L[ℝ] ℝ => M (basisVector 1)) hz)

theorem contDiff_whitneyBad3PsiJoint {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyBad3PsiJoint h i) := by
  have hF := contDiff_whitneyBad1Map hh
  have hmi1 := (contDiff_pi.mp hF) ⟨2 * i.val + 1, by omega⟩
  have hmi0 := (contDiff_pi.mp hF) ⟨2 * i.val, by omega⟩
  have hJ0 := contDiff_whitneyDeterminantXDerivative hh 0
  have hJ1 := contDiff_whitneyDeterminantXDerivative hh 1
  unfold whitneyBad3PsiJoint
  exact (hmi1.neg.mul hJ0).add (hmi0.mul hJ1)

theorem contDiff_whitneyBad3PsiXDerivative {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i l : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => whitneyBad3PsiXDerivative h i q l) := by
  have hD := (contDiff_whitneyBad3PsiJoint hh i).fderiv_right
    (m := (⊤ : ℕ∞)) (by exact le_of_eq (by rfl))
  have hv : ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : E2 × WhitneyParameter =>
        ContinuousLinearMap.inl ℝ E2 WhitneyParameter (basisVector l)) := contDiff_const
  exact hD.clm_apply hv

theorem contDiff_whitneyBad3DeltaJoint {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyBad3DeltaJoint h i) := by
  have hJ0 := contDiff_whitneyDeterminantXDerivative hh 0
  have hJ1 := contDiff_whitneyDeterminantXDerivative hh 1
  have hP0 := contDiff_whitneyBad3PsiXDerivative hh i 0
  have hP1 := contDiff_whitneyBad3PsiXDerivative hh i 1
  unfold whitneyBad3DeltaJoint
  exact (hJ0.mul hP1).sub (hJ1.mul hP0)

theorem contDiff_whitneyBad3Map {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyBad3Map h i) := by
  rw [contDiff_pi]
  intro k
  fin_cases k
  · simp only [whitneyBad3Map, Fin.zero_eta, ↓reduceDIte]
    exact contDiff_whitneyDeterminantJoint hh
  · simp only [whitneyBad3Map, Fin.mk_one, ↓reduceDIte]
    exact contDiff_whitneyBad3PsiJoint hh i
  · simp only [whitneyBad3Map, Fin.reduceFinMk, ↓reduceDIte]
    exact contDiff_whitneyBad3DeltaJoint hh i

theorem contDiffOn_whitneyBad3Map {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2)
    (U : Set (E2 × WhitneyParameter)) :
    ContDiffOn ℝ 1 (whitneyBad3Map h i) U :=
  (contDiff_whitneyBad3Map hh i).contDiffOn.of_le (by exact_mod_cast le_top)

/-- The spatial derivative of the joint family restricted to a fixed parameter. -/
theorem fderiv_whitneyPerturbedJoint_slice {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) :
    fderiv ℝ (fun y : E2 => whitneyPerturbedJoint h (y, a)) x =
      whitneyPerturbedSpatialDerivative h (x, a) := by
  have hpair : HasFDerivAt (fun y : E2 => (y, a))
      (ContinuousLinearMap.inl ℝ E2 WhitneyParameter) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
  have hC1 : ContDiff ℝ 1 (whitneyPerturbedJoint h) :=
    (contDiff_whitneyPerturbedJoint hh).of_le (by exact_mod_cast le_top)
  have hjoint : HasFDerivAt (whitneyPerturbedJoint h)
      (fderiv ℝ (whitneyPerturbedJoint h) (x, a)) (x, a) :=
    ((hC1.contDiffAt (x := (x, a))).differentiableAt one_ne_zero).hasFDerivAt
  have hc := hjoint.comp x hpair
  exact hc.fderiv

theorem fderiv_whitneyPerturbedSlice {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) :
    fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x =
      whitneyPerturbedSpatialDerivative h (x, a) := by
  simpa [whitneyPerturbedJoint] using fderiv_whitneyPerturbedJoint_slice hh a x

/-- A coordinate of `Bad1` is the corresponding matrix entry of the derivative
of the fixed-parameter perturbation. -/
theorem whitneyBad1Map_eq_fderiv_entry {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) (k : Fin 4) :
    whitneyBad1Map h (x, a) k =
      fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x
        (basisVector (whitneyMatrixCoordinate k).2) (whitneyMatrixCoordinate k).1 := by
  change whitneyPerturbedSpatialDerivative h (x, a)
      (basisVector (whitneyMatrixCoordinate k).2) (whitneyMatrixCoordinate k).1 = _
  rw [← fderiv_whitneyPerturbedSlice hh a x]

/-- Arbitrary matrix-entry indexing for the fixed-parameter differential. -/
theorem whitneyBad1Map_row_entry {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2)
    (i j : Fin 2) :
    whitneyBad1Map h (x, a) ⟨2 * i.val + j.val, by omega⟩ =
      fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x (basisVector j) i := by
  rw [whitneyBad1Map_eq_fderiv_entry hh a x]
  have hc : whitneyMatrixCoordinate ⟨2 * i.val + j.val, by omega⟩ = (i, j) := by
    fin_cases i <;> fin_cases j <;> apply Prod.ext <;> apply Fin.ext <;>
      simp [whitneyMatrixCoordinate] <;> omega
  rw [hc]

/-- The first coordinate of `Bad2` is the actual Jacobian of the perturbed
slice, not just a formal determinant of four coordinates. -/
theorem whitneyDeterminantJoint_eq_planeJac_slice {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) :
    whitneyDeterminantJoint h (x, a) =
      planeJac (fun y : E2 => h y + whitneyPerturbation a y) x := by
  rw [planeJac_eq_det22]
  change whitneyBad1Map h (x, a) 0 * whitneyBad1Map h (x, a) 3 -
      whitneyBad1Map h (x, a) 1 * whitneyBad1Map h (x, a) 2 = _
  rw [whitneyBad1Map_eq_fderiv_entry hh a x 0,
    whitneyBad1Map_eq_fderiv_entry hh a x 1,
    whitneyBad1Map_eq_fderiv_entry hh a x 2,
    whitneyBad1Map_eq_fderiv_entry hh a x 3]
  simp [whitneyMatrixCoordinate, det22]
  ring

/-- Differentiating the determinant identity along the spatial factor turns
the `Bad2` coordinates `J₀,J₁` into the gradient of the slice Jacobian. -/
theorem whitneyDeterminantXDerivative_eq_planeJac_fderiv {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) (k : Fin 2) :
    whitneyDeterminantXDerivative h (x, a) k =
      fderiv ℝ (planeJac (fun y : E2 => h y + whitneyPerturbation a y)) x
        (basisVector k) := by
  let f : E2 × WhitneyParameter → ℝ := whitneyDeterminantJoint h
  let g : E2 → ℝ := fun y => whitneyDeterminantJoint h (y, a)
  have hpair : HasFDerivAt (fun y : E2 => (y, a))
      (ContinuousLinearMap.inl ℝ E2 WhitneyParameter) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
  have hcf : ContDiff ℝ 1 f := by
    exact (contDiff_whitneyDeterminantJoint hh).of_le (by exact_mod_cast le_top)
  have hfd : HasFDerivAt f (fderiv ℝ f (x, a)) (x, a) :=
    ((hcf.contDiffAt (x := (x, a))).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hfd.comp x hpair
  have hslice : (fun y : E2 => f (y, a)) = g := rfl
  have hcomp' : fderiv ℝ g x =
      (fderiv ℝ f (x, a)).comp (ContinuousLinearMap.inl ℝ E2 WhitneyParameter) := by
    have hcf' := hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (congrFun hslice y).symm)
    exact hcf'.fderiv
  have hdet : g = planeJac (fun y : E2 => h y + whitneyPerturbation a y) := by
    funext y
    exact whitneyDeterminantJoint_eq_planeJac_slice hh a y
  have hder := congrArg (fun F : E2 → ℝ => fderiv ℝ F x) hdet
  have hpoint := congrArg (fun L : E2 →L[ℝ] ℝ => L (basisVector k)) hder
  change fderiv ℝ f (x, a) (ContinuousLinearMap.inl ℝ E2 WhitneyParameter
      (basisVector k)) = _
  have hcompPoint := congrArg (fun L : E2 →L[ℝ] ℝ => L (basisVector k)) hcomp'
  simpa [ContinuousLinearMap.comp_apply] using hcompPoint.symm.trans hpoint

theorem whitneyDeterminantXDerivative_eq_slice_fderiv {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) (k : Fin 2) :
    whitneyDeterminantXDerivative h (x, a) k =
      fderiv ℝ (fun y : E2 => whitneyDeterminantJoint h (y, a)) x (basisVector k) := by
  have heq : (fun y : E2 => whitneyDeterminantJoint h (y, a)) =
      planeJac (fun y : E2 => h y + whitneyPerturbation a y) := by
    funext y
    exact whitneyDeterminantJoint_eq_planeJac_slice hh a y
  have hder := congrArg (fun f : E2 → ℝ => fderiv ℝ f x (basisVector k)) heq
  calc
    whitneyDeterminantXDerivative h (x, a) k =
        fderiv ℝ (planeJac (fun y : E2 => h y + whitneyPerturbation a y)) x
          (basisVector k) :=
      whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x k
    _ = fderiv ℝ (fun y : E2 => whitneyDeterminantJoint h (y, a)) x
          (basisVector k) := hder.symm

/-- The natural `Bad3ᵢ` open domain is exactly the set where row `i` of the
slice differential and the gradient of its Jacobian are both nonzero. -/
theorem mem_whitneyBad3Domain_iff {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) (i : Fin 2) :
    (x, a) ∈ whitneyBad3Domain h i ↔
      rowForm (fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x) i ≠ 0 ∧
      fderiv ℝ (planeJac (fun y : E2 => h y + whitneyPerturbation a y)) x ≠ 0 := by
  let g : E2 → E2 := fun y => h y + whitneyPerturbation a y
  have hM0 : whitneyBad1Map h (x, a) ⟨2 * i.val, by omega⟩ =
      fderiv ℝ g x (basisVector 0) i := by
    simpa [g] using whitneyBad1Map_row_entry hh a x i 0
  have hM1 : whitneyBad1Map h (x, a) ⟨2 * i.val + 1, by omega⟩ =
      fderiv ℝ g x (basisVector 1) i := by
    have heq := whitneyBad1Map_row_entry hh a x i 1
    have hk : (⟨2 * i.val + 1, by omega⟩ : Fin 4) =
        ⟨2 * i.val + (1 : Fin 2).val, by omega⟩ := by
      apply Fin.ext
      simp
    simpa [g, hk] using heq
  have hJ0 : whitneyDeterminantXDerivative h (x, a) 0 =
      fderiv ℝ (planeJac g) x (basisVector 0) := by
    simpa [g] using whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 0
  have hJ1 : whitneyDeterminantXDerivative h (x, a) 1 =
      fderiv ℝ (planeJac g) x (basisVector 1) := by
    simpa [g] using whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 1
  have hrow : rowForm (fderiv ℝ g x) i ≠ 0 ↔
      fderiv ℝ g x (basisVector 0) i ≠ 0 ∨
        fderiv ℝ g x (basisVector 1) i ≠ 0 := by
    rw [nonzero_continuousLinearMap_toReal_iff_basis]
    simp [rowForm_apply]
  have hgrad : fderiv ℝ (planeJac g) x ≠ 0 ↔
      fderiv ℝ (planeJac g) x (basisVector 0) ≠ 0 ∨
        fderiv ℝ (planeJac g) x (basisVector 1) ≠ 0 :=
    nonzero_continuousLinearMap_toReal_iff_basis _
  simp only [whitneyBad3Domain, Set.mem_setOf_eq]
  rw [hrow, hgrad]
  simp only [hM0, hM1, hJ0, hJ1]

/-- The cusp scalar coordinate in `Bad3` agrees with the corresponding
coordinate of the Whitney jet of the perturbed slice. -/
theorem whitneyBad3PsiJoint_eq_whitneyPsi_slice {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) (i : Fin 2) :
    whitneyBad3PsiJoint h i (x, a) =
      whitneyPsi (fun y : E2 => h y + whitneyPerturbation a y) x i := by
  unfold whitneyBad3PsiJoint whitneyPsi whitneyJetM whitneyJetJderiv
  have hk1 : (⟨2 * i.val + 1, by omega⟩ : Fin 4) =
      ⟨2 * i.val + (1 : Fin 2).val, by omega⟩ := by
    apply Fin.ext
    simp
  have hk0 : (⟨2 * i.val, by omega⟩ : Fin 4) =
      ⟨2 * i.val + (0 : Fin 2).val, by omega⟩ := by
    apply Fin.ext
    simp
  rw [hk1, hk0, whitneyBad1Map_row_entry hh a x i 1,
    whitneyBad1Map_row_entry hh a x i 0,
    whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 0,
    whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 1]

/-- The first derivatives used in the `Bad3` map are exactly the derivatives
of the slice cusp scalar. -/
theorem whitneyBad3PsiXDerivative_eq_whitneyPsi_fderiv {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2)
    (i l : Fin 2) :
    whitneyBad3PsiXDerivative h i (x, a) l =
      fderiv ℝ (fun y : E2 => whitneyPsi
        (fun z : E2 => h z + whitneyPerturbation a z) y i) x (basisVector l) := by
  let f : E2 × WhitneyParameter → ℝ := whitneyBad3PsiJoint h i
  let g : E2 → ℝ := fun y => whitneyPsi
    (fun z : E2 => h z + whitneyPerturbation a z) y i
  have hpair : HasFDerivAt (fun y : E2 => (y, a))
      (ContinuousLinearMap.inl ℝ E2 WhitneyParameter) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
  have hcf : ContDiff ℝ 1 f := by
    exact (contDiff_whitneyBad3PsiJoint hh i).of_le (by exact_mod_cast le_top)
  have hfd : HasFDerivAt f (fderiv ℝ f (x, a)) (x, a) :=
    ((hcf.contDiffAt (x := (x, a))).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hfd.comp x hpair
  have hslice : (fun y : E2 => f (y, a)) = g := by
    funext y
    exact whitneyBad3PsiJoint_eq_whitneyPsi_slice hh a y i
  have hcomp' : fderiv ℝ g x =
      (fderiv ℝ f (x, a)).comp (ContinuousLinearMap.inl ℝ E2 WhitneyParameter) := by
    have hcomp'' := hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (congrFun hslice y).symm)
    exact hcomp''.fderiv
  change fderiv ℝ f (x, a) (ContinuousLinearMap.inl ℝ E2 WhitneyParameter
      (basisVector l)) = _
  have hpoint := congrArg (fun L : E2 →L[ℝ] ℝ => L (basisVector l)) hcomp'
  simpa [ContinuousLinearMap.comp_apply] using hpoint.symm

/-- The last `Bad3` coordinate is the determinant of the derivative of the
slice cusp map, up to the orientation sign recorded in `GEWhitneyJets`. -/
theorem whitneyBad3DeltaJoint_eq_neg_det22_slice {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) (i : Fin 2) :
    whitneyBad3DeltaJoint h i (x, a) = -det22
      (fderiv ℝ (cuspFun (fun y : E2 => h y + whitneyPerturbation a y) i) x) := by
  let g : E2 → E2 := fun y => h y + whitneyPerturbation a y
  have hgh : ContDiff ℝ (⊤ : ℕ∞) g := by
    exact hh.add (contDiff_whitneyPerturbation a)
  have hΔ : whitneyBad3DeltaJoint h i (x, a) = whitneyDelta g x i := by
    unfold whitneyBad3DeltaJoint whitneyDelta
    rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 0,
      whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 1,
      whitneyBad3PsiXDerivative_eq_whitneyPsi_fderiv hh a x i 1,
      whitneyBad3PsiXDerivative_eq_whitneyPsi_fderiv hh a x i 0,
      whitneyPsi_deriv_eq_whitneyDPsi hgh x i 1,
      whitneyPsi_deriv_eq_whitneyDPsi hgh x i 0]
    rfl
  rw [hΔ]
  exact whitneyDelta_eq_neg_det22_fderiv_cuspFun hgh x i

/-- The `Bad3` coordinates are exactly the jet expressions `(J, ψᵢ, Δᵢ)`
for the corresponding perturbed slice. -/
theorem whitneyBad3Map_eq_whitneyJetMap {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a : WhitneyParameter) (i : Fin 2) :
    whitneyBad3Map h i (x, a) = fun k =>
      if k.val = 0 then whitneyJetJ
        (fun y : E2 => h y + whitneyPerturbation a y) x
      else if k.val = 1 then whitneyPsi
        (fun y : E2 => h y + whitneyPerturbation a y) x i
      else whitneyDelta
        (fun y : E2 => h y + whitneyPerturbation a y) x i := by
  funext k
  fin_cases k
  · simp only [whitneyBad3Map, Fin.zero_eta, ↓reduceDIte]
    rw [whitneyDeterminantJoint_eq_planeJac_slice hh a x]
    exact (whitneyJetJ_eq_planeJac _ _).symm
  · simp only [whitneyBad3Map, Fin.mk_one, ↓reduceDIte]
    exact whitneyBad3PsiJoint_eq_whitneyPsi_slice hh a x i
  · simp only [whitneyBad3Map, Fin.reduceFinMk, ↓reduceDIte]
    let g : E2 → E2 := fun y => h y + whitneyPerturbation a y
    have hgh : ContDiff ℝ (⊤ : ℕ∞) g :=
      hh.add (contDiff_whitneyPerturbation a)
    unfold whitneyBad3DeltaJoint whitneyDelta
    rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 0,
      whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 1,
      whitneyBad3PsiXDerivative_eq_whitneyPsi_fderiv hh a x i 1,
      whitneyBad3PsiXDerivative_eq_whitneyPsi_fderiv hh a x i 0,
      whitneyPsi_deriv_eq_whitneyDPsi hgh x i 1,
      whitneyPsi_deriv_eq_whitneyDPsi hgh x i 0]
    rfl

/-- The zero set of `Bad3ᵢ` is precisely the set where the slice has a cusp
zero at which the differential of its cusp map is singular. -/
theorem whitneyBad3Map_eq_zero_iff {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) (i : Fin 2) :
    whitneyBad3Map h i (x, a) = 0 ↔
      planeJac (fun y : E2 => h y + whitneyPerturbation a y) x = 0 ∧
      cuspFun (fun y : E2 => h y + whitneyPerturbation a y) i x = 0 ∧
      det22 (fderiv ℝ (cuspFun
        (fun y : E2 => h y + whitneyPerturbation a y) i) x) = 0 := by
  let g : E2 → E2 := fun y => h y + whitneyPerturbation a y
  have hgh : ContDiff ℝ (⊤ : ℕ∞) g := hh.add (contDiff_whitneyPerturbation a)
  constructor
  · intro hz
    have h0 := congrFun hz (0 : Fin 3)
    have h1 := congrFun hz (1 : Fin 3)
    have h2 := congrFun hz (2 : Fin 3)
    change whitneyDeterminantJoint h (x, a) = 0 at h0
    change whitneyBad3PsiJoint h i (x, a) = 0 at h1
    change whitneyBad3DeltaJoint h i (x, a) = 0 at h2
    rw [whitneyDeterminantJoint_eq_planeJac_slice hh a x] at h0
    rw [whitneyBad3PsiJoint_eq_whitneyPsi_slice hh a x i] at h1
    rw [whitneyBad3DeltaJoint_eq_neg_det22_slice hh a x i] at h2
    have h0g : planeJac g x = 0 := by simpa [g] using h0
    have hC0 : cuspFun g i x 0 = 0 := by simp [cuspFun, toSp2, h0g]
    have hC1 : cuspFun g i x 1 = 0 := by
      rw [cuspFun_second_eq_neg_whitneyPsi g x i]
      simpa [h1]
    have hC : cuspFun g i x = 0 := by
      ext j
      fin_cases j <;> assumption
    exact ⟨h0, hC, by simpa using h2⟩
  · rintro ⟨hJ, hC, hdet⟩
    have hψ : whitneyPsi g x i = 0 := by
      have hc := congrArg (fun v : E2 => v 1) hC
      rw [cuspFun_second_eq_neg_whitneyPsi g x i] at hc
      have hc' : -whitneyPsi g x i = 0 := by simpa using hc
      linarith
    apply funext
    intro k
    fin_cases k
    · change whitneyDeterminantJoint h (x, a) = 0
      rw [whitneyDeterminantJoint_eq_planeJac_slice hh a x]
      exact hJ
    · change whitneyBad3PsiJoint h i (x, a) = 0
      rw [whitneyBad3PsiJoint_eq_whitneyPsi_slice hh a x i]
      exact hψ
    · change whitneyBad3DeltaJoint h i (x, a) = 0
      rw [whitneyBad3DeltaJoint_eq_neg_det22_slice hh a x i]
      simp [hdet]

/-- The zero set of the `Bad2` map is exactly the simultaneous vanishing of
the slice Jacobian and its two coordinate derivatives. -/
theorem whitneyBad2Map_eq_zero_iff {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) :
    whitneyBad2Map h (x, a) = 0 ↔
      planeJac (fun y : E2 => h y + whitneyPerturbation a y) x = 0 ∧
      fderiv ℝ (planeJac (fun y : E2 => h y + whitneyPerturbation a y)) x
          (basisVector 0) = 0 ∧
      fderiv ℝ (planeJac (fun y : E2 => h y + whitneyPerturbation a y)) x
          (basisVector 1) = 0 := by
  constructor
  · intro hz
    have h0 := congrFun hz (0 : Fin 3)
    have h1 := congrFun hz (1 : Fin 3)
    have h2 := congrFun hz (2 : Fin 3)
    change whitneyDeterminantJoint h (x, a) = 0 at h0
    change whitneyDeterminantXDerivative h (x, a) 0 = 0 at h1
    change whitneyDeterminantXDerivative h (x, a) 1 = 0 at h2
    rw [whitneyDeterminantJoint_eq_planeJac_slice hh a x] at h0
    rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 0] at h1
    rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 1] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨hJ, hJ0, hJ1⟩
    apply funext
    intro k
    fin_cases k
    · change whitneyDeterminantJoint h (x, a) = 0
      rw [whitneyDeterminantJoint_eq_planeJac_slice hh a x]
      exact hJ
    · change whitneyDeterminantXDerivative h (x, a) 0 = 0
      rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 0]
      exact hJ0
    · change whitneyDeterminantXDerivative h (x, a) 1 = 0
      rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 1]
      exact hJ1

private theorem fderiv_slice_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a b : WhitneyParameter) (t : ℝ)
    (A : E2 →L[ℝ] E2) (hpert : ∀ y, whitneyPerturbation b y = A y) (x : E2) :
    fderiv ℝ (fun y => h y + whitneyPerturbation (a + t • b) y) x =
      fderiv ℝ (fun y => h y + whitneyPerturbation a y) x + t • A := by
  have hparam : (fun y => whitneyPerturbation (a + t • b) y) =
      (fun y => whitneyPerturbation a y + t • A y) := by
    funext y
    rw [whitneyPerturbation_add, whitneyPerturbation_smul, hpert]
  have hfun : (fun y => h y + whitneyPerturbation (a + t • b) y) =
      (fun y => (h y + whitneyPerturbation a y) + t • A y) := by
    funext y
    have hpy := congrFun hparam y
    rw [hpy]
    abel
  rw [hfun]
  have hbase : DifferentiableAt ℝ (fun y => h y + whitneyPerturbation a y) x := by
    exact ((hh.add (contDiff_whitneyPerturbation a)).contDiffAt (x := x)).differentiableAt
      (by simp)
  have hA : DifferentiableAt ℝ (fun y => A y) x := A.differentiableAt
  change fderiv ℝ ((fun y => h y + whitneyPerturbation a y) +
      t • (fun y => A y)) x = _
  rw [fderiv_add hbase (hA.const_smul t), fderiv_const_smul_field]
  have hfdA : fderiv ℝ (fun y => A y) x = A := A.hasFDerivAt.fderiv
  simp [hfdA]

/-- Along any parameter line, the spatial differential of the perturbed map
varies affinely, with slope the differential of the perturbing polynomial. -/
theorem fderiv_slice_parameter_line_general {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a b : WhitneyParameter) (t : ℝ) (x : E2) :
    fderiv ℝ (fun y => h y + whitneyPerturbation (a + t • b) y) x =
      fderiv ℝ (fun y => h y + whitneyPerturbation a y) x +
        t • fderiv ℝ (whitneyPerturbation b) x := by
  have hfun : (fun y => h y + whitneyPerturbation (a + t • b) y) =
      (fun y => (h y + whitneyPerturbation a y) +
        t • whitneyPerturbation b y) := by
    funext y
    rw [whitneyPerturbation_add, whitneyPerturbation_smul]
    abel
  rw [hfun]
  have hbase : DifferentiableAt ℝ
      (fun y => h y + whitneyPerturbation a y) x := by
    exact ((hh.add (contDiff_whitneyPerturbation a)).contDiffAt (x := x)).differentiableAt
      (by simp)
  have hbC : ContDiff ℝ (⊤ : ℕ∞) (whitneyPerturbation b) :=
    contDiff_whitneyPerturbation b
  have hb : DifferentiableAt ℝ (whitneyPerturbation b) x :=
    (hbC.contDiffAt (x := x)).differentiableAt (by simp)
  change fderiv ℝ ((fun y => h y + whitneyPerturbation a y) +
      t • whitneyPerturbation b) x = _
  rw [fderiv_add hbase (hb.const_smul t), fderiv_const_smul_field]
  simp

/-- Coordinatewise affine variation of the first-jet map along every
parameter direction. -/
theorem whitneyBad1Map_parameter_line_general {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter) (t : ℝ)
    (k : Fin 4) :
    whitneyBad1Map h (x, a + t • b) k = whitneyBad1Map h (x, a) k +
      t * fderiv ℝ (whitneyPerturbation b) x
        (basisVector (whitneyMatrixCoordinate k).2) (whitneyMatrixCoordinate k).1 := by
  change whitneyPerturbedSpatialDerivative h (x, a + t • b)
      (basisVector (whitneyMatrixCoordinate k).2) (whitneyMatrixCoordinate k).1 =
    whitneyPerturbedSpatialDerivative h (x, a)
      (basisVector (whitneyMatrixCoordinate k).2) (whitneyMatrixCoordinate k).1 + _
  rw [← fderiv_whitneyPerturbedSlice hh (a + t • b) x,
    ← fderiv_whitneyPerturbedSlice hh a x,
    fderiv_slice_parameter_line_general hh a b t x]
  simp [smul_eq_mul]

/-- Along a parameter line, the Jacobian determinant is a quadratic
polynomial. Its linear coefficient is the determinant's first variation. -/
theorem whitneyDeterminantJoint_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter) (t : ℝ) :
    whitneyDeterminantJoint h (x, a + t • b) =
      whitneyDeterminantJoint h (x, a) +
        t * whitneyDeterminantLinearVariation h a b x +
        t ^ 2 * whitneyDeterminantQuadraticVariation b x := by
  unfold whitneyDeterminantJoint whitneyDeterminantLinearVariation
    whitneyDeterminantQuadraticVariation
  rw [whitneyBad1Map_parameter_line_general hh x a b t 0,
    whitneyBad1Map_parameter_line_general hh x a b t 1,
    whitneyBad1Map_parameter_line_general hh x a b t 2,
    whitneyBad1Map_parameter_line_general hh x a b t 3]
  simp [whitneyMatrixCoordinate]
  ring

/-- The gradient coordinates of `Bad2` vary quadratically on parameter lines;
their linear coefficients are spatial derivatives of the first variation. -/
theorem whitneyDeterminantXDerivative_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (k : Fin 2) :
    whitneyDeterminantXDerivative h (x, a + t • b) k =
      whitneyDeterminantXDerivative h (x, a) k +
        t * fderiv ℝ (whitneyDeterminantLinearVariation h a b)
          x (basisVector k) +
        t ^ 2 * fderiv ℝ (whitneyDeterminantQuadraticVariation b)
          x (basisVector k) := by
  let f₀ : E2 → ℝ := fun y => whitneyDeterminantJoint h (y, a)
  let f₁ : E2 → ℝ := whitneyDeterminantLinearVariation h a b
  let f₂ : E2 → ℝ := whitneyDeterminantQuadraticVariation b
  have hfun : (fun y : E2 => whitneyDeterminantJoint h (y, a + t • b)) =
      (fun y => f₀ y + t • f₁ y + t ^ 2 • f₂ y) := by
    funext y
    simpa [f₀, f₁, f₂, smul_eq_mul] using
      whitneyDeterminantJoint_parameter_line hh y a b t
  have hcont₀ : ContDiff ℝ (⊤ : ℕ∞) f₀ := by
    exact (contDiff_whitneyDeterminantJoint hh).comp
      (contDiff_id.prodMk contDiff_const)
  have hcont₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
    contDiff_whitneyDeterminantLinearVariation hh a b
  have hcont₂ : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
    contDiff_whitneyDeterminantQuadraticVariation b
  have hdiff₀ : DifferentiableAt ℝ f₀ x :=
    (hcont₀.contDiffAt (x := x)).differentiableAt (by simp)
  have hdiff₁ : DifferentiableAt ℝ f₁ x :=
    (hcont₁.contDiffAt (x := x)).differentiableAt (by simp)
  have hdiff₂ : DifferentiableAt ℝ f₂ x :=
    (hcont₂.contDiffAt (x := x)).differentiableAt (by simp)
  have hder := congrArg (fun F : E2 → ℝ => fderiv ℝ F x (basisVector k)) hfun
  change (fderiv ℝ (fun y => whitneyDeterminantJoint h (y, a + t • b)) x)
      (basisVector k) =
    (fderiv ℝ (f₀ + t • f₁ + t ^ 2 • f₂) x) (basisVector k) at hder
  rw [fderiv_add (hdiff₀.add (hdiff₁.const_smul t)) (hdiff₂.const_smul (t ^ 2)),
    fderiv_add hdiff₀ (hdiff₁.const_smul t),
    fderiv_const_smul_field, fderiv_const_smul_field] at hder
  rw [whitneyDeterminantXDerivative_eq_slice_fderiv hh (a + t • b) x k,
    whitneyDeterminantXDerivative_eq_slice_fderiv hh a x k]
  simpa [f₀, f₁, f₂, smul_eq_mul] using hder

def whitneyBad2LinearVariation (h : E2 → E2) (a b : WhitneyParameter)
    (x : E2) : Fin 3 → ℝ := fun k =>
  if hk : k.val = 0 then whitneyDeterminantLinearVariation h a b x
  else fderiv ℝ (whitneyDeterminantLinearVariation h a b) x
    (basisVector ⟨k.val - 1, by omega⟩)

def whitneyBad2QuadraticVariation (b : WhitneyParameter) (x : E2) : Fin 3 → ℝ :=
  fun k => if hk : k.val = 0 then whitneyDeterminantQuadraticVariation b x
    else fderiv ℝ (whitneyDeterminantQuadraticVariation b) x
      (basisVector ⟨k.val - 1, by omega⟩)

/-- Extract the parameter derivative from an affine formula along a single
parameter line. This is the calculus bridge used for the centered cubic
directions in `Bad3`. -/
theorem fderiv_eq_slope_of_affine_parameter_line
    {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P → Y) (a b : P) (v : Y)
    (hF : DifferentiableAt ℝ F a)
    (hline : ∀ t : ℝ, F (a + t • b) = F a + t • v) :
    fderiv ℝ F a b = v := by
  let γ : ℝ → P := fun t => a + t • b
  have hγ : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight b) 0 := by
    change HasFDerivAt (fun t : ℝ => a + t • b) _ 0
    exact (hasFDerivAt_id (0 : ℝ)).smul_const b |>.const_add a
  have hF' : HasFDerivAt F (fderiv ℝ F a) (γ 0) := by
    simpa [γ] using hF.hasFDerivAt
  have hcomp := hF'.comp 0 hγ
  have hpath : (fun t : ℝ => F (γ t)) = fun t => F a + t • v := by
    funext t
    exact hline t
  have hcomp' := hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (congrFun hpath t).symm)
  have hlin : HasFDerivAt (fun t : ℝ => t • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const v
  have hpath_der : HasFDerivAt (fun t : ℝ => F a + t • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 := by
    convert hlin.const_add (F a) using 1 <;> simp [add_comm]
  have hder := hcomp'.unique hpath_der
  have hder1 := congrArg (fun L : ℝ →L[ℝ] Y => L 1) hder
  simpa [γ, ContinuousLinearMap.comp_apply] using hder1

/-- The first spatial jet of the perturbed slice is affine along parameter
lines. -/
theorem whitneyJetM_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (i j : Fin 2) :
    whitneyJetM (fun y => h y + whitneyPerturbation (a + t • b) y) x i j =
      whitneyJetM (fun y => h y + whitneyPerturbation a y) x i j +
        t * fderiv ℝ (whitneyPerturbation b) x (basisVector j) i := by
  rw [whitneyJetM, whitneyJetM, fderiv_slice_parameter_line_general hh a b t x]
  simp [smul_eq_mul]

/-- The second spatial jet is affine along a parameter line, with slope the
second jet of the perturbation. -/
theorem whitneyJetS_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (i j k : Fin 2) :
    whitneyJetS (fun y => h y + whitneyPerturbation (a + t • b) y) x i j k =
      whitneyJetS (fun y => h y + whitneyPerturbation a y) x i j k +
        t * fderiv ℝ (fun y => fderiv ℝ (whitneyPerturbation b) y
          (basisVector j) i) x (basisVector k) := by
  let g₀ : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let mt : E2 → ℝ := fun y => whitneyJetM
    (fun z => h z + whitneyPerturbation (a + t • b) z) y i j
  let m₀ : E2 → ℝ := fun y => whitneyJetM g₀ y i j
  let mb : E2 → ℝ := fun y => fderiv ℝ (whitneyPerturbation b) y
    (basisVector j) i
  have hfun : mt = m₀ + t • mb := by
    funext y
    simp only [mt, m₀, mb, whitneyJetM]
    rw [fderiv_slice_parameter_line_general hh a b t y]
    simp [g₀, smul_eq_mul]
  have hC0 : ContDiff ℝ (⊤ : ℕ∞) m₀ := by
    have hg : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
      hh.add (contDiff_whitneyPerturbation a)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_top_fderiv_apply hg (basisVector j))
  have hCb : ContDiff ℝ (⊤ : ℕ∞) mb :=
    contDiff_whitneyDirectionDerivativeEntry b i j
  have hdiff₀ : DifferentiableAt ℝ m₀ x :=
    (hC0.contDiffAt (x := x)).differentiableAt (by simp)
  have hdiffb : DifferentiableAt ℝ mb x :=
    (hCb.contDiffAt (x := x)).differentiableAt (by simp)
  have hD := congrArg (fun f : E2 → ℝ => fderiv ℝ f x (basisVector k)) hfun
  change fderiv ℝ mt x (basisVector k) = _ at hD
  rw [fderiv_add hdiff₀ (hdiffb.const_smul t), fderiv_const_smul_field] at hD
  simpa [mt, m₀, mb, g₀, whitneyJetS, smul_eq_mul] using hD

/-- The third spatial jet also varies affinely along parameter lines. -/
theorem whitneyJetT_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (i j k l : Fin 2) :
    whitneyJetT (fun y => h y + whitneyPerturbation (a + t • b) y) x i j k l =
      whitneyJetT (fun y => h y + whitneyPerturbation a y) x i j k l +
        t * whitneyJetT (whitneyPerturbation b) x i j k l := by
  let g₀ : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let st : E2 → ℝ := fun y => whitneyJetS
    (fun z => h z + whitneyPerturbation (a + t • b) z) y i j k
  let s₀ : E2 → ℝ := fun y => whitneyJetS g₀ y i j k
  let sb : E2 → ℝ := fun y => whitneyJetS (whitneyPerturbation b) y i j k
  have hfun : st = s₀ + t • sb := by
    funext y
    change whitneyJetS (fun z => h z + whitneyPerturbation (a + t • b) z)
        y i j k = whitneyJetS g₀ y i j k + t * whitneyJetS
          (whitneyPerturbation b) y i j k
    rw [whitneyJetS_parameter_line hh y a b t i j k]
    rfl
  have hM₀ : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => whitneyJetM g₀ y i j) := by
    have hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
      hh.add (contDiff_whitneyPerturbation a)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_top_fderiv_apply hg₀ (basisVector j))
  have hs₀ : ContDiff ℝ (⊤ : ℕ∞) s₀ := by
    have hD := hM₀.fderiv_right (m := (⊤ : ℕ∞))
      (by exact le_of_eq (by rfl))
    have hEval : ContDiff ℝ (⊤ : ℕ∞)
        (fun y => fderiv ℝ (fun z => whitneyJetM g₀ z i j) y (basisVector k)) :=
      hD.clm_apply contDiff_const
    simpa [s₀, whitneyJetS] using hEval
  have hMb : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => whitneyJetM (whitneyPerturbation b) y i j) := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_top_fderiv_apply (contDiff_whitneyPerturbation b) (basisVector j))
  have hsb : ContDiff ℝ (⊤ : ℕ∞) sb := by
    have hD := hMb.fderiv_right (m := (⊤ : ℕ∞))
      (by exact le_of_eq (by rfl))
    have hEval : ContDiff ℝ (⊤ : ℕ∞)
        (fun y => fderiv ℝ (fun z => whitneyJetM (whitneyPerturbation b) z i j)
          y (basisVector k)) := hD.clm_apply contDiff_const
    simpa [sb, whitneyJetS] using hEval
  have hdiff₀ : DifferentiableAt ℝ s₀ x :=
    (hs₀.contDiffAt (x := x)).differentiableAt (by simp)
  have hdiffb : DifferentiableAt ℝ sb x :=
    (hsb.contDiffAt (x := x)).differentiableAt (by simp)
  have hD := congrArg (fun f : E2 → ℝ => fderiv ℝ f x (basisVector l)) hfun
  change fderiv ℝ st x (basisVector l) = _ at hD
  rw [fderiv_add hdiff₀ (hdiffb.const_smul t), fderiv_const_smul_field] at hD
  simpa [st, s₀, sb, g₀, whitneyJetT, smul_eq_mul] using hD

/-- If a parameter direction has zero first and second spatial jets at `x`,
then the Hessian of the Jacobian changes only through its third jet. -/
theorem whitneyJetJkl_parameter_line_of_zero_lower_jets {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (k l : Fin 2)
    (hM : ∀ i j : Fin 2, whitneyJetM (whitneyPerturbation b) x i j = 0)
    (hS : ∀ i j m : Fin 2, whitneyJetS (whitneyPerturbation b) x i j m = 0) :
    whitneyJetJkl (fun y => h y + whitneyPerturbation (a + t • b) y) x k l =
      whitneyJetJkl (fun y => h y + whitneyPerturbation a y) x k l + t * (
        whitneyJetT (whitneyPerturbation b) x 0 0 k l *
            whitneyJetM (fun y => h y + whitneyPerturbation a y) x 1 1 +
          whitneyJetM (fun y => h y + whitneyPerturbation a y) x 0 0 *
            whitneyJetT (whitneyPerturbation b) x 1 1 k l -
          whitneyJetT (whitneyPerturbation b) x 0 1 k l *
            whitneyJetM (fun y => h y + whitneyPerturbation a y) x 1 0 -
          whitneyJetM (fun y => h y + whitneyPerturbation a y) x 0 1 *
            whitneyJetT (whitneyPerturbation b) x 1 0 k l) := by
  let g₀ : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let gt : E2 → E2 := fun y => h y + whitneyPerturbation (a + t • b) y
  have hm : ∀ i j : Fin 2, whitneyJetM gt x i j = whitneyJetM g₀ x i j := by
    intro i j
    have hM' : fderiv ℝ (whitneyPerturbation b) x (basisVector j) i = 0 := hM i j
    rw [whitneyJetM_parameter_line hh x a b t i j]
    rw [hM']
    simp [g₀, whitneyJetM]
  have hs : ∀ i j m : Fin 2, whitneyJetS gt x i j m = whitneyJetS g₀ x i j m := by
    intro i j m
    have hS' : fderiv ℝ (fun y => fderiv ℝ (whitneyPerturbation b) y
        (basisVector j) i) x (basisVector m) = 0 := hS i j m
    rw [whitneyJetS_parameter_line hh x a b t i j m]
    rw [hS']
    simp [g₀, whitneyJetS]
  have ht : ∀ i j m n : Fin 2,
      whitneyJetT gt x i j m n = whitneyJetT g₀ x i j m n +
        t * whitneyJetT (whitneyPerturbation b) x i j m n := by
    intro i j m n
    rw [whitneyJetT_parameter_line hh x a b t i j m n]
  simp only [whitneyJetJkl, hm, hs, ht, g₀, gt]
  ring

/-- The coefficient of the linear variation of `Dψᵢ` under a centered cubic
perturbation. -/
def whitneyDPsiThirdVariation (g : E2 → E2) (b : WhitneyParameter)
    (x : E2) (i l : Fin 2) : ℝ :=
  -whitneyJetM g x i 1 *
      (whitneyJetT (whitneyPerturbation b) x 0 0 0 l * whitneyJetM g x 1 1 +
        whitneyJetM g x 0 0 * whitneyJetT (whitneyPerturbation b) x 1 1 0 l -
        whitneyJetT (whitneyPerturbation b) x 0 1 0 l * whitneyJetM g x 1 0 -
        whitneyJetM g x 0 1 * whitneyJetT (whitneyPerturbation b) x 1 0 0 l) +
    whitneyJetM g x i 0 *
      (whitneyJetT (whitneyPerturbation b) x 0 0 1 l * whitneyJetM g x 1 1 +
        whitneyJetM g x 0 0 * whitneyJetT (whitneyPerturbation b) x 1 1 1 l -
        whitneyJetT (whitneyPerturbation b) x 0 1 1 l * whitneyJetM g x 1 0 -
        whitneyJetM g x 0 1 * whitneyJetT (whitneyPerturbation b) x 1 0 1 l)

/-- Under the same centered-cubic hypothesis, the derivative of `ψᵢ` varies
only through the Hessian variation of `J`. -/
theorem whitneyDPsi_parameter_line_of_zero_lower_jets {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (i l : Fin 2)
    (hM : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0)
    (hS : ∀ p q r : Fin 2, whitneyJetS (whitneyPerturbation b) x p q r = 0) :
    whitneyDPsi (fun y => h y + whitneyPerturbation (a + t • b) y) x i l =
      whitneyDPsi (fun y => h y + whitneyPerturbation a y) x i l + t * (
        -whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 1 *
          (whitneyJetT (whitneyPerturbation b) x 0 0 0 l *
              whitneyJetM (fun y => h y + whitneyPerturbation a y) x 1 1 +
            whitneyJetM (fun y => h y + whitneyPerturbation a y) x 0 0 *
              whitneyJetT (whitneyPerturbation b) x 1 1 0 l -
            whitneyJetT (whitneyPerturbation b) x 0 1 0 l *
              whitneyJetM (fun y => h y + whitneyPerturbation a y) x 1 0 -
            whitneyJetM (fun y => h y + whitneyPerturbation a y) x 0 1 *
              whitneyJetT (whitneyPerturbation b) x 1 0 0 l) +
        whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 0 *
          (whitneyJetT (whitneyPerturbation b) x 0 0 1 l *
              whitneyJetM (fun y => h y + whitneyPerturbation a y) x 1 1 +
            whitneyJetM (fun y => h y + whitneyPerturbation a y) x 0 0 *
              whitneyJetT (whitneyPerturbation b) x 1 1 1 l -
            whitneyJetT (whitneyPerturbation b) x 0 1 1 l *
              whitneyJetM (fun y => h y + whitneyPerturbation a y) x 1 0 -
            whitneyJetM (fun y => h y + whitneyPerturbation a y) x 0 1 *
              whitneyJetT (whitneyPerturbation b) x 1 0 1 l)) := by
  let g₀ : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let gt : E2 → E2 := fun y => h y + whitneyPerturbation (a + t • b) y
  have hgt : ContDiff ℝ (⊤ : ℕ∞) gt := by
    exact hh.add (contDiff_whitneyPerturbation (a + t • b))
  have hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
    hh.add (contDiff_whitneyPerturbation a)
  have hm : ∀ p q : Fin 2, whitneyJetM gt x p q = whitneyJetM g₀ x p q := by
    intro p q
    have hM' : fderiv ℝ (whitneyPerturbation b) x (basisVector q) p = 0 := hM p q
    rw [whitneyJetM_parameter_line hh x a b t p q]
    rw [hM']
    simp [g₀, whitneyJetM]
  have hs : ∀ p q r : Fin 2, whitneyJetS gt x p q r = whitneyJetS g₀ x p q r := by
    intro p q r
    have hS' : fderiv ℝ (fun y => fderiv ℝ (whitneyPerturbation b) y
        (basisVector q) p) x (basisVector r) = 0 := hS p q r
    rw [whitneyJetS_parameter_line hh x a b t p q r]
    rw [hS']
    simp [g₀, whitneyJetS]
  have hjk : ∀ r : Fin 2, whitneyJetJk gt x r = whitneyJetJk g₀ x r := by
    intro r
    simp [whitneyJetJk, hm, hs]
  have hjd : ∀ r : Fin 2, whitneyJetJderiv gt x r = whitneyJetJderiv g₀ x r := by
    intro r
    rw [whitneyJetJderiv_eq_whitneyJetJk hgt x r,
      whitneyJetJderiv_eq_whitneyJetJk hg₀ x r]
    exact hjk r
  have hjdd : ∀ r s : Fin 2,
      fderiv ℝ (fun y => whitneyJetJderiv gt y r) x (basisVector s) =
      fderiv ℝ (fun y => whitneyJetJderiv g₀ y r) x (basisVector s) + t * (
        whitneyJetT (whitneyPerturbation b) x 0 0 r s * whitneyJetM g₀ x 1 1 +
        whitneyJetM g₀ x 0 0 * whitneyJetT (whitneyPerturbation b) x 1 1 r s -
        whitneyJetT (whitneyPerturbation b) x 0 1 r s * whitneyJetM g₀ x 1 0 -
        whitneyJetM g₀ x 0 1 * whitneyJetT (whitneyPerturbation b) x 1 0 r s) := by
    intro r s
    rw [whitneyJetJderiv_deriv_eq_whitneyJetJkl hgt x r s,
      whitneyJetJderiv_deriv_eq_whitneyJetJkl hg₀ x r s,
      whitneyJetJkl_parameter_line_of_zero_lower_jets hh x a b t r s hM hS]
  simp only [whitneyDPsi, hm, hs, hjd, g₀, gt]
  rw [hjdd 0 l, hjdd 1 l]
  ring

/-- `Δᵢ` varies affinely along a centered cubic parameter direction. -/
theorem whitneyDelta_parameter_line_of_zero_lower_jets {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (i : Fin 2)
    (hM : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0)
    (hS : ∀ p q r : Fin 2, whitneyJetS (whitneyPerturbation b) x p q r = 0) :
    whitneyDelta (fun y => h y + whitneyPerturbation (a + t • b) y) x i =
      whitneyDelta (fun y => h y + whitneyPerturbation a y) x i + t *
        (whitneyJetJderiv (fun y => h y + whitneyPerturbation a y) x 0 *
            whitneyDPsiThirdVariation
              (fun y => h y + whitneyPerturbation a y) b x i 1 -
          whitneyJetJderiv (fun y => h y + whitneyPerturbation a y) x 1 *
            whitneyDPsiThirdVariation
              (fun y => h y + whitneyPerturbation a y) b x i 0) := by
  let g₀ : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let gt : E2 → E2 := fun y => h y + whitneyPerturbation (a + t • b) y
  have hgt : ContDiff ℝ (⊤ : ℕ∞) gt :=
    hh.add (contDiff_whitneyPerturbation (a + t • b))
  have hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
    hh.add (contDiff_whitneyPerturbation a)
  have hm : ∀ p q : Fin 2, whitneyJetM gt x p q = whitneyJetM g₀ x p q := by
    intro p q
    have hM' : fderiv ℝ (whitneyPerturbation b) x (basisVector q) p = 0 := hM p q
    rw [whitneyJetM_parameter_line hh x a b t p q, hM']
    simp [g₀, whitneyJetM]
  have hs : ∀ p q r : Fin 2, whitneyJetS gt x p q r = whitneyJetS g₀ x p q r := by
    intro p q r
    have hS' : fderiv ℝ (fun y => fderiv ℝ (whitneyPerturbation b) y
        (basisVector q) p) x (basisVector r) = 0 := hS p q r
    rw [whitneyJetS_parameter_line hh x a b t p q r, hS']
    simp [g₀, whitneyJetS]
  have hjk : ∀ r : Fin 2, whitneyJetJk gt x r = whitneyJetJk g₀ x r := by
    intro r
    simp [whitneyJetJk, hm, hs]
  have hjd : ∀ r : Fin 2, whitneyJetJderiv gt x r = whitneyJetJderiv g₀ x r := by
    intro r
    rw [whitneyJetJderiv_eq_whitneyJetJk hgt x r,
      whitneyJetJderiv_eq_whitneyJetJk hg₀ x r]
    exact hjk r
  have hdpsi (l : Fin 2) :
      whitneyDPsi gt x i l = whitneyDPsi g₀ x i l +
        t * whitneyDPsiThirdVariation g₀ b x i l := by
    simpa [whitneyDPsiThirdVariation] using
      whitneyDPsi_parameter_line_of_zero_lower_jets hh x a b t i l hM hS
  simp only [whitneyDelta, hjd, hdpsi, g₀, gt]
  ring

/-- The full `Bad3` variation along a centered cubic direction: the first two
coordinates are fixed, and only `Δᵢ` changes. -/
def whitneyBad3CubicVariation (g : E2 → E2) (b : WhitneyParameter)
    (x : E2) (i : Fin 2) : Fin 3 → ℝ := fun k =>
  if k.val = 2 then
    whitneyJetJderiv g x 0 * whitneyDPsiThirdVariation g b x i 1 -
      whitneyJetJderiv g x 1 * whitneyDPsiThirdVariation g b x i 0
  else 0

theorem whitneyBad3Map_parameter_line_of_zero_lower_jets {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (i : Fin 2)
    (hM : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0)
    (hS : ∀ p q r : Fin 2, whitneyJetS (whitneyPerturbation b) x p q r = 0) :
    whitneyBad3Map h i (x, a + t • b) = fun k =>
      whitneyBad3Map h i (x, a) k + t *
        whitneyBad3CubicVariation
          (fun y => h y + whitneyPerturbation a y) b x i k := by
  let g₀ : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let gt : E2 → E2 := fun y => h y + whitneyPerturbation (a + t • b) y
  have hgt : ContDiff ℝ (⊤ : ℕ∞) gt := hh.add (contDiff_whitneyPerturbation (a + t • b))
  have hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀ := hh.add (contDiff_whitneyPerturbation a)
  have hm : ∀ p q : Fin 2, whitneyJetM gt x p q = whitneyJetM g₀ x p q := by
    intro p q
    have hM' : fderiv ℝ (whitneyPerturbation b) x (basisVector q) p = 0 := hM p q
    rw [whitneyJetM_parameter_line hh x a b t p q, hM']
    simp [g₀, whitneyJetM]
  have hs : ∀ p q r : Fin 2, whitneyJetS gt x p q r = whitneyJetS g₀ x p q r := by
    intro p q r
    have hS' : fderiv ℝ (fun y => fderiv ℝ (whitneyPerturbation b) y
        (basisVector q) p) x (basisVector r) = 0 := hS p q r
    rw [whitneyJetS_parameter_line hh x a b t p q r, hS']
    simp [g₀, whitneyJetS]
  have hjk : ∀ r : Fin 2, whitneyJetJk gt x r = whitneyJetJk g₀ x r := by
    intro r
    simp [whitneyJetJk, hm, hs]
  have hjd : ∀ r : Fin 2, whitneyJetJderiv gt x r = whitneyJetJderiv g₀ x r := by
    intro r
    rw [whitneyJetJderiv_eq_whitneyJetJk hgt x r,
      whitneyJetJderiv_eq_whitneyJetJk hg₀ x r]
    exact hjk r
  funext k
  fin_cases k
  · rw [whitneyBad3Map_eq_whitneyJetMap hh x (a + t • b) i,
      whitneyBad3Map_eq_whitneyJetMap hh x a i]
    simp [whitneyJetJ, hm, g₀, gt, whitneyBad3CubicVariation]
  · rw [whitneyBad3Map_eq_whitneyJetMap hh x (a + t • b) i,
      whitneyBad3Map_eq_whitneyJetMap hh x a i]
    simp [whitneyPsi, hm, hjd, g₀, gt, whitneyBad3CubicVariation]
  · rw [whitneyBad3Map_eq_whitneyJetMap hh x (a + t • b) i,
      whitneyBad3Map_eq_whitneyJetMap hh x a i,
      whitneyDelta_parameter_line_of_zero_lower_jets hh x a b t i hM hS]
    simp [whitneyBad3CubicVariation, g₀, gt]

/-- The parameter differential of `Bad3` along a centered cubic direction is
the cubic variation from the preceding jet calculation. -/
theorem fderiv_whitneyBad3Map_parameter_direction_cubic {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (i : Fin 2)
    (hM : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0)
    (hS : ∀ p q r : Fin 2, whitneyJetS (whitneyPerturbation b) x p q r = 0) :
    fderiv ℝ (fun p : WhitneyParameter => whitneyBad3Map h i (x, p)) a b =
      whitneyBad3CubicVariation
        (fun y => h y + whitneyPerturbation a y) b x i := by
  let F : WhitneyParameter → (Fin 3 → ℝ) := fun p => whitneyBad3Map h i (x, p)
  let V : Fin 3 → ℝ := whitneyBad3CubicVariation
    (fun y => h y + whitneyPerturbation a y) b x i
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F := by
    exact (contDiff_whitneyBad3Map hh i).comp
      (contDiff_const.prodMk contDiff_id)
  have hFd : DifferentiableAt ℝ F a :=
    (hFcd.contDiffAt (x := a)).differentiableAt (by simp)
  have hline : ∀ t : ℝ, F (a + t • b) = F a + t • V := by
    intro t
    have h := whitneyBad3Map_parameter_line_of_zero_lower_jets hh x a b t i hM hS
    funext k
    simpa [F, V, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun h k
  have hder := fderiv_eq_slope_of_affine_parameter_line F a b V hFd hline
  funext k
  exact congrFun hder k

/-- Linear variation of the Jacobian gradient when a quadratic centered
perturbation has zero first jet. -/
def whitneyQuadraticJacobianGradientVariation (g : E2 → E2)
    (b : WhitneyParameter) (x : E2) (k : Fin 2) : ℝ :=
  whitneyJetS (whitneyPerturbation b) x 0 0 k * whitneyJetM g x 1 1 +
    whitneyJetM g x 0 0 * whitneyJetS (whitneyPerturbation b) x 1 1 k -
    whitneyJetS (whitneyPerturbation b) x 0 1 k * whitneyJetM g x 1 0 -
    whitneyJetM g x 0 1 * whitneyJetS (whitneyPerturbation b) x 1 0 k

/-- Along a centered quadratic direction with zero first jet, the first two
coordinates of `Bad3` vary affinely; the `ψᵢ` slope is the row contraction of
the Jacobian-gradient variation. -/
theorem whitneyBad3Psi_parameter_line_of_zero_first_jet {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (i : Fin 2)
    (hM : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0) :
    whitneyBad3Map h i (x, a + t • b) 1 =
      whitneyBad3Map h i (x, a) 1 + t *
        (-whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 1 *
            whitneyQuadraticJacobianGradientVariation
              (fun y => h y + whitneyPerturbation a y) b x 0 +
          whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 0 *
            whitneyQuadraticJacobianGradientVariation
              (fun y => h y + whitneyPerturbation a y) b x 1) := by
  let g₀ : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let gt : E2 → E2 := fun y => h y + whitneyPerturbation (a + t • b) y
  have hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀ := hh.add (contDiff_whitneyPerturbation a)
  have hgt : ContDiff ℝ (⊤ : ℕ∞) gt :=
    hh.add (contDiff_whitneyPerturbation (a + t • b))
  have hm : ∀ p q : Fin 2, whitneyJetM gt x p q = whitneyJetM g₀ x p q := by
    intro p q
    have hM' : fderiv ℝ (whitneyPerturbation b) x (basisVector q) p = 0 := hM p q
    rw [whitneyJetM_parameter_line hh x a b t p q, hM']
    simp [g₀, whitneyJetM]
  have hs : ∀ p q r : Fin 2, whitneyJetS gt x p q r =
      whitneyJetS g₀ x p q r + t * whitneyJetS (whitneyPerturbation b) x p q r := by
    intro p q r
    rw [whitneyJetS_parameter_line hh x a b t p q r]
    simp [g₀, whitneyJetS, whitneyJetM]
  have hj (k : Fin 2) : whitneyJetJderiv gt x k =
      whitneyJetJderiv g₀ x k +
        t * whitneyQuadraticJacobianGradientVariation g₀ b x k := by
    rw [whitneyJetJderiv_eq_whitneyJetJk hgt x k,
      whitneyJetJderiv_eq_whitneyJetJk hg₀ x k]
    simp [whitneyJetJk, hm, hs, whitneyQuadraticJacobianGradientVariation]
    ring
  have hpsi : whitneyPsi gt x i = whitneyPsi g₀ x i + t *
      (-whitneyJetM g₀ x i 1 *
          whitneyQuadraticJacobianGradientVariation g₀ b x 0 +
        whitneyJetM g₀ x i 0 *
          whitneyQuadraticJacobianGradientVariation g₀ b x 1) := by
    simp [whitneyPsi, hm, hj]
    ring
  have hmap₁ (c : WhitneyParameter) :
      whitneyBad3Map h i (x, c) 1 =
        whitneyPsi (fun y => h y + whitneyPerturbation c y) x i := by
    rw [whitneyBad3Map_eq_whitneyJetMap hh x c i]
    simp
  rw [hmap₁ (a + t • b), hmap₁ a]
  simpa [g₀] using hpsi

/-- The `ψᵢ` parameter derivative in a centered quadratic direction is its
row contraction with the induced variation of `∇J`. -/
theorem fderiv_whitneyBad3Psi_parameter_direction_quadratic {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (i : Fin 2)
    (hM : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0) :
    fderiv ℝ (fun p : WhitneyParameter => whitneyBad3Map h i (x, p) 1) a b =
      -whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 1 *
          whitneyQuadraticJacobianGradientVariation
            (fun y => h y + whitneyPerturbation a y) b x 0 +
        whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 0 *
          whitneyQuadraticJacobianGradientVariation
            (fun y => h y + whitneyPerturbation a y) b x 1 := by
  let F : WhitneyParameter → ℝ := fun p => whitneyBad3Map h i (x, p) 1
  let V := -whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 1 *
      whitneyQuadraticJacobianGradientVariation
        (fun y => h y + whitneyPerturbation a y) b x 0 +
    whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 0 *
      whitneyQuadraticJacobianGradientVariation
        (fun y => h y + whitneyPerturbation a y) b x 1
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F := by
    have hEq : F = fun p => whitneyBad3PsiJoint h i (x, p) := by
      funext p
      simp [F, whitneyBad3Map, whitneyBad3PsiJoint]
    rw [hEq]
    exact (contDiff_whitneyBad3PsiJoint hh i).comp
      (contDiff_const.prodMk contDiff_id)
  have hFd : DifferentiableAt ℝ F a :=
    (hFcd.contDiffAt (x := a)).differentiableAt (by simp)
  have hline : ∀ t : ℝ, F (a + t • b) = F a + t * V := by
    intro t
    have h := whitneyBad3Psi_parameter_line_of_zero_first_jet hh x a b t i hM
    simpa [F, V] using h
  exact fderiv_eq_slope_of_affine_parameter_line F a b V hFd hline

/-- The complete `Bad2` map is quadratic along each parameter line. -/
theorem whitneyBad2Map_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter) (t : ℝ) :
    whitneyBad2Map h (x, a + t • b) =
      fun k => whitneyBad2Map h (x, a) k +
        t * whitneyBad2LinearVariation h a b x k +
        t ^ 2 * whitneyBad2QuadraticVariation b x k := by
  funext k
  fin_cases k
  · change whitneyDeterminantJoint h (x, a + t • b) = _
    rw [whitneyDeterminantJoint_parameter_line hh x a b t]
    simp [whitneyBad2Map, whitneyBad2LinearVariation, whitneyBad2QuadraticVariation]
  · change whitneyDeterminantXDerivative h (x, a + t • b) 0 = _
    rw [whitneyDeterminantXDerivative_parameter_line hh x a b t 0]
    simp [whitneyBad2Map, whitneyBad2LinearVariation, whitneyBad2QuadraticVariation]
  · change whitneyDeterminantXDerivative h (x, a + t • b) 1 = _
    rw [whitneyDeterminantXDerivative_parameter_line hh x a b t 1]
    simp [whitneyBad2Map, whitneyBad2LinearVariation, whitneyBad2QuadraticVariation]

/-- Directional derivative of `Bad2` in parameter direction `b`; this extracts
the linear coefficient of its quadratic parameter-line formula. -/
theorem fderiv_whitneyBad2Map_parameter_direction {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter) :
    fderiv ℝ (fun p : WhitneyParameter => whitneyBad2Map h (x, p)) a b =
      whitneyBad2LinearVariation h a b x := by
  let F : WhitneyParameter → (Fin 3 → ℝ) := fun p => whitneyBad2Map h (x, p)
  let γ : ℝ → WhitneyParameter := fun t => a + t • b
  let V : Fin 3 → ℝ := whitneyBad2LinearVariation h a b x
  let W : Fin 3 → ℝ := whitneyBad2QuadraticVariation b x
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F := by
    exact (contDiff_whitneyBad2Map hh).comp (contDiff_const.prodMk contDiff_id)
  have hF : HasFDerivAt F (fderiv ℝ F a) a :=
    ((hFcd.of_le (by exact_mod_cast le_top)).contDiffAt (x := a)).differentiableAt
      one_ne_zero |>.hasFDerivAt
  have hγ : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight b) 0 := by
    change HasFDerivAt (fun t : ℝ => a + t • b) _ 0
    exact (hasFDerivAt_id (0 : ℝ)).smul_const b |>.const_add a
  have hF' : HasFDerivAt F (fderiv ℝ F a) (γ 0) := by simpa [γ] using hF
  have hcomp := hF'.comp 0 hγ
  have hpath : (fun t : ℝ => F (γ t)) =
      (fun t => F a + t • V + t ^ 2 • W) := by
    funext t
    apply funext
    intro k
    have hcoord := congrFun (whitneyBad2Map_parameter_line hh x a b t) k
    simpa [F, γ, V, W, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcoord
  have hcomp' := hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (congrFun hpath t).symm)
  have hlin : HasFDerivAt (fun t : ℝ => t • V)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight V) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const V
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have hquad : HasFDerivAt (fun t : ℝ => t ^ 2 • W)
      (0 : ℝ →L[ℝ] (Fin 3 → ℝ)) 0 := by
    have hq := hpow.smul_const (W : Fin 3 → ℝ)
    simpa using hq.hasFDerivAt
  have hconst : HasFDerivAt (fun _ : ℝ => F a)
      (0 : ℝ →L[ℝ] (Fin 3 → ℝ)) 0 := by
    exact hasFDerivAt_const (F a) 0
  have hpoly₀ := (hconst.add hlin).add hquad
  have hpoly : HasFDerivAt (fun t : ℝ => F a + t • V + t ^ 2 • W)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight V) 0 := by
    simpa using hpoly₀
  have hder := hcomp'.unique hpoly
  have hder1 := congrArg (fun L : ℝ →L[ℝ] (Fin 3 → ℝ) => L 1) hder
  simpa [F, γ, V, ContinuousLinearMap.comp_apply] using hder1

/-- At every nonzero planar linear map, some first-jet variation changes its
determinant to first order. This is the algebraic pivot used for the first
coordinate of the `Bad2` parameter differential. -/
theorem exists_matrix_variation_with_nonzero_det_derivative
    (M : E2 →L[ℝ] E2) (hM : M ≠ 0) :
    ∃ A : E2 →L[ℝ] E2,
      M (basisVector 0) 0 * A (basisVector 1) 1 +
        A (basisVector 0) 0 * M (basisVector 1) 1 -
        (M (basisVector 1) 0 * A (basisVector 0) 1 +
          A (basisVector 1) 0 * M (basisVector 0) 1) ≠ 0 := by
  have hcoeff : M (basisVector 0) 0 ≠ 0 ∨ M (basisVector 1) 0 ≠ 0 ∨
      M (basisVector 0) 1 ≠ 0 ∨ M (basisVector 1) 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hM
    apply ContinuousLinearMap.ext
    intro v
    ext i
    rw [plane_vector_expansion v]
    simp only [map_add, map_smul]
    fin_cases i <;> simp_all
  rcases hcoeff with h00 | h10 | h01 | h11
  · refine ⟨whitneyMatrixLinearMap (fun k => if k.val = 3 then 1 else 0), ?_⟩
    simp [whitneyMatrixLinearMap_apply_basis]
    exact h00
  · refine ⟨whitneyMatrixLinearMap (fun k => if k.val = 2 then 1 else 0), ?_⟩
    simp [whitneyMatrixLinearMap_apply_basis]
    exact h10
  · refine ⟨whitneyMatrixLinearMap (fun k => if k.val = 1 then 1 else 0), ?_⟩
    simp [whitneyMatrixLinearMap_apply_basis]
    exact h01
  · refine ⟨whitneyMatrixLinearMap (fun k => if k.val = 0 then 1 else 0), ?_⟩
    simp [whitneyMatrixLinearMap_apply_basis]
    exact h11

/-- First variation of the determinant at a planar linear map. -/
def whitneyDeterminantFirstVariation (M A : E2 →L[ℝ] E2) : ℝ :=
  M (basisVector 0) 0 * A (basisVector 1) 1 +
    A (basisVector 0) 0 * M (basisVector 1) 1 -
    (M (basisVector 1) 0 * A (basisVector 0) 1 +
      A (basisVector 1) 0 * M (basisVector 0) 1)

/-- For a nonzero planar linear map, its determinant first variation ranges
over all real numbers. This strengthens the nonzero-pivot lemma to the exact
scalar freedom needed to prescribe the Jacobian coordinate of `Bad2`. -/
theorem surjective_whitneyDeterminantFirstVariation (M : E2 →L[ℝ] E2)
    (hM : M ≠ 0) : Function.Surjective (whitneyDeterminantFirstVariation M) := by
  obtain ⟨A, hA⟩ := exists_matrix_variation_with_nonzero_det_derivative M hM
  intro y
  refine ⟨(y / whitneyDeterminantFirstVariation M A) • A, ?_⟩
  have hsmul : ∀ r : ℝ,
      whitneyDeterminantFirstVariation M (r • A) =
        r * whitneyDeterminantFirstVariation M A := by
    intro r
    simp [whitneyDeterminantFirstVariation, smul_eq_mul]
    ring
  rw [hsmul]
  exact div_mul_cancel₀ y hA

/-- If a parameter direction represents the affine map `A`, its first
variation of the determinant is the usual determinant differential. -/
theorem whitneyDeterminantLinearVariation_eq_firstVariation
    {h : E2 → E2} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (a b : WhitneyParameter) (x : E2) (A : E2 →L[ℝ] E2)
    (hpert : ∀ y, whitneyPerturbation b y = A y) :
    whitneyDeterminantLinearVariation h a b x =
      whitneyDeterminantFirstVariation
        (fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x) A := by
  have hfd : fderiv ℝ (whitneyPerturbation b) x = A := by
    have heq : whitneyPerturbation b = fun y => A y := funext hpert
    rw [heq]
    exact A.hasFDerivAt.fderiv
  let M : E2 →L[ℝ] E2 := fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x
  have h00 : whitneyBad1Map h (x, a) 0 = M (basisVector 0) 0 := by
    simpa [M, whitneyMatrixCoordinate] using whitneyBad1Map_eq_fderiv_entry hh a x 0
  have h01 : whitneyBad1Map h (x, a) 1 = M (basisVector 1) 0 := by
    simpa [M, whitneyMatrixCoordinate] using whitneyBad1Map_eq_fderiv_entry hh a x 1
  have h10 : whitneyBad1Map h (x, a) 2 = M (basisVector 0) 1 := by
    simpa [M, whitneyMatrixCoordinate] using whitneyBad1Map_eq_fderiv_entry hh a x 2
  have h11 : whitneyBad1Map h (x, a) 3 = M (basisVector 1) 1 := by
    simpa [M, whitneyMatrixCoordinate] using whitneyBad1Map_eq_fderiv_entry hh a x 3
  rw [whitneyDeterminantLinearVariation, whitneyDeterminantFirstVariation]
  rw [h00, h01, h10, h11]
  simp [hfd]
  ring

/-- A centered quadratic perturbation has zero first spatial jet at its
center, regardless of its constant subtraction used to keep the polynomial
family free of constant terms. -/
theorem fderiv_centered_quadratic_zero (L : E2 →L[ℝ] ℝ) (x : E2)
    (c : ℝ) (α : E2) :
    fderiv ℝ (fun y : E2 => ((L (y - x)) ^ 2 - c) • α) x = 0 := by
  let g : E2 → ℝ := fun y => L (y - x)
  have hg : HasFDerivAt g L x := by
    have hfun : g = fun y => L y - L x := by
      funext y
      simp [g, map_sub]
    rw [hfun]
    exact L.hasFDerivAt.sub_const (L x)
  have hpow : HasDerivAt (fun z : ℝ => z ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have hgx : g x = 0 := by simp [g]
  have hpow' : HasFDerivAt (fun z : ℝ => z ^ 2)
      (0 : ℝ →L[ℝ] ℝ) (g x) := by
    simpa [hgx] using hpow.hasFDerivAt
  have hsq : HasFDerivAt (fun y : E2 => (g y) ^ 2)
      (0 : E2 →L[ℝ] ℝ) x := by
    change HasFDerivAt (fun y : E2 => (fun z : ℝ => z ^ 2) (g y))
      (0 : E2 →L[ℝ] ℝ) x
    exact hpow'.comp x hg
  have hsub : HasFDerivAt (fun y : E2 => (g y) ^ 2 - c)
      (0 : E2 →L[ℝ] ℝ) x := by
    simpa using hsq.sub_const c
  have hsmul : HasFDerivAt (fun y : E2 => ((g y) ^ 2 - c) • α)
      (0 : E2 →L[ℝ] E2) x := by
    simpa using hsub.smul_const α
  have hfun : (fun y : E2 => ((L (y - x)) ^ 2 - c) • α) =
      (fun y => ((g y) ^ 2 - c) • α) := by
    rfl
  rw [hfun]
  exact hsmul.fderiv

/-- Spatial derivative of a translated linear form squared. -/
theorem fderiv_translated_linear_square (L : E2 →L[ℝ] ℝ) (x z : E2) :
    fderiv ℝ (fun y : E2 => (L (y - x)) ^ 2) z =
      (2 * L (z - x)) • L := by
  let g : E2 → ℝ := fun y => L (y - x)
  have hg : HasFDerivAt g L z := by
    have hfun : g = fun y => L y - L x := by
      funext y
      simp [g, map_sub]
    rw [hfun]
    exact L.hasFDerivAt.sub_const (L x)
  have hmul : DifferentiableAt ℝ g z := hg.differentiableAt
  have hsq : (fun y : E2 => (L (y - x)) ^ 2) = fun y => g y * g y := by
    funext y
    simp [g, pow_two]
  rw [hsq, fderiv_fun_mul hmul hmul, hg.fderiv]
  rw [← add_smul]
  congr 1
  simp [g, map_sub]
  ring

/-- The derivative field of a translated linear square has the expected
symmetric second derivative at its center. -/
theorem fderiv_translated_linear_square_gradient (L : E2 →L[ℝ] ℝ)
    (x v : E2) :
    fderiv ℝ (fun y : E2 =>
      fderiv ℝ (fun w : E2 => (L (w - x)) ^ 2) y v) x v =
        2 * L v * L v := by
  have hfun : (fun y : E2 =>
      fderiv ℝ (fun w : E2 => (L (w - x)) ^ 2) y v) =
        (fun y : E2 => (2 * L v) * L (y - x)) := by
    funext y
    rw [fderiv_translated_linear_square]
    simp [smul_eq_mul]
    ring
  rw [hfun]
  let g : E2 → ℝ := fun y => L (y - x)
  have hlin : HasFDerivAt g L x := by
    have hfun' : g = fun y => L y - L x := by
      funext y
      simp [g, map_sub]
    rw [hfun']
    exact L.hasFDerivAt.sub_const (L x)
  have hmul : HasFDerivAt (fun y : E2 => (2 * L v) * g y)
      ((2 * L v) • L) x := hlin.const_mul (2 * L v)
  have hder := hmul.fderiv
  rw [hder]
  simp [smul_eq_mul]

/-- Mixed second derivative of a translated linear square. -/
theorem fderiv_translated_linear_square_mixed (L : E2 →L[ℝ] ℝ)
    (x v w : E2) :
    fderiv ℝ (fun y : E2 =>
      fderiv ℝ (fun z : E2 => (L (z - x)) ^ 2) y v) x w =
        2 * L v * L w := by
  have hfun : (fun y : E2 =>
      fderiv ℝ (fun z : E2 => (L (z - x)) ^ 2) y v) =
        (fun y : E2 => (2 * L v) * L (y - x)) := by
    funext y
    rw [fderiv_translated_linear_square]
    simp [smul_eq_mul]
    ring
  rw [hfun]
  let g : E2 → ℝ := fun y => L (y - x)
  have hlin : HasFDerivAt g L x := by
    have hfun' : g = fun y => L y - L x := by
      funext y
      simp [g, map_sub]
    rw [hfun']
    exact L.hasFDerivAt.sub_const (L x)
  have hmul : HasFDerivAt (fun y : E2 => (2 * L v) * g y)
      ((2 * L v) • L) x := hlin.const_mul (2 * L v)
  rw [hmul.fderiv]
  simp [smul_eq_mul]

/-- Mixed second derivative of a centered quadratic perturbation, in an
output coordinate. The subtracted constant is immaterial to the Hessian. -/
theorem fderiv_centered_quadratic_mixed_component
    (L : E2 →L[ℝ] ℝ) (x : E2) (c : ℝ) (α : E2)
    (i j k : Fin 2) :
    fderiv ℝ (fun z : E2 =>
      fderiv ℝ (fun y : E2 => ((L (y - x)) ^ 2 - c) • α) z
        (basisVector j) i) x (basisVector k) =
      2 * L (basisVector j) * L (basisVector k) * α i := by
  let F : E2 → E2 := fun y => ((L (y - x)) ^ 2 - c) • α
  have hfirst : ∀ z : E2,
      fderiv ℝ F z (basisVector j) i =
        (2 * L (z - x)) * L (basisVector j) * α i := by
    intro z
    have hlin : HasFDerivAt (fun y : E2 => L (y - x)) L z := by
      have heq : (fun y : E2 => L (y - x)) = fun y => L y - L x := by
        funext y
        simp [map_sub]
      rw [heq]
      exact L.hasFDerivAt.sub_const (L x)
    have hsq : HasFDerivAt (fun y : E2 => (L (y - x)) ^ 2)
        ((2 * L (z - x)) • L) z := by
      have hd := fderiv_translated_linear_square L x z
      have hdiff : DifferentiableAt ℝ (fun y : E2 => (L (y - x)) ^ 2) z :=
        hlin.differentiableAt.pow 2
      exact (hdiff.hasFDerivAt).congr_fderiv hd
    have hsub : HasFDerivAt (fun y : E2 => (L (y - x)) ^ 2 - c)
        ((2 * L (z - x)) • L) z := by
      simpa using hsq.sub_const c
    have hF : HasFDerivAt F
        (((2 * L (z - x)) • L).smulRight α) z := by
      simpa [F] using hsub.smul_const α
    have heval := congrArg (fun A : E2 →L[ℝ] E2 => A (basisVector j) i) hF.fderiv
    simpa [F, ContinuousLinearMap.smulRight_apply, smul_eq_mul] using heval
  have hfun : (fun z : E2 => fderiv ℝ F z (basisVector j) i) =
      fun z => (2 * L (z - x)) * L (basisVector j) * α i := by
    funext z
    exact hfirst z
  rw [hfun]
  have hlin : HasFDerivAt (fun z : E2 => L (z - x)) L x := by
    have heq : (fun z : E2 => L (z - x)) = fun z => L z - L x := by
      funext z
      simp [map_sub]
    rw [heq]
    exact L.hasFDerivAt.sub_const (L x)
  have hmul := hlin.const_mul (2 * L (basisVector j) * α i)
  have hEq : (fun z : E2 => (2 * L (z - x)) * L (basisVector j) * α i) =
      fun z => (2 * L (basisVector j) * α i) * L (z - x) := by
    funext z
    ring
  rw [hEq, hmul.fderiv]
  simp [smul_eq_mul]
  ring

private theorem fderiv_whitneyPerturbation_add_at
    (a b : WhitneyParameter) (x : E2) :
    fderiv ℝ (whitneyPerturbation (a + b)) x =
      fderiv ℝ (whitneyPerturbation a) x +
        fderiv ℝ (whitneyPerturbation b) x := by
  have hfun : whitneyPerturbation (a + b) =
      whitneyPerturbation a + whitneyPerturbation b := by
    funext y
    exact whitneyPerturbation_add a b y
  have haC : ContDiff ℝ 1 (whitneyPerturbation a) :=
    (contDiff_whitneyPerturbation a).of_le (by exact_mod_cast le_top)
  have hbC : ContDiff ℝ 1 (whitneyPerturbation b) :=
    (contDiff_whitneyPerturbation b).of_le (by exact_mod_cast le_top)
  rw [hfun]
  exact fderiv_add
    ((haC.contDiffAt (x := x)).differentiableAt one_ne_zero)
    ((hbC.contDiffAt (x := x)).differentiableAt one_ne_zero)

private theorem fderiv_whitneyPerturbation_smul_at
    (r : ℝ) (a : WhitneyParameter) (x : E2) :
    fderiv ℝ (whitneyPerturbation (r • a)) x =
      r • fderiv ℝ (whitneyPerturbation a) x := by
  have hfun : whitneyPerturbation (r • a) = r • whitneyPerturbation a := by
    funext y
    exact whitneyPerturbation_smul r a y
  rw [hfun]
  exact congrFun (fderiv_const_smul_field r) x

/-- Every rank-one symmetric Hessian is realized by the finite parameter
family as a centered quadratic perturbation. -/
theorem exists_whitney_parameter_with_quadratic_hessian
    (L : E2 →L[ℝ] ℝ) (x α : E2) :
    ∃ b : WhitneyParameter, fderiv ℝ (whitneyPerturbation b) x = 0 ∧
      ∀ i j k : Fin 2,
      fderiv ℝ (fun z : E2 =>
        fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) x
          (basisVector k) =
        2 * L (basisVector j) * L (basisVector k) * α i := by
  obtain ⟨b, hb⟩ :=
    exists_whitneyPerturbation_centered α L.toLinearMap 1 x
  have hfun : whitneyPerturbation b =
      (fun y : E2 => ((L (y - x)) ^ 2 - (L (-x)) ^ 2) • α) := by
    funext y
    simpa using hb y
  have hder := congrArg (fun f : E2 → E2 => fderiv ℝ f x) hfun
  have hzero : fderiv ℝ (whitneyPerturbation b) x = 0 := by
    rw [hder]
    exact fderiv_centered_quadratic_zero L x ((L (-x)) ^ 2) α
  refine ⟨b, hzero, ?_⟩
  intro i j k
  have hder := congrArg
    (fun f : E2 → E2 => fderiv ℝ (fun z : E2 =>
      fderiv ℝ f z (basisVector j) i) x (basisVector k)) hfun
  simpa using hder.trans
    (fderiv_centered_quadratic_mixed_component L x ((L (-x)) ^ 2) α i j k)

/-- A translated cubic has zero jets through order two at its center and the
expected symmetric third jet. -/
theorem fderiv_centered_cubic_third_component
    (L : E2 →L[ℝ] ℝ) (x : E2) (c : ℝ) (α : E2)
    (i j k l : Fin 2) :
    fderiv ℝ (fun z : E2 =>
      fderiv ℝ (fun w : E2 =>
        fderiv ℝ (fun y : E2 => ((L (y - x)) ^ 3 - c) • α) w
          (basisVector j) i) z (basisVector k)) x (basisVector l) =
      6 * L (basisVector j) * L (basisVector k) * L (basisVector l) * α i := by
  let g : E2 → ℝ := fun y => L (y - x)
  have hlin (z : E2) : HasFDerivAt g L z := by
    have hfun : g = fun y => L y - L x := by
      funext y
      simp [g, map_sub]
    rw [hfun]
    exact L.hasFDerivAt.sub_const (L x)
  have hfirst (z : E2) :
      fderiv ℝ (fun y : E2 => (g y ^ 3 - c) • α) z =
        (((3 * g z ^ 2) • L).smulRight α) := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 3) (3 * g z ^ 2) (g z) := by
      simpa using (hasDerivAt_pow 3 (g z))
    have hcomp := hp.hasFDerivAt.comp z (hlin z)
    have hsub := hcomp.sub_const c
    have hsmul := hsub.smul_const α
    have hclm :
        (ContinuousLinearMap.toSpanSingleton ℝ (3 * g z ^ 2) ∘SL L) =
          (3 * g z ^ 2) • L := by
      ext v
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have hfd := hsmul.fderiv
    rw [hclm] at hfd
    exact hfd
  have hsecond (z : E2) (k : Fin 2) :
      fderiv ℝ (fun w : E2 =>
        fderiv ℝ (fun y : E2 => (g y ^ 3 - c) • α) w (basisVector j) i)
        z (basisVector k) =
      6 * g z * L (basisVector j) * L (basisVector k) * α i := by
    have hfirstFun : (fun w : E2 =>
        fderiv ℝ (fun y : E2 => (g y ^ 3 - c) • α) w (basisVector j) i) =
        fun w => 3 * g w ^ 2 * L (basisVector j) * α i := by
      funext w
      have heval := congrArg (fun A : E2 →L[ℝ] E2 => A (basisVector j) i) (hfirst w)
      simpa [ContinuousLinearMap.smulRight_apply, smul_eq_mul] using heval
    rw [hfirstFun]
    have hsquare := fderiv_translated_linear_square L x z
    have hdiff : DifferentiableAt ℝ (fun w : E2 => g w ^ 2) z := by
      have hg : DifferentiableAt ℝ g z := (hlin z).differentiableAt
      exact hg.pow 2
    have hsquareFD : HasFDerivAt (fun w : E2 => g w ^ 2)
        ((2 * g z) • L) z := hdiff.hasFDerivAt.congr_fderiv (by simpa [g] using hsquare)
    have hmul := hsquareFD.const_mul (3 * L (basisVector j) * α i)
    have hEq : (fun w : E2 => 3 * g w ^ 2 * L (basisVector j) * α i) =
        fun w => (3 * L (basisVector j) * α i) * g w ^ 2 := by
      funext w
      ring
    rw [hEq, hmul.fderiv]
    simp [g, smul_eq_mul]
    ring
  have hthirdFun : (fun z : E2 =>
      fderiv ℝ (fun w : E2 =>
        fderiv ℝ (fun y : E2 => (g y ^ 3 - c) • α) w (basisVector j) i)
        z (basisVector k)) =
      fun z => 6 * g z * L (basisVector j) * L (basisVector k) * α i := by
    funext z
    exact hsecond z k
  rw [hthirdFun]
  have hmul := (hlin x).const_mul
    (6 * L (basisVector j) * L (basisVector k) * α i)
  have hEq : (fun z : E2 => 6 * g z * L (basisVector j) *
      L (basisVector k) * α i) =
      fun z => (6 * L (basisVector j) * L (basisVector k) * α i) * g z := by
    funext z
    ring
  rw [hEq, hmul.fderiv]
  simp [smul_eq_mul]
  ring

/-- A centered cube has zero first jet at its center. -/
theorem fderiv_centered_cubic_zero (L : E2 →L[ℝ] ℝ) (x : E2)
    (c : ℝ) (α : E2) :
    fderiv ℝ (fun y : E2 => ((L (y - x)) ^ 3 - c) • α) x = 0 := by
  let g : E2 → ℝ := fun y => L (y - x)
  have hlin : HasFDerivAt g L x := by
    have hfun : g = fun y => L y - L x := by
      funext y
      simp [g, map_sub]
    rw [hfun]
    exact L.hasFDerivAt.sub_const (L x)
  have hgx : g x = 0 := by simp [g]
  have hp : HasDerivAt (fun r : ℝ => r ^ 3) 0 (g x) := by
    simpa [hgx] using (hasDerivAt_pow 3 (0 : ℝ))
  have hcomp := hp.hasFDerivAt.comp x hlin
  have hsub := hcomp.sub_const c
  have hsmul := hsub.smul_const α
  simpa [g, hgx] using hsmul.fderiv

/-- A centered cube has zero second spatial jet at its center. -/
theorem fderiv_centered_cubic_second_component
    (L : E2 →L[ℝ] ℝ) (x : E2) (c : ℝ) (α : E2)
    (i j k : Fin 2) :
    fderiv ℝ (fun z : E2 =>
      fderiv ℝ (fun y : E2 => ((L (y - x)) ^ 3 - c) • α) z
        (basisVector j) i) x (basisVector k) = 0 := by
  let g : E2 → ℝ := fun y => L (y - x)
  have hfirst : ∀ z : E2,
      fderiv ℝ (fun y : E2 => ((g y) ^ 3 - c) • α) z =
        (((3 * g z ^ 2) • L).smulRight α) := by
    intro z
    have hlin : HasFDerivAt g L z := by
      have hfun : g = fun y => L y - L x := by
        funext y
        simp [g, map_sub]
      rw [hfun]
      exact L.hasFDerivAt.sub_const (L x)
    have hp : HasDerivAt (fun r : ℝ => r ^ 3) (3 * g z ^ 2) (g z) := by
      simpa using (hasDerivAt_pow 3 (g z))
    have hcomp := hp.hasFDerivAt.comp z hlin
    have hsmul := (hcomp.sub_const c).smul_const α
    have hclm :
        (ContinuousLinearMap.toSpanSingleton ℝ (3 * g z ^ 2) ∘SL L) =
          (3 * g z ^ 2) • L := by
      ext v
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have hfd := hsmul.fderiv
    rw [hclm] at hfd
    exact hfd
  have hfun : (fun z : E2 =>
      fderiv ℝ (fun y : E2 => ((g y) ^ 3 - c) • α) z (basisVector j) i) =
      fun z => 3 * g z ^ 2 * L (basisVector j) * α i := by
    funext z
    have heval := congrArg (fun A : E2 →L[ℝ] E2 => A (basisVector j) i) (hfirst z)
    simpa [ContinuousLinearMap.smulRight_apply, smul_eq_mul] using heval
  rw [hfun]
  have hsquare := fderiv_translated_linear_square L x x
  have hdiff : DifferentiableAt ℝ (fun w : E2 => g w ^ 2) x := by
    have hg : DifferentiableAt ℝ g x := by
      have hlin : HasFDerivAt g L x := by
        have heq : g = fun y => L y - L x := by
          funext y
          simp [g, map_sub]
        rw [heq]
        exact L.hasFDerivAt.sub_const (L x)
      exact hlin.differentiableAt
    exact hg.pow 2
  have hsquareFD : HasFDerivAt (fun w : E2 => g w ^ 2)
      ((2 * g x) • L) x := hdiff.hasFDerivAt.congr_fderiv (by simpa [g] using hsquare)
  have hmul := hsquareFD.const_mul (3 * L (basisVector j) * α i)
  have hEq : (fun z : E2 => 3 * g z ^ 2 * L (basisVector j) * α i) =
      fun z => (3 * L (basisVector j) * α i) * g z ^ 2 := by
    funext z
    ring
  rw [hEq, hmul.fderiv]
  simp [g, smul_eq_mul]

/-- Every pure symmetric third-order jet in one direction and one output is
realized by the finite perturbation family, with lower-order jets zero. -/
theorem exists_whitney_parameter_with_centered_cubic_jet
    (L : E2 →L[ℝ] ℝ) (x α : E2) :
    ∃ b : WhitneyParameter,
      fderiv ℝ (whitneyPerturbation b) x = 0 ∧
      (∀ i j k : Fin 2,
        fderiv ℝ (fun z : E2 =>
          fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) x
            (basisVector k) = 0) ∧
      (∀ i j k l : Fin 2,
        fderiv ℝ (fun z : E2 =>
          fderiv ℝ (fun w : E2 =>
            fderiv ℝ (whitneyPerturbation b) w (basisVector j) i) z
              (basisVector k)) x (basisVector l) =
          6 * L (basisVector j) * L (basisVector k) *
            L (basisVector l) * α i) := by
  obtain ⟨b, hb⟩ := exists_whitneyPerturbation_centered α L.toLinearMap 2 x
  have hfun : whitneyPerturbation b =
      fun y : E2 => ((L (y - x)) ^ 3 - (L (-x)) ^ 3) • α := by
    funext y
    simpa using hb y
  refine ⟨b, ?_, ?_, ?_⟩
  · have hder := congrArg (fun f : E2 → E2 => fderiv ℝ f x) hfun
    rw [hder]
    exact fderiv_centered_cubic_zero L x ((L (-x)) ^ 3) α
  · intro i j k
    have hder := congrArg (fun f : E2 → E2 =>
      fderiv ℝ (fun z : E2 => fderiv ℝ f z (basisVector j) i)
        x (basisVector k)) hfun
    simpa using hder.trans
      (fderiv_centered_cubic_second_component L x ((L (-x)) ^ 3) α i j k)
  · intro i j k l
    have hder := congrArg (fun f : E2 → E2 =>
      fderiv ℝ (fun z : E2 => fderiv ℝ (fun w : E2 =>
        fderiv ℝ f w (basisVector j) i) z (basisVector k))
        x (basisVector l)) hfun
    simpa using hder.trans
      (fderiv_centered_cubic_third_component L x ((L (-x)) ^ 3) α i j k l)

private theorem fderiv_whitneyPerturbation_add_second
    (a b : WhitneyParameter) (x : E2) (i j k : Fin 2) :
    fderiv ℝ (fun z : E2 =>
      fderiv ℝ (whitneyPerturbation (a + b)) z (basisVector j) i) x
        (basisVector k) =
      fderiv ℝ (fun z : E2 =>
        fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) x
          (basisVector k) +
      fderiv ℝ (fun z : E2 =>
        fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) x
          (basisVector k) := by
  have hfun : (fun z : E2 =>
      fderiv ℝ (whitneyPerturbation (a + b)) z (basisVector j) i) =
      (fun z => fderiv ℝ (whitneyPerturbation a) z (basisVector j) i +
        fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) := by
    funext z
    have hadd : whitneyPerturbation (a + b) =
        whitneyPerturbation a + whitneyPerturbation b := by
      funext y
      exact whitneyPerturbation_add a b y
    rw [hadd]
    have hC1a : ContDiff ℝ 1 (whitneyPerturbation a) :=
      (contDiff_whitneyPerturbation a).of_le (by exact_mod_cast le_top)
    have hC1b : ContDiff ℝ 1 (whitneyPerturbation b) :=
      (contDiff_whitneyPerturbation b).of_le (by exact_mod_cast le_top)
    have hdiffa : DifferentiableAt ℝ (whitneyPerturbation a) z :=
      (hC1a.contDiffAt (x := z)).differentiableAt one_ne_zero
    have hdiffb : DifferentiableAt ℝ (whitneyPerturbation b) z :=
      (hC1b.contDiffAt (x := z)).differentiableAt one_ne_zero
    have hfd := fderiv_add hdiffa hdiffb
    have heval := congrArg (fun A : E2 →L[ℝ] E2 => A (basisVector j) i) hfd
    simpa using heval
  rw [hfun]
  have hC1a : ContDiff ℝ 1 (fun z : E2 =>
      fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) :=
    (contDiff_whitneyDirectionDerivativeEntry a i j).of_le (by exact_mod_cast le_top)
  have hC1b : ContDiff ℝ 1 (fun z : E2 =>
      fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) :=
    (contDiff_whitneyDirectionDerivativeEntry b i j).of_le (by exact_mod_cast le_top)
  have hfa : DifferentiableAt ℝ
      (fun z : E2 => fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) x :=
    (hC1a.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hfb : DifferentiableAt ℝ
      (fun z : E2 => fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) x :=
    (hC1b.contDiffAt (x := x)).differentiableAt one_ne_zero
  calc
    fderiv ℝ (fun z : E2 =>
        fderiv ℝ (whitneyPerturbation a) z (basisVector j) i +
          fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) x (basisVector k) =
        (fderiv ℝ (fun z : E2 =>
          fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) x +
         fderiv ℝ (fun z : E2 =>
          fderiv ℝ (whitneyPerturbation b) z (basisVector j) i) x) (basisVector k) := by
            rw [fderiv_fun_add hfa hfb]
    _ = _ := by simp

private theorem fderiv_whitneyPerturbation_smul_second
    (r : ℝ) (a : WhitneyParameter) (x : E2) (i j k : Fin 2) :
    fderiv ℝ (fun z : E2 =>
      fderiv ℝ (whitneyPerturbation (r • a)) z (basisVector j) i) x
        (basisVector k) =
      r * fderiv ℝ (fun z : E2 =>
        fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) x
          (basisVector k) := by
  have hfun : (fun z : E2 =>
      fderiv ℝ (whitneyPerturbation (r • a)) z (basisVector j) i) =
      (fun z => r * fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) := by
    funext z
    have hsmul : whitneyPerturbation (r • a) = r • whitneyPerturbation a := by
      funext y
      exact whitneyPerturbation_smul r a y
    rw [hsmul]
    have hfd : fderiv ℝ (r • whitneyPerturbation a) =
        r • fderiv ℝ (whitneyPerturbation a) := fderiv_const_smul_field r
    have hfdz := congrArg (fun D : E2 → (E2 →L[ℝ] E2) => D z) hfd
    have heval := congrArg (fun A : E2 →L[ℝ] E2 => A (basisVector j) i) hfdz
    simpa [smul_eq_mul] using heval
  rw [hfun]
  have hEq : (fun z : E2 => r *
      fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) =
      r • (fun z : E2 =>
        fderiv ℝ (whitneyPerturbation a) z (basisVector j) i) := by
    funext z
    simp [smul_eq_mul]
  rw [hEq]
  change fderiv ℝ (r • (fun z : E2 =>
    fderiv ℝ (whitneyPerturbation a) z (basisVector j) i)) x (basisVector k) = _
  rw [fderiv_const_smul_field]
  simp [smul_eq_mul]

set_option maxHeartbeats 5000000 in
private theorem fderiv_whitneyPerturbation_add_third
    (a b : WhitneyParameter) (x : E2) (i j k l : Fin 2) :
    fderiv ℝ (fun z : E2 => fderiv ℝ (fun w : E2 =>
      fderiv ℝ (whitneyPerturbation (a + b)) w (basisVector j) i)
      z (basisVector k)) x (basisVector l) =
    fderiv ℝ (fun z : E2 => fderiv ℝ (fun w : E2 =>
      fderiv ℝ (whitneyPerturbation a) w (basisVector j) i)
      z (basisVector k)) x (basisVector l) +
    fderiv ℝ (fun z : E2 => fderiv ℝ (fun w : E2 =>
      fderiv ℝ (whitneyPerturbation b) w (basisVector j) i)
      z (basisVector k)) x (basisVector l) := by
  let A : E2 → ℝ := fun z => fderiv ℝ
    (fun w : E2 => fderiv ℝ (whitneyPerturbation a) w (basisVector j) i)
    z (basisVector k)
  let B : E2 → ℝ := fun z => fderiv ℝ
    (fun w : E2 => fderiv ℝ (whitneyPerturbation b) w (basisVector j) i)
    z (basisVector k)
  have hsum : (fun z : E2 => fderiv ℝ (fun w : E2 =>
      fderiv ℝ (whitneyPerturbation (a + b)) w (basisVector j) i)
      z (basisVector k)) = A + B := by
    funext z
    exact fderiv_whitneyPerturbation_add_second a b z i j k
  have hCa : ContDiff ℝ 1 A := by
    have hE := contDiff_whitneyDirectionDerivativeEntry a i j
    have hD := contDiff_top_fderiv_apply hE (basisVector k)
    simpa [A] using hD.of_le (by exact_mod_cast le_top)
  have hCb : ContDiff ℝ 1 B := by
    have hE := contDiff_whitneyDirectionDerivativeEntry b i j
    have hD := contDiff_top_fderiv_apply hE (basisVector k)
    simpa [B] using hD.of_le (by exact_mod_cast le_top)
  rw [hsum]
  change fderiv ℝ (fun y : E2 => A y + B y) x (basisVector l) =
    fderiv ℝ A x (basisVector l) + fderiv ℝ B x (basisVector l)
  rw [fderiv_fun_add
    ((hCa.contDiffAt (x := x)).differentiableAt one_ne_zero)
    ((hCb.contDiffAt (x := x)).differentiableAt one_ne_zero)]
  simp [A, B]

private theorem fderiv_whitneyPerturbation_smul_third
    (r : ℝ) (a : WhitneyParameter) (x : E2) (i j k l : Fin 2) :
    fderiv ℝ (fun z : E2 => fderiv ℝ (fun w : E2 =>
      fderiv ℝ (whitneyPerturbation (r • a)) w (basisVector j) i)
      z (basisVector k)) x (basisVector l) =
    r * fderiv ℝ (fun z : E2 => fderiv ℝ (fun w : E2 =>
      fderiv ℝ (whitneyPerturbation a) w (basisVector j) i)
      z (basisVector k)) x (basisVector l) := by
  let A : E2 → ℝ := fun z => fderiv ℝ
    (fun w : E2 => fderiv ℝ (whitneyPerturbation a) w (basisVector j) i)
    z (basisVector k)
  have hmul : (fun z : E2 => fderiv ℝ (fun w : E2 =>
      fderiv ℝ (whitneyPerturbation (r • a)) w (basisVector j) i)
      z (basisVector k)) = r • A := by
    funext z
    rw [fderiv_whitneyPerturbation_smul_second]
    simp [A, smul_eq_mul]
  have hCa : ContDiff ℝ 1 A := by
    have hE := contDiff_whitneyDirectionDerivativeEntry a i j
    have hD := contDiff_top_fderiv_apply hE (basisVector k)
    simpa [A] using hD.of_le (by exact_mod_cast le_top)
  rw [hmul, fderiv_const_smul_field]
  simp [A, smul_eq_mul]

/-- Indexing of the eight independent symmetric third-jet coordinates: four
for each output coordinate. -/
def whitneyThirdJetIndex (i j k l : Fin 2) : Fin 8 :=
  ⟨4 * i.val + j.val + k.val + l.val, by omega⟩

/-- The finite family realizes every symmetric third jet while its first and
second spatial jets vanish at the chosen center. Pure cubes in the directions
`e₀`, `e₁`, `e₀+e₁`, and `e₀−e₁` span the binary cubics. -/
theorem exists_whitney_parameter_with_prescribed_third_jet
    (z : Fin 8 → ℝ) (x : E2) :
    ∃ b : WhitneyParameter,
      fderiv ℝ (whitneyPerturbation b) x = 0 ∧
      (∀ i j k : Fin 2,
        fderiv ℝ (fun y : E2 => fderiv ℝ (whitneyPerturbation b) y
          (basisVector j) i) x (basisVector k) = 0) ∧
      (∀ i j k l : Fin 2,
        fderiv ℝ (fun y : E2 => fderiv ℝ (fun w : E2 =>
          fderiv ℝ (whitneyPerturbation b) w (basisVector j) i) y
            (basisVector k)) x (basisVector l) = z (whitneyThirdJetIndex i j k l)) := by
  let L0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let LS : E2 →L[ℝ] ℝ := L0 + L1
  let LD : E2 →L[ℝ] ℝ := L0 - L1
  let a0 := fun i : Fin 2 => z ⟨4 * i.val, by omega⟩
  let a1 := fun i : Fin 2 => z ⟨4 * i.val + 1, by omega⟩
  let a2 := fun i : Fin 2 => z ⟨4 * i.val + 2, by omega⟩
  let a3 := fun i : Fin 2 => z ⟨4 * i.val + 3, by omega⟩
  let c0 := fun i : Fin 2 => (a0 i - a2 i) / 6
  let c1 := fun i : Fin 2 => (a3 i - a1 i) / 6
  let cs := fun i : Fin 2 => (a1 i + a2 i) / 12
  let cd := fun i : Fin 2 => (a2 i - a1 i) / 12
  obtain ⟨b00, h00⟩ := exists_whitney_parameter_with_centered_cubic_jet
    L0 x (basisVector 0)
  obtain ⟨b01, h01⟩ := exists_whitney_parameter_with_centered_cubic_jet
    L1 x (basisVector 0)
  obtain ⟨b02, h02⟩ := exists_whitney_parameter_with_centered_cubic_jet
    LS x (basisVector 0)
  obtain ⟨b03, h03⟩ := exists_whitney_parameter_with_centered_cubic_jet
    LD x (basisVector 0)
  obtain ⟨b10, h10⟩ := exists_whitney_parameter_with_centered_cubic_jet
    L0 x (basisVector 1)
  obtain ⟨b11, h11⟩ := exists_whitney_parameter_with_centered_cubic_jet
    L1 x (basisVector 1)
  obtain ⟨b12, h12⟩ := exists_whitney_parameter_with_centered_cubic_jet
    LS x (basisVector 1)
  obtain ⟨b13, h13⟩ := exists_whitney_parameter_with_centered_cubic_jet
    LD x (basisVector 1)
  let b := c0 0 • b00 + c1 0 • b01 + cs 0 • b02 + cd 0 • b03 +
    c0 1 • b10 + c1 1 • b11 + cs 1 • b12 + cd 1 • b13
  refine ⟨b, ?_, ?_, ?_⟩
  · simp only [b, fderiv_whitneyPerturbation_add_at,
      fderiv_whitneyPerturbation_smul_at,
      h00.1, h01.1, h02.1, h03.1, h10.1, h11.1, h12.1, h13.1]
    module
  · intro i j k
    simp only [b, fderiv_whitneyPerturbation_add_second,
      fderiv_whitneyPerturbation_smul_second,
      h00.2.1 i j k, h01.2.1 i j k, h02.2.1 i j k, h03.2.1 i j k,
      h10.2.1 i j k, h11.2.1 i j k, h12.2.1 i j k, h13.2.1 i j k]
    simp
  · intro i j k l
    simp only [b, fderiv_whitneyPerturbation_add_third,
      fderiv_whitneyPerturbation_smul_third,
      h00.2.2 i j k l, h01.2.2 i j k l, h02.2.2 i j k l, h03.2.2 i j k l,
      h10.2.2 i j k l, h11.2.2 i j k l, h12.2.2 i j k l, h13.2.2 i j k l]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [whitneyThirdJetIndex, L0, L1, LS, LD, a0, a1, a2, a3,
        c0, c1, cs, cd, basisVector, EuclideanSpace.proj] <;> ring

/-- The part of the Jacobian Hessian variation contributed by a third jet. -/
def whitneyThirdJetToJacobianHessian (M : E2 →L[ℝ] E2)
    (z : Fin 8 → ℝ) : Fin 3 → ℝ := fun k =>
  if k.val = 0 then
    M (basisVector 1) 1 * z 0 + M (basisVector 0) 0 * z 5 -
      M (basisVector 0) 1 * z 1 - M (basisVector 1) 0 * z 4
  else if k.val = 1 then
    M (basisVector 1) 1 * z 1 + M (basisVector 0) 0 * z 6 -
      M (basisVector 0) 1 * z 2 - M (basisVector 1) 0 * z 5
  else
    M (basisVector 1) 1 * z 2 + M (basisVector 0) 0 * z 7 -
      M (basisVector 0) 1 * z 3 - M (basisVector 1) 0 * z 6

/-- At a nonzero first jet, cubic variations prescribe the three symmetric
coordinates of the Hessian of the Jacobian. -/
theorem surjective_whitneyThirdJetToJacobianHessian
    (M : E2 →L[ℝ] E2) (hM : M ≠ 0) :
    Function.Surjective (whitneyThirdJetToJacobianHessian M) := by
  let m00 := M (basisVector 0) 0
  let m01 := M (basisVector 1) 0
  let m10 := M (basisVector 0) 1
  let m11 := M (basisVector 1) 1
  intro y
  by_cases h11 : m11 ≠ 0
  · let z : Fin 8 → ℝ := fun j =>
      if j.val = 0 then (y 0 + m10 * ((y 1 + m10 * (y 2 / m11)) / m11)) / m11 else
      if j.val = 1 then (y 1 + m10 * (y 2 / m11)) / m11 else
      if j.val = 2 then y 2 / m11 else 0
    have h0 : m11 * ((y 0 + m10 * ((y 1 + m10 * (y 2 / m11)) / m11)) / m11) -
        m10 * ((y 1 + m10 * (y 2 / m11)) / m11) = y 0 := by
      field_simp [h11]
      ring
    have h1 : m11 * ((y 1 + m10 * (y 2 / m11)) / m11) -
        m10 * (y 2 / m11) = y 1 := by
      field_simp [h11]
      ring
    have h2 : m11 * (y 2 / m11) = y 2 := mul_div_cancel₀ (y 2) h11
    refine ⟨z, ?_⟩
    funext k
    fin_cases k
    · simpa [whitneyThirdJetToJacobianHessian, z, m00, m01, m10, m11] using h0
    · simpa [whitneyThirdJetToJacobianHessian, z, m00, m01, m10, m11] using h1
    · simpa [whitneyThirdJetToJacobianHessian, z, m00, m01, m10, m11] using h2
  · have hm11 : m11 = 0 := not_ne_iff.mp h11
    by_cases h00 : m00 ≠ 0
    · let z : Fin 8 → ℝ := fun j =>
        if j.val = 5 then y 0 / m00 else
        if j.val = 6 then (y 1 + m01 * (y 0 / m00)) / m00 else
        if j.val = 7 then
          (y 2 + m01 * ((y 1 + m01 * (y 0 / m00)) / m00)) / m00 else 0
      have h0 : m00 * (y 0 / m00) = y 0 := mul_div_cancel₀ (y 0) h00
      have h1 : m00 * ((y 1 + m01 * (y 0 / m00)) / m00) -
          m01 * (y 0 / m00) = y 1 := by
        field_simp [h00]
        ring
      have h2 : m00 * ((y 2 + m01 * ((y 1 + m01 * (y 0 / m00)) / m00)) / m00) -
          m01 * ((y 1 + m01 * (y 0 / m00)) / m00) = y 2 := by
        field_simp [h00]
        ring
      refine ⟨z, ?_⟩
      funext k
      fin_cases k
      · simpa [whitneyThirdJetToJacobianHessian, z, m00, m01, m10, m11] using h0
      · simpa [whitneyThirdJetToJacobianHessian, z, m00, m01, m10, m11] using h1
      · simpa [whitneyThirdJetToJacobianHessian, z, m00, m01, m10, m11] using h2
    · have hm00 : m00 = 0 := not_ne_iff.mp h00
      by_cases h10 : m10 ≠ 0
      · let z : Fin 8 → ℝ := fun j =>
          if j.val = 1 then -y 0 / m10 else
          if j.val = 2 then -y 1 / m10 else
          if j.val = 3 then -y 2 / m10 else 0
        have h0 : -m10 * (-y 0 / m10) = y 0 := by
          calc -m10 * (-y 0 / m10) = m10 * (y 0 / m10) := by ring
            _ = y 0 := mul_div_cancel₀ _ h10
        have h1 : -m10 * (-y 1 / m10) = y 1 := by
          calc -m10 * (-y 1 / m10) = m10 * (y 1 / m10) := by ring
            _ = y 1 := mul_div_cancel₀ _ h10
        have h2 : -m10 * (-y 2 / m10) = y 2 := by
          calc -m10 * (-y 2 / m10) = m10 * (y 2 / m10) := by ring
            _ = y 2 := mul_div_cancel₀ _ h10
        refine ⟨z, ?_⟩
        funext k
        fin_cases k
        · simp only [whitneyThirdJetToJacobianHessian, z, m00, m01, m10,
            m11, hm00, hm11]
          simpa using h0
        · simp only [whitneyThirdJetToJacobianHessian, z, m00, m01, m10,
            m11, hm00, hm11]
          simpa using h1
        · simp only [whitneyThirdJetToJacobianHessian, z, m00, m01, m10,
            m11, hm00, hm11]
          simpa using h2
      · have hm10 : m10 = 0 := not_ne_iff.mp h10
        have h01 : m01 ≠ 0 := by
          intro hm01
          have hMzero : M = 0 := by
            apply ContinuousLinearMap.ext
            intro v
            ext q
            rw [plane_vector_expansion v]
            fin_cases q <;> simp [m00, m01, m10, m11, hm00, hm10,
              hm11, hm01, map_add, map_smul]
          exact hM hMzero
        let z : Fin 8 → ℝ := fun j =>
          if j.val = 4 then -y 0 / m01 else
          if j.val = 5 then -y 1 / m01 else
          if j.val = 6 then -y 2 / m01 else 0
        have h0 : -m01 * (-y 0 / m01) = y 0 := by
          calc -m01 * (-y 0 / m01) = m01 * (y 0 / m01) := by ring
            _ = y 0 := mul_div_cancel₀ _ h01
        have h1 : -m01 * (-y 1 / m01) = y 1 := by
          calc -m01 * (-y 1 / m01) = m01 * (y 1 / m01) := by ring
            _ = y 1 := mul_div_cancel₀ _ h01
        have h2 : -m01 * (-y 2 / m01) = y 2 := by
          calc -m01 * (-y 2 / m01) = m01 * (y 2 / m01) := by ring
            _ = y 2 := mul_div_cancel₀ _ h01
        refine ⟨z, ?_⟩
        funext k
        fin_cases k
        · simp only [whitneyThirdJetToJacobianHessian, z, m00, m01, m10,
            m11, hm00, hm10, hm11]
          simpa using h0
        · simp only [whitneyThirdJetToJacobianHessian, z, m00, m01, m10,
            m11, hm00, hm10, hm11]
          simpa using h1
        · simp only [whitneyThirdJetToJacobianHessian, z, m00, m01, m10,
            m11, hm00, hm10, hm11]
          simpa using h2

/-- Change in `Δᵢ` caused by a change in the symmetric Hessian of `J`, with
the first jet and the gradient of `J` fixed. -/
def whitneyDeltaHessianVariation (r0 r1 g0 g1 : ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  g1 * r1 * z 0 - (g0 * r1 + g1 * r0) * z 1 + g0 * r0 * z 2

/-- If the selected row of the first jet and the gradient of `J` are both
nonzero, the cubic contribution to `Δᵢ` can be prescribed arbitrarily. -/
theorem surjective_whitneyDeltaHessianVariation
    (r0 r1 g0 g1 : ℝ) (hr : r0 ≠ 0 ∨ r1 ≠ 0)
    (hg : g0 ≠ 0 ∨ g1 ≠ 0) :
    Function.Surjective (whitneyDeltaHessianVariation r0 r1 g0 g1) := by
  intro y
  by_cases hg0 : g0 ≠ 0
  · by_cases hr0 : r0 ≠ 0
    · let c := g0 * r0
      have hc : c ≠ 0 := mul_ne_zero hg0 hr0
      let z : Fin 3 → ℝ := fun k => if k.val = 2 then y / c else 0
      refine ⟨z, ?_⟩
      simp [whitneyDeltaHessianVariation, z, c]
      field_simp [hg0, hr0]
    · have hr0' : r0 = 0 := not_ne_iff.mp hr0
      have hr1 : r1 ≠ 0 := by
        rcases hr with h | h
        · exact (h hr0').elim
        · exact h
      let c := -(g0 * r1)
      have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hg0 hr1)
      let z : Fin 3 → ℝ := fun k => if k.val = 1 then y / c else 0
      refine ⟨z, ?_⟩
      simp [whitneyDeltaHessianVariation, z, c, hr0']
      field_simp [hg0, hr1]
  · have hg0' : g0 = 0 := not_ne_iff.mp hg0
    have hg1 : g1 ≠ 0 := by
      rcases hg with h | h
      · exact (hg0 h).elim
      · exact h
    by_cases hr1 : r1 ≠ 0
    · let c := g1 * r1
      have hc : c ≠ 0 := mul_ne_zero hg1 hr1
      let z : Fin 3 → ℝ := fun k => if k.val = 0 then y / c else 0
      refine ⟨z, ?_⟩
      simp [whitneyDeltaHessianVariation, z, c, hg0']
      field_simp [hg1, hr1]
    · have hr1' : r1 = 0 := not_ne_iff.mp hr1
      have hr0 : r0 ≠ 0 := by
        rcases hr with h | h
        · exact h
        · exact (hr1 h).elim
      let c := -(g1 * r0)
      have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hg1 hr0)
      let z : Fin 3 → ℝ := fun k => if k.val = 1 then y / c else 0
      refine ⟨z, ?_⟩
      simp [whitneyDeltaHessianVariation, z, c, hg0', hr1']
      field_simp [hg1, hr0]

/-- Direct action of an arbitrary symmetric third jet on the cusp determinant.
The third-jet coordinates first determine `D²J`, then the fixed first jet and
`∇J` evaluate the variation of `Δᵢ`. -/
def whitneyThirdJetToDeltaVariation (M : E2 →L[ℝ] E2) (i : Fin 2)
    (g : Fin 2 → ℝ) (z : Fin 8 → ℝ) : ℝ :=
  whitneyDeltaHessianVariation
    (M (basisVector 0) i) (M (basisVector 1) i) (g 0) (g 1)
    (whitneyThirdJetToJacobianHessian M z)

/-- Cubic perturbations can vary `Δᵢ` arbitrarily while their lower spatial
jets vanish, provided the selected row of `M` and `∇J` are nonzero. -/
theorem surjective_whitneyThirdJetToDeltaVariation
    (M : E2 →L[ℝ] E2) (i : Fin 2) (g : Fin 2 → ℝ)
    (hr : M (basisVector 0) i ≠ 0 ∨ M (basisVector 1) i ≠ 0)
    (hg : g 0 ≠ 0 ∨ g 1 ≠ 0) :
    Function.Surjective (whitneyThirdJetToDeltaVariation M i g) := by
  have hM : M ≠ 0 := by
    intro hzero
    have hrow0 : M (basisVector 0) i = 0 := by rw [hzero]; simp
    have hrow1 : M (basisVector 1) i = 0 := by rw [hzero]; simp
    rcases hr with h | h
    · exact h hrow0
    · exact h hrow1
  intro y
  obtain ⟨w, hw⟩ := surjective_whitneyDeltaHessianVariation
    (M (basisVector 0) i) (M (basisVector 1) i) (g 0) (g 1) hr hg y
  obtain ⟨z, hz⟩ := surjective_whitneyThirdJetToJacobianHessian M hM w
  refine ⟨z, ?_⟩
  simp [whitneyThirdJetToDeltaVariation, hz, hw]

/-- The derivative of `ψᵢ` under a centered cubic is obtained by applying
the corresponding Jacobian-Hessian variation to the row of the first jet. -/
theorem whitneyDPsiThirdVariation_eq_hessian_coordinates
    (g : E2 → E2) (b : WhitneyParameter) (x : E2) (i : Fin 2)
    (z : Fin 8 → ℝ)
    (hthird : ∀ p q r s : Fin 2,
      whitneyJetT (whitneyPerturbation b) x p q r s =
        z (whitneyThirdJetIndex p q r s)) :
    ∀ l : Fin 2,
      whitneyDPsiThirdVariation g b x i l =
        -whitneyJetM g x i 1 *
            whitneyThirdJetToJacobianHessian (fderiv ℝ g x) z
              ⟨if l.val = 0 then 0 else 1, by split <;> omega⟩ +
          whitneyJetM g x i 0 *
            whitneyThirdJetToJacobianHessian (fderiv ℝ g x) z
              ⟨if l.val = 0 then 1 else 2, by split <;> omega⟩ := by
  intro l
  fin_cases i <;> fin_cases l <;>
    simp [whitneyDPsiThirdVariation, whitneyThirdJetToJacobianHessian,
      whitneyThirdJetIndex, whitneyJetM, hthird, basisVector,
      EuclideanSpace.proj] <;> ring

/-- Cubic variation of `Δᵢ` is the algebraic determinant variation applied to
the Hessian coordinates supplied by the third jet. -/
theorem whitneyBad3CubicVariation_eq_thirdJetToDeltaVariation
    (g : E2 → E2) (b : WhitneyParameter) (x : E2) (i : Fin 2)
    (z : Fin 8 → ℝ)
    (hthird : ∀ p q r s : Fin 2,
      whitneyJetT (whitneyPerturbation b) x p q r s =
        z (whitneyThirdJetIndex p q r s)) :
    whitneyBad3CubicVariation g b x i 2 =
      whitneyThirdJetToDeltaVariation (fderiv ℝ g x) i
        (whitneyJetJderiv g x) z := by
  let H := whitneyThirdJetToJacobianHessian (fderiv ℝ g x) z
  have hd0 := whitneyDPsiThirdVariation_eq_hessian_coordinates g b x i z hthird 0
  have hd1 := whitneyDPsiThirdVariation_eq_hessian_coordinates g b x i z hthird 1
  simp at hd0 hd1
  change whitneyJetJderiv g x 0 * whitneyDPsiThirdVariation g b x i 1 -
      whitneyJetJderiv g x 1 * whitneyDPsiThirdVariation g b x i 0 =
    whitneyDeltaHessianVariation
      (fderiv ℝ g x (basisVector 0) i) (fderiv ℝ g x (basisVector 1) i)
      (whitneyJetJderiv g x 0) (whitneyJetJderiv g x 1) H
  rw [hd0, hd1]
  simp [H, whitneyThirdJetToJacobianHessian, whitneyDeltaHessianVariation,
    whitneyJetM]
  ring

/-- Centered cubic perturbations prescribe any scalar variation of the last
coordinate of `Bad3`, without varying its first two coordinates. -/
theorem exists_whitney_cubic_direction_for_bad3_last_coordinate
    (g : E2 → E2) (x : E2) (i : Fin 2)
    (hrow : fderiv ℝ g x (basisVector 0) i ≠ 0 ∨
      fderiv ℝ g x (basisVector 1) i ≠ 0)
    (hgrad : whitneyJetJderiv g x 0 ≠ 0 ∨ whitneyJetJderiv g x 1 ≠ 0)
    (y : ℝ) :
    ∃ b : WhitneyParameter,
      (∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0) ∧
      (∀ p q r : Fin 2, whitneyJetS (whitneyPerturbation b) x p q r = 0) ∧
      whitneyBad3CubicVariation g b x i 2 = y := by
  let M : E2 →L[ℝ] E2 := fderiv ℝ g x
  let gv : Fin 2 → ℝ := whitneyJetJderiv g x
  have hthirdsurj := surjective_whitneyThirdJetToDeltaVariation M i gv hrow hgrad
  obtain ⟨z, hz⟩ := hthirdsurj y
  obtain ⟨b, hbM, hbS, hbT⟩ :=
    exists_whitney_parameter_with_prescribed_third_jet z x
  have hM : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0 := by
    intro p q
    have hz' := congrArg (fun L : E2 →L[ℝ] E2 => L (basisVector q) p) hbM
    simpa [whitneyJetM] using hz'
  have hS : ∀ p q r : Fin 2,
      whitneyJetS (whitneyPerturbation b) x p q r = 0 := by
    intro p q r
    simpa [whitneyJetS, whitneyJetM] using hbS p q r
  have hactual := whitneyBad3CubicVariation_eq_thirdJetToDeltaVariation
    g b x i z hbT
  refine ⟨b, hM, hS, ?_⟩
  simpa [M, gv] using hactual.trans hz

/-- Cubic parameter directions make the last coordinate of the `Bad3`
parameter differential onto, and leave its first two coordinates zero. -/
theorem surjective_fderiv_whitneyBad3_parameter_last_coordinate
    {h : E2 → E2} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2)
    (a : WhitneyParameter) (i : Fin 2)
    (hrow : whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 0 ≠ 0 ∨
      whitneyJetM (fun y => h y + whitneyPerturbation a y) x i 1 ≠ 0)
    (hgrad : whitneyJetJderiv (fun y => h y + whitneyPerturbation a y) x 0 ≠ 0 ∨
      whitneyJetJderiv (fun y => h y + whitneyPerturbation a y) x 1 ≠ 0) :
    Function.Surjective (fun b : WhitneyParameter =>
      fderiv ℝ (fun p => whitneyBad3Map h i (x, p)) a b 2) := by
  let g : E2 → E2 := fun y => h y + whitneyPerturbation a y
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hh.add (contDiff_whitneyPerturbation a)
  intro y
  obtain ⟨b, hM, hS, hb⟩ :=
    exists_whitney_cubic_direction_for_bad3_last_coordinate g x i hrow hgrad y
  have hder := fderiv_whitneyBad3Map_parameter_direction_cubic hh x a b i hM hS
  refine ⟨b, ?_⟩
  exact (congrArg (fun v : Fin 3 → ℝ => v 2) hder).trans hb

/-- Arbitrary six symmetric second-jet coordinates are realized by a
quadratic parameter direction. The three forms `x₀`, `x₁`, and `x₀+x₁`
span the symmetric quadratic forms in two variables. -/
theorem exists_whitney_parameter_with_prescribed_hessian
    (z : Fin 6 → ℝ) (x : E2) :
    ∃ b : WhitneyParameter, fderiv ℝ (whitneyPerturbation b) x = 0 ∧
      ∀ i j k : Fin 2,
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b) y (basisVector j) i) x
        (basisVector k) =
        z ⟨3 * i.val + (if j.val = k.val then 2 * j.val else 1), by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num⟩ := by
  let L0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let LS : E2 →L[ℝ] ℝ := L0 + L1
  let a00 := ((z 0 - z 1) / 2) • basisVector 0
  let a01 := (z 1 / 2) • basisVector 0
  let a11 := ((z 2 - z 1) / 2) • basisVector 0
  let a10 := ((z 3 - z 4) / 2) • basisVector 1
  let a11' := (z 4 / 2) • basisVector 1
  let a12 := ((z 5 - z 4) / 2) • basisVector 1
  obtain ⟨b00, hb00⟩ :=
    exists_whitney_parameter_with_quadratic_hessian L0 x a00
  obtain ⟨b01, hb01⟩ :=
    exists_whitney_parameter_with_quadratic_hessian LS x a01
  obtain ⟨b02, hb02⟩ :=
    exists_whitney_parameter_with_quadratic_hessian L1 x a11
  obtain ⟨b10, hb10⟩ :=
    exists_whitney_parameter_with_quadratic_hessian L0 x a10
  obtain ⟨b11, hb11⟩ :=
    exists_whitney_parameter_with_quadratic_hessian LS x a11'
  obtain ⟨b12, hb12⟩ :=
    exists_whitney_parameter_with_quadratic_hessian L1 x a12
  let b := b00 + b01 + b02 + b10 + b11 + b12
  have hfirst : fderiv ℝ (whitneyPerturbation b) x = 0 := by
    simp only [b, fderiv_whitneyPerturbation_add_at,
      hb00.1, hb01.1, hb02.1, hb10.1, hb11.1, hb12.1]
    simp
  refine ⟨b, hfirst, ?_⟩
  intro i j k
  have hsum : fderiv ℝ (fun y : E2 =>
      fderiv ℝ (whitneyPerturbation b) y (basisVector j) i) x
        (basisVector k) =
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b00) y (basisVector j) i) x (basisVector k) +
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b01) y (basisVector j) i) x (basisVector k) +
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b02) y (basisVector j) i) x (basisVector k) +
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b10) y (basisVector j) i) x (basisVector k) +
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b11) y (basisVector j) i) x (basisVector k) +
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b12) y (basisVector j) i) x (basisVector k) := by
    simp only [b, fderiv_whitneyPerturbation_add_second]
  rw [hb00.2 i j k, hb01.2 i j k, hb02.2 i j k,
    hb10.2 i j k, hb11.2 i j k, hb12.2 i j k] at hsum
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals rw [hsum]
  all_goals simp [L0, L1, LS, a00, a01, a11, a10, a11', a12,
    basisVector, EuclideanSpace.proj]
  all_goals ring

/-- Algebraic action of the two symmetric Hessians on the Jacobian gradient.
The six coordinates are `H⁰₀₀,H⁰₀₁,H⁰₁₁,H¹₀₀,H¹₀₁,H¹₁₁`. -/
def whitneyHessianToJacobianGradient (M : E2 →L[ℝ] E2)
    (z : Fin 6 → ℝ) : Fin 2 → ℝ := fun k =>
  if hk : k.val = 0 then
    M (basisVector 0) 0 * z 4 + M (basisVector 1) 1 * z 0 -
      M (basisVector 1) 0 * z 3 - M (basisVector 0) 1 * z 1
  else
    M (basisVector 0) 0 * z 5 + M (basisVector 1) 1 * z 1 -
      M (basisVector 1) 0 * z 4 - M (basisVector 0) 1 * z 2

private theorem fderiv_four_product_variation
    (m00 m01 m10 m11 n00 n01 n10 n11 : E2 → ℝ)
    (x v : E2)
    (hm00 : DifferentiableAt ℝ m00 x) (hm01 : DifferentiableAt ℝ m01 x)
    (hm10 : DifferentiableAt ℝ m10 x) (hm11 : DifferentiableAt ℝ m11 x)
    (hn00 : DifferentiableAt ℝ n00 x) (hn01 : DifferentiableAt ℝ n01 x)
    (hn10 : DifferentiableAt ℝ n10 x) (hn11 : DifferentiableAt ℝ n11 x)
    (hzero : n00 x = 0 ∧ n01 x = 0 ∧ n10 x = 0 ∧ n11 x = 0) :
    fderiv ℝ (fun y => m00 y * n11 y + n00 y * m11 y -
      (m01 y * n10 y + n01 y * m10 y)) x v =
      m00 x * fderiv ℝ n11 x v + fderiv ℝ n00 x v * m11 x -
        (m01 x * fderiv ℝ n10 x v + fderiv ℝ n01 x v * m10 x) := by
  change fderiv ℝ (((m00 * n11) + (n00 * m11)) -
    ((m01 * n10) + (n01 * m10))) x v = _
  have hp0 : fderiv ℝ (m00 * n11) x =
      m00 x • fderiv ℝ n11 x + n11 x • fderiv ℝ m00 x :=
    fderiv_fun_mul hm00 hn11
  have hp1 : fderiv ℝ (n00 * m11) x =
      n00 x • fderiv ℝ m11 x + m11 x • fderiv ℝ n00 x :=
    fderiv_fun_mul hn00 hm11
  have hp2 : fderiv ℝ (m01 * n10) x =
      m01 x • fderiv ℝ n10 x + n10 x • fderiv ℝ m01 x :=
    fderiv_fun_mul hm01 hn10
  have hp3 : fderiv ℝ (n01 * m10) x =
      n01 x • fderiv ℝ m10 x + m10 x • fderiv ℝ n01 x :=
    fderiv_fun_mul hn01 hm10
  rw [fderiv_sub ((hm00.mul hn11).add (hn00.mul hm11))
    ((hm01.mul hn10).add (hn01.mul hm10)),
    fderiv_add (hm00.mul hn11) (hn00.mul hm11),
    fderiv_add (hm01.mul hn10) (hn01.mul hm10),
    hp0, hp1, hp2, hp3]
  simp [smul_eq_mul, hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2]
  <;> ring

/-- Translating the scalar product rule to the actual Jacobian coordinates
identifies the Hessian action with `whitneyHessianToJacobianGradient`. -/
theorem fderiv_whitneyDeterminantLinearVariation_hessian
    {h : E2 → E2} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (a b : WhitneyParameter) (x : E2)
    (hzero : fderiv ℝ (whitneyPerturbation b) x = 0)
    (z : Fin 6 → ℝ)
    (hz : ∀ i j k : Fin 2,
      fderiv ℝ (fun y : E2 =>
        fderiv ℝ (whitneyPerturbation b) y (basisVector j) i) x
          (basisVector k) =
        z ⟨3 * i.val + (if j.val = k.val then 2 * j.val else 1), by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num⟩) :
    ∀ k : Fin 2,
      fderiv ℝ (whitneyDeterminantLinearVariation h a b) x (basisVector k) =
        whitneyHessianToJacobianGradient
          (fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x) z k := by
  let m00 : E2 → ℝ := fun y => whitneyBad1Map h (y, a) 0
  let m01 : E2 → ℝ := fun y => whitneyBad1Map h (y, a) 1
  let m10 : E2 → ℝ := fun y => whitneyBad1Map h (y, a) 2
  let m11 : E2 → ℝ := fun y => whitneyBad1Map h (y, a) 3
  let n00 : E2 → ℝ := fun y => fderiv ℝ (whitneyPerturbation b) y (basisVector 0) 0
  let n01 : E2 → ℝ := fun y => fderiv ℝ (whitneyPerturbation b) y (basisVector 1) 0
  let n10 : E2 → ℝ := fun y => fderiv ℝ (whitneyPerturbation b) y (basisVector 0) 1
  let n11 : E2 → ℝ := fun y => fderiv ℝ (whitneyPerturbation b) y (basisVector 1) 1
  let M : E2 →L[ℝ] E2 := fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x
  have hmc : ContDiff ℝ (⊤ : ℕ∞) (fun y : E2 => whitneyBad1Map h (y, a)) :=
    (contDiff_whitneyBad1Map hh).comp (contDiff_id.prodMk contDiff_const)
  have hmi00C : ContDiff ℝ 1 m00 := by
    simpa [m00] using (contDiff_pi.mp hmc 0).of_le (by exact_mod_cast le_top)
  have hmi01C : ContDiff ℝ 1 m01 := by
    simpa [m01] using (contDiff_pi.mp hmc 1).of_le (by exact_mod_cast le_top)
  have hmi10C : ContDiff ℝ 1 m10 := by
    simpa [m10] using (contDiff_pi.mp hmc 2).of_le (by exact_mod_cast le_top)
  have hmi11C : ContDiff ℝ 1 m11 := by
    simpa [m11] using (contDiff_pi.mp hmc 3).of_le (by exact_mod_cast le_top)
  have hmi00 : DifferentiableAt ℝ m00 x :=
    (hmi00C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hmi01 : DifferentiableAt ℝ m01 x :=
    (hmi01C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hmi10 : DifferentiableAt ℝ m10 x :=
    (hmi10C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hmi11 : DifferentiableAt ℝ m11 x :=
    (hmi11C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hni00C : ContDiff ℝ 1 n00 := by
    simpa [n00] using (contDiff_whitneyDirectionDerivativeEntry b 0 0).of_le
      (by exact_mod_cast le_top)
  have hni01C : ContDiff ℝ 1 n01 := by
    simpa [n01] using (contDiff_whitneyDirectionDerivativeEntry b 0 1).of_le
      (by exact_mod_cast le_top)
  have hni10C : ContDiff ℝ 1 n10 := by
    simpa [n10] using (contDiff_whitneyDirectionDerivativeEntry b 1 0).of_le
      (by exact_mod_cast le_top)
  have hni11C : ContDiff ℝ 1 n11 := by
    simpa [n11] using (contDiff_whitneyDirectionDerivativeEntry b 1 1).of_le
      (by exact_mod_cast le_top)
  have hni00 : DifferentiableAt ℝ n00 x :=
    (hni00C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hni01 : DifferentiableAt ℝ n01 x :=
    (hni01C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hni10 : DifferentiableAt ℝ n10 x :=
    (hni10C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hni11 : DifferentiableAt ℝ n11 x :=
    (hni11C.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hzero' : n00 x = 0 ∧ n01 x = 0 ∧ n10 x = 0 ∧ n11 x = 0 := by
    simp [n00, n01, n10, n11, hzero]
  have hcoord : ∀ k : Fin 2,
      fderiv ℝ (fun y => m00 y * n11 y + n00 y * m11 y -
        (m01 y * n10 y + n01 y * m10 y)) x (basisVector k) =
      m00 x * fderiv ℝ n11 x (basisVector k) +
        fderiv ℝ n00 x (basisVector k) * m11 x -
          (m01 x * fderiv ℝ n10 x (basisVector k) +
            fderiv ℝ n01 x (basisVector k) * m10 x) := by
    intro k
    exact fderiv_four_product_variation m00 m01 m10 m11
      n00 n01 n10 n11 x (basisVector k)
      hmi00 hmi01 hmi10 hmi11 hni00 hni01 hni10 hni11 hzero'
  have hvariation : whitneyDeterminantLinearVariation h a b =
      fun y => m00 y * n11 y + n00 y * m11 y -
        (m01 y * n10 y + n01 y * m10 y) := by
    funext y
    simp [m00, m01, m10, m11, n00, n01, n10, n11,
      whitneyDeterminantLinearVariation, whitneyMatrixCoordinate]
  have hM00 : m00 x = M (basisVector 0) 0 := by
    simpa [m00, M] using whitneyBad1Map_row_entry hh a x 0 0
  have hM01 : m01 x = M (basisVector 1) 0 := by
    simpa [m01, M] using whitneyBad1Map_row_entry hh a x 0 1
  have hM10 : m10 x = M (basisVector 0) 1 := by
    simpa [m10, M] using whitneyBad1Map_row_entry hh a x 1 0
  have hM11 : m11 x = M (basisVector 1) 1 := by
    simpa [m11, M] using whitneyBad1Map_row_entry hh a x 1 1
  have hH00 := hz 0 0 0
  have hH01 := hz 0 0 1
  have hH10 := hz 0 1 0
  have hH11 := hz 0 1 1
  have hH20 := hz 1 0 0
  have hH21 := hz 1 0 1
  have hH30 := hz 1 1 0
  have hH31 := hz 1 1 1
  intro k
  have hcoord' : fderiv ℝ (whitneyDeterminantLinearVariation h a b) x
      (basisVector k) =
      m00 x * fderiv ℝ n11 x (basisVector k) +
      fderiv ℝ n00 x (basisVector k) * m11 x -
        (m01 x * fderiv ℝ n10 x (basisVector k) +
          fderiv ℝ n01 x (basisVector k) * m10 x) := by
    rw [hvariation]
    exact hcoord k
  fin_cases k
  · simp [whitneyHessianToJacobianGradient, M, hM00, hM01, hM10, hM11,
      n00, n01, n10, n11, whitneyMatrixCoordinate, hH00, hH10, hH20, hH30] at hcoord' ⊢
    linear_combination hcoord'
  · simp [whitneyHessianToJacobianGradient, M, hM00, hM01, hM10, hM11,
      n00, n01, n10, n11, whitneyMatrixCoordinate, hH01, hH11, hH21, hH31] at hcoord' ⊢
    linear_combination hcoord'

/-- Any nonzero first jet lets symmetric second-jet variations prescribe the
two components of the Jacobian gradient independently. -/
theorem surjective_whitneyHessianToJacobianGradient
    (M : E2 →L[ℝ] E2) (hM : M ≠ 0) :
    Function.Surjective (whitneyHessianToJacobianGradient M) := by
  let a := M (basisVector 0) 0
  let b := M (basisVector 1) 0
  let c := M (basisVector 0) 1
  let d := M (basisVector 1) 1
  intro y
  by_cases ha : a ≠ 0
  · let z : Fin 6 → ℝ := ![0, 0, 0, 0, y 0 / a, (y 1 + b * (y 0 / a)) / a]
    have h0 : a * (y 0 / a) = y 0 := mul_div_cancel₀ (y 0) ha
    have h1 : a * ((y 1 + b * (y 0 / a)) / a) - b * (y 0 / a) = y 1 := by
      field_simp [ha]
      ring
    refine ⟨z, ?_⟩
    funext k
    fin_cases k
    · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d] using h0
    · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d] using h1
  · have ha' : a = 0 := not_ne_iff.mp ha
    by_cases hc : c ≠ 0
    · let z : Fin 6 → ℝ := ![0, -y 0 / c, (-(d * (y 0 / c)) - y 1) / c, 0, 0, 0]
      have h0 : -c * (-y 0 / c) = y 0 := by
        calc
          -c * (-y 0 / c) = c * (y 0 / c) := by ring
          _ = y 0 := mul_div_cancel₀ (y 0) hc
      have h1 : d * (-y 0 / c) - c * ((-(d * (y 0 / c)) - y 1) / c) = y 1 := by
        field_simp [hc]
        ring
      refine ⟨z, ?_⟩
      funext k
      fin_cases k
      · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d, ha'] using h0
      · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d, ha'] using h1
    · have hc' : c = 0 := not_ne_iff.mp hc
      by_cases hb : b ≠ 0
      · let z : Fin 6 → ℝ := ![0, 0, 0, -y 0 / b, -y 1 / b, 0]
        have h0 : -b * (-y 0 / b) = y 0 := by
          calc
            -b * (-y 0 / b) = b * (y 0 / b) := by ring
            _ = y 0 := mul_div_cancel₀ (y 0) hb
        have h1 : -b * (-y 1 / b) = y 1 := by
          calc
            -b * (-y 1 / b) = b * (y 1 / b) := by ring
            _ = y 1 := mul_div_cancel₀ (y 1) hb
        refine ⟨z, ?_⟩
        funext k
        fin_cases k
        · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d, ha', hc'] using h0
        · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d, ha', hc'] using h1
      · have hb' : b = 0 := not_ne_iff.mp hb
        have hd : d ≠ 0 := by
          intro hd
          have hzero : M = 0 := by
            apply ContinuousLinearMap.ext
            intro v
            ext i
            rw [plane_vector_expansion v]
            fin_cases i <;> simp [a, b, c, d, ha', hb', hc', hd, map_add, map_smul]
          exact hM hzero |>.elim
        let z : Fin 6 → ℝ := ![y 0 / d, y 1 / d, 0, 0, 0, 0]
        have h0 : d * (y 0 / d) = y 0 := mul_div_cancel₀ (y 0) hd
        have h1 : d * (y 1 / d) = y 1 := mul_div_cancel₀ (y 1) hd
        refine ⟨z, ?_⟩
        funext k
        fin_cases k
        · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d, ha', hb', hc'] using h0
        · simpa [whitneyHessianToJacobianGradient, z, a, b, c, d, ha', hb', hc'] using h1

/-- The quadratic jet variables span the differential of `ψᵢ` whenever the
selected row of the first jet is nonzero. -/
theorem exists_whitney_quadratic_direction_for_bad3_psi
    (g : E2 → E2) (x : E2) (i : Fin 2)
    (hrow : whitneyJetM g x i 0 ≠ 0 ∨ whitneyJetM g x i 1 ≠ 0)
    (y : ℝ) :
    ∃ b : WhitneyParameter,
      (∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0) ∧
      (-whitneyJetM g x i 1 *
          whitneyQuadraticJacobianGradientVariation g b x 0 +
        whitneyJetM g x i 0 *
          whitneyQuadraticJacobianGradientVariation g b x 1) = y := by
  let M : E2 →L[ℝ] E2 := fderiv ℝ g x
  have hM : M ≠ 0 := by
    intro hzero
    have hrow0 : whitneyJetM g x i 0 = 0 := by
      simpa [whitneyJetM, M] using congrArg (fun L : E2 →L[ℝ] E2 => L (basisVector 0) i) hzero
    have hrow1 : whitneyJetM g x i 1 = 0 := by
      simpa [whitneyJetM, M] using congrArg (fun L : E2 →L[ℝ] E2 => L (basisVector 1) i) hzero
    rcases hrow with h | h
    · exact h hrow0
    · exact h hrow1
  let r : Fin 2 → ℝ := fun k =>
    if h : whitneyJetM g x i 1 ≠ 0 then
      if k.val = 0 then -y / whitneyJetM g x i 1 else 0
    else if k.val = 1 then y / whitneyJetM g x i 0 else 0
  have hr : -whitneyJetM g x i 1 * r 0 + whitneyJetM g x i 0 * r 1 = y := by
    by_cases h1 : whitneyJetM g x i 1 ≠ 0
    · simp [r, h1]
      field_simp [h1]
    · have h0 : whitneyJetM g x i 0 ≠ 0 := by
        rcases hrow with h | h
        · exact h
        · exact (h1 h).elim
      simp [r, h1, h0]
      field_simp [h0]
  have hsurj := surjective_whitneyHessianToJacobianGradient M hM
  obtain ⟨z, hz⟩ := hsurj r
  obtain ⟨b, hbM, hbS⟩ := exists_whitney_parameter_with_prescribed_hessian z x
  have hM' : ∀ p q : Fin 2, whitneyJetM (whitneyPerturbation b) x p q = 0 := by
    intro p q
    have h := congrArg (fun L : E2 →L[ℝ] E2 => L (basisVector q) p) hbM
    simpa [whitneyJetM] using h
  have hvar : ∀ k : Fin 2,
      whitneyQuadraticJacobianGradientVariation g b x k =
        whitneyHessianToJacobianGradient M z k := by
    intro k
    fin_cases k
    · have hs00 := hbS 0 0 0
      have hs11 := hbS 1 1 0
      have hs01 := hbS 0 1 0
      have hs10 := hbS 1 0 0
      have hs00' : whitneyJetS (whitneyPerturbation b) x 0 0 0 = z 0 := by
        simpa [whitneyJetS, whitneyJetM] using hs00
      have hs11' : whitneyJetS (whitneyPerturbation b) x 1 1 0 = z 4 := by
        simpa [whitneyJetS, whitneyJetM] using hs11
      have hs01' : whitneyJetS (whitneyPerturbation b) x 0 1 0 = z 1 := by
        simpa [whitneyJetS, whitneyJetM] using hs01
      have hs10' : whitneyJetS (whitneyPerturbation b) x 1 0 0 = z 3 := by
        simpa [whitneyJetS, whitneyJetM] using hs10
      unfold whitneyQuadraticJacobianGradientVariation
        whitneyHessianToJacobianGradient
      simp [id_eq, hs00', hs11', hs01', hs10']
      simp [whitneyJetM, M, basisVector, EuclideanSpace.proj]
      <;> ring
    · have hs00 := hbS 0 0 1
      have hs11 := hbS 1 1 1
      have hs01 := hbS 0 1 1
      have hs10 := hbS 1 0 1
      have hs00' : whitneyJetS (whitneyPerturbation b) x 0 0 1 = z 1 := by
        simpa [whitneyJetS, whitneyJetM] using hs00
      have hs11' : whitneyJetS (whitneyPerturbation b) x 1 1 1 = z 5 := by
        simpa [whitneyJetS, whitneyJetM] using hs11
      have hs01' : whitneyJetS (whitneyPerturbation b) x 0 1 1 = z 2 := by
        simpa [whitneyJetS, whitneyJetM] using hs01
      have hs10' : whitneyJetS (whitneyPerturbation b) x 1 0 1 = z 4 := by
        simpa [whitneyJetS, whitneyJetM] using hs10
      unfold whitneyQuadraticJacobianGradientVariation
        whitneyHessianToJacobianGradient
      simp [id_eq, hs00', hs11', hs01', hs10']
      simp [whitneyJetM, M, basisVector, EuclideanSpace.proj]
      <;> ring
  refine ⟨b, hM', ?_⟩
  rw [hvar 0, hvar 1]
  have h0 := congrFun hz (0 : Fin 2)
  have h1 := congrFun hz (1 : Fin 2)
  rw [h0, h1]
  exact hr



/-- The finite parameter family contains such a centered quadratic
perturbation, and its first spatial differential vanishes at the chosen
center. -/
theorem exists_whitney_quadratic_perturbation_zero_first_jet
    (L : E2 →L[ℝ] ℝ) (x : E2) (α : E2) :
    ∃ b : WhitneyParameter,
      fderiv ℝ (whitneyPerturbation b) x = 0 := by
  obtain ⟨b, hb⟩ := exists_whitneyPerturbation_centered α L.toLinearMap 1 x
  refine ⟨b, ?_⟩
  have hfun : whitneyPerturbation b =
      (fun y : E2 => ((L (y - x)) ^ 2 - (L (-x)) ^ 2) • α) := by
    funext y
    simpa using hb y
  have hder := congrArg (fun f : E2 → E2 => fderiv ℝ f x) hfun
  rw [hder]
  exact fderiv_centered_quadratic_zero L x ((L (-x)) ^ 2) α

/-- A parameter direction whose spatial first jet vanishes at `x` has zero
first variation of the Jacobian value there. -/
theorem whitneyDeterminantLinearVariation_eq_zero_of_fderiv_eq_zero
    (h : E2 → E2) (a b : WhitneyParameter) (x : E2)
    (hb : fderiv ℝ (whitneyPerturbation b) x = 0) :
    whitneyDeterminantLinearVariation h a b x = 0 := by
  simp [whitneyDeterminantLinearVariation, fderiv_whitneyPerturbation_eq_partial,
    hb]

/-- Full parameter surjectivity for the second Whitney condition. Linear
directions prescribe `J`; centered quadratic directions then prescribe
`∇J` while keeping the first-order change of `J` equal to zero. -/
theorem surjective_fderiv_whitneyBad2_parameters {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a : WhitneyParameter)
    (hdom : (x, a) ∈ whitneyBad2Domain h) :
    Function.Surjective
      (fderiv ℝ (fun p : WhitneyParameter => whitneyBad2Map h (x, p)) a) := by
  change whitneyBad1Map h (x, a) ≠ 0 at hdom
  let M : E2 →L[ℝ] E2 :=
    fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x
  have hM : M ≠ 0 := by
    intro hzero
    apply hdom
    funext k
    rw [whitneyBad1Map_eq_fderiv_entry hh a x k]
    change M (basisVector (whitneyMatrixCoordinate k).2)
      (whitneyMatrixCoordinate k).1 = 0
    rw [hzero]
    simp
  let G : WhitneyParameter →L[ℝ] (Fin 3 → ℝ) :=
    fderiv ℝ (fun q : WhitneyParameter => whitneyBad2Map h (x, q)) a
  change Function.Surjective G
  have hdir (b : WhitneyParameter) :
      G b = whitneyBad2LinearVariation h a b x := by
    exact fderiv_whitneyBad2Map_parameter_direction hh x a b
  intro y
  obtain ⟨A, hA⟩ := (surjective_whitneyDeterminantFirstVariation M hM) (y 0)
  obtain ⟨c, hpert⟩ := exists_whitney_parameter_with_linear_perturbation A
  have hc0 : G c 0 = y 0 := by
    rw [hdir c]
    change whitneyDeterminantLinearVariation h a c x = y 0
    rw [whitneyDeterminantLinearVariation_eq_firstVariation hh a c x A hpert]
    exact hA
  let r : Fin 2 → ℝ := fun k => y ⟨k.val + 1, by omega⟩ - G c ⟨k.val + 1, by omega⟩
  obtain ⟨z, hz⟩ := (surjective_whitneyHessianToJacobianGradient M hM) r
  obtain ⟨d, hd0, hd⟩ := exists_whitney_parameter_with_prescribed_hessian z x
  have hgrad := fderiv_whitneyDeterminantLinearVariation_hessian hh a d x hd0 z hd
  have hd0var : G d 0 = 0 := by
    rw [hdir d]
    change whitneyDeterminantLinearVariation h a d x = 0
    exact whitneyDeterminantLinearVariation_eq_zero_of_fderiv_eq_zero h a d x hd0
  have hd1var : G d 1 = r 0 := by
    rw [hdir d]
    change fderiv ℝ (whitneyDeterminantLinearVariation h a d) x
      (basisVector 0) = r 0
    rw [hgrad 0]
    exact congrFun hz 0
  have hd2var : G d 2 = r 1 := by
    rw [hdir d]
    change fderiv ℝ (whitneyDeterminantLinearVariation h a d) x
      (basisVector 1) = r 1
    rw [hgrad 1]
    exact congrFun hz 1
  have hadd := map_add G c d
  have hresult : G (c + d) = y := by
    funext k
    rw [hadd]
    fin_cases k
    · simp [hc0, hd0var]
    · have hh := hd1var
      simp [r] at hh
      simpa [hh] using (show G c 1 + G d 1 = y 1 by rw [hd1var]; simp [r])
    · have hh := hd2var
      simp [r] at hh
      simpa [hh] using (show G c 2 + G d 2 = y 2 by rw [hd2var]; simp [r])
  exact ⟨c + d, hresult⟩



/-- The finite polynomial family therefore supplies a centered quadratic
direction which preserves the first-order determinant coordinate. -/
theorem exists_whitney_quadratic_direction_preserving_determinant
    (h : E2 → E2) (a : WhitneyParameter) (x : E2)
    (L : E2 →L[ℝ] ℝ) (α : E2) :
    ∃ b : WhitneyParameter,
      whitneyDeterminantLinearVariation h a b x = 0 := by
  obtain ⟨b, hb⟩ := exists_whitney_quadratic_perturbation_zero_first_jet L x α
  exact ⟨b, whitneyDeterminantLinearVariation_eq_zero_of_fderiv_eq_zero h a b x hb⟩

private theorem whitneyBad1Map_parameter_line {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a b : WhitneyParameter)
    (t : ℝ) (v : Fin 4 → ℝ)
    (hpert : ∀ y, whitneyPerturbation b y = whitneyMatrixLinearMap v y) :
    whitneyBad1Map h (x, a + t • b) =
      fun k => whitneyBad1Map h (x, a) k + t * v k := by
  funext k
  let ij := whitneyMatrixCoordinate k
  have hidx : (⟨2 * ij.1.val + ij.2.val, by omega⟩ : Fin 4) = k := by
    apply Fin.ext
    simp [ij, whitneyMatrixCoordinate]
    omega
  simp only [whitneyBad1Map]
  rw [← fderiv_whitneyPerturbedSlice hh (a + t • b) x,
    ← fderiv_whitneyPerturbedSlice hh a x,
    fderiv_slice_parameter_line hh a b t (whitneyMatrixLinearMap v) hpert x]
  simp [ij, whitneyMatrixLinearMap_apply_basis, hidx, smul_eq_mul]

/-- Surjectivity of the parameter derivative for `Bad1`: degree-one
perturbations prescribe the four entries of the derivative independently. -/
theorem surjective_fderiv_whitneyBad1_parameters {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a : WhitneyParameter) :
    Function.Surjective (fderiv ℝ (fun p => whitneyBad1Map h (x, p)) a) := by
  intro v
  obtain ⟨b, hpert⟩ :=
    exists_whitney_parameter_with_linear_perturbation (whitneyMatrixLinearMap v)
  let G : WhitneyParameter → (Fin 4 → ℝ) := fun p => whitneyBad1Map h (x, p)
  let γ : ℝ → WhitneyParameter := fun t => a + t • b
  have hGcd : ContDiff ℝ (⊤ : ℕ∞) G := by
    exact (contDiff_whitneyBad1Map hh).comp (contDiff_const.prodMk contDiff_id)
  have hG : HasFDerivAt G (fderiv ℝ G a) a :=
    ((hGcd.of_le (by exact_mod_cast le_top)).contDiffAt (x := a)).differentiableAt
      one_ne_zero |>.hasFDerivAt
  have hγ : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight b) 0 := by
    change HasFDerivAt (fun t : ℝ => a + t • b) _ 0
    exact (hasFDerivAt_id (0 : ℝ)).smul_const b |>.const_add a
  have hG' : HasFDerivAt G (fderiv ℝ G a) (γ 0) := by simpa [γ] using hG
  have hleft := hG'.comp 0 hγ
  have hpath : (fun t : ℝ => G (γ t)) = (fun t => G a + t • v) := by
    funext t
    exact whitneyBad1Map_parameter_line hh x a b t v hpert
  have hleft' : HasFDerivAt (fun t : ℝ => G a + t • v)
      ((fderiv ℝ G a).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight b)) 0 := by
    have hleft'' : HasFDerivAt (fun t : ℝ => G (γ t))
        ((fderiv ℝ G a).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight b)) 0 := by
      simpa [G, γ] using hleft
    exact hleft''.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (congrFun hpath t).symm)
  have hright : HasFDerivAt (fun t : ℝ => G a + t • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 := by
    exact (hasFDerivAt_id (0 : ℝ)).smul_const v |>.const_add (G a)
  have hder := hleft'.unique hright
  have hder1 := congrArg (fun L : ℝ →L[ℝ] (Fin 4 → ℝ) => L 1) hder
  refine ⟨b, ?_⟩
  simpa [G, ContinuousLinearMap.comp_apply] using hder1

/-- The parameter values for which the perturbed map has a zero first jet
form a null set. -/
theorem volume_whitneyBad1_parameters_eq_zero (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    volume {a : WhitneyParameter | ∃ x : E2, whitneyBad1Map h (x, a) = 0} = 0 := by
  have hbad := volume_bad_parameters_eq_zero (P := WhitneyParameter)
      (μ := (volume : Measure WhitneyParameter)) (k := 4) (by omega)
      (U := Set.univ) isOpen_univ (F := whitneyBad1Map h)
      (contDiffOn_whitneyBad1Map hh Set.univ)
      (by
        intro q hq hzero
        exact surjective_fderiv_whitneyBad1_parameters hh q.1 q.2)
  simpa using hbad

/-- Vanishing of the four entries of the first jet is exactly vanishing of
the spatial derivative of the perturbed map. -/
theorem whitneyBad1Map_eq_zero_iff {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (a : WhitneyParameter) (x : E2) :
    whitneyBad1Map h (x, a) = 0 ↔
      fderiv ℝ (fun y : E2 => h y + whitneyPerturbation a y) x = 0 := by
  rw [fderiv_whitneyPerturbedSlice hh a x]
  constructor
  · intro hz
    have h00 : whitneyPerturbedSpatialDerivative h (x, a) (basisVector 0) 0 = 0 := by
      have hz0 := congrFun hz (0 : Fin 4)
      simpa [whitneyBad1Map, whitneyMatrixCoordinate] using hz0
    have h01 : whitneyPerturbedSpatialDerivative h (x, a) (basisVector 1) 0 = 0 := by
      have hz1 := congrFun hz (1 : Fin 4)
      simpa [whitneyBad1Map, whitneyMatrixCoordinate] using hz1
    have h10 : whitneyPerturbedSpatialDerivative h (x, a) (basisVector 0) 1 = 0 := by
      have hz2 := congrFun hz (2 : Fin 4)
      simpa [whitneyBad1Map, whitneyMatrixCoordinate] using hz2
    have h11 : whitneyPerturbedSpatialDerivative h (x, a) (basisVector 1) 1 = 0 := by
      have hz3 := congrFun hz (3 : Fin 4)
      simpa [whitneyBad1Map, whitneyMatrixCoordinate] using hz3
    apply ContinuousLinearMap.ext
    intro v
    ext i
    have hcoord : ∀ i j : Fin 2,
        whitneyPerturbedSpatialDerivative h (x, a) (basisVector j) i = 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    rw [plane_vector_expansion v]
    simp only [map_add, map_smul]
    simp [hcoord]
  · intro hz
    funext k
    have hzero := congrArg (fun L : E2 →L[ℝ] E2 =>
      L (basisVector (whitneyMatrixCoordinate k).2) (whitneyMatrixCoordinate k).1) hz
    simpa [whitneyBad1Map] using hzero

/-- Almost every parameter makes the perturbed spatial derivative nonzero at
every point of the plane. -/
theorem ae_whitneyPerturbed_deriv_ne_zero (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      ∀ x, fderiv ℝ (fun y => h y + whitneyPerturbation a y) x ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (t := {a : WhitneyParameter |
      ∃ x : E2, whitneyBad1Map h (x, a) = 0}) ?_
    (volume_whitneyBad1_parameters_eq_zero h hh)
  · intro a ha
    simp only [Set.mem_setOf_eq, not_forall, not_ne_iff] at ha ⊢
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, (whitneyBad1Map_eq_zero_iff hh a x).2 hx⟩

/-- The parameters whose `Bad2` map vanishes somewhere in its natural open
domain form a null set. -/
theorem volume_whitneyBad2_parameters_eq_zero (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    volume {a : WhitneyParameter | ∃ x : E2,
      (x, a) ∈ whitneyBad2Domain h ∧ whitneyBad2Map h (x, a) = 0} = 0 := by
  have hbad := volume_bad_parameters_eq_zero (P := WhitneyParameter)
      (μ := (volume : Measure WhitneyParameter)) (k := 3) (by omega)
      (U := whitneyBad2Domain h) (isOpen_whitneyBad2Domain hh)
      (F := whitneyBad2Map h) (contDiffOn_whitneyBad2Map hh _)
      (by
        intro q hq hzero
        exact surjective_fderiv_whitneyBad2_parameters hh q.1 q.2 hq)
  simpa using hbad

/-- Almost every parameter avoids the zero set of `Bad2` throughout the
region where the perturbed first jet is nonzero. -/
theorem ae_whitneyBad2_map_ne_zero (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      ∀ x, (x, a) ∈ whitneyBad2Domain h → whitneyBad2Map h (x, a) ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null ?_ (volume_whitneyBad2_parameters_eq_zero h hh)
  intro a ha
  simp only [Set.mem_setOf_eq, not_forall, Classical.not_imp, not_ne_iff] at ha ⊢
  obtain ⟨x, hdom, hzero⟩ := ha
  exact ⟨x, hdom, hzero⟩

/-- Almost every parameter has no critical zero of the Jacobian, once the
first jet is known to be nonzero. -/
theorem ae_whitneyPerturbed_jacobian_regular (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      ∀ x, planeJac (fun y => h y + whitneyPerturbation a y) x = 0 →
        fderiv ℝ (planeJac (fun y => h y + whitneyPerturbation a y)) x ≠ 0 := by
  filter_upwards [ae_whitneyPerturbed_deriv_ne_zero h hh,
    ae_whitneyBad2_map_ne_zero h hh] with a hfirst hsecond
  intro x hJ hgrad
  have hdom : (x, a) ∈ whitneyBad2Domain h := by
    change whitneyBad1Map h (x, a) ≠ 0
    exact (whitneyBad1Map_eq_zero_iff hh a x).not.mpr (hfirst x)
  apply hsecond x hdom
  apply (whitneyBad2Map_eq_zero_iff hh a x).2
  refine ⟨hJ, ?_, ?_⟩
  · have hz := congrArg (fun L : E2 →L[ℝ] ℝ => L (basisVector 0)) hgrad
    simpa using hz
  · have hz := congrArg (fun L : E2 →L[ℝ] ℝ => L (basisVector 1)) hgrad
    simpa using hz

/-- Once the two cusp bad sets are avoided almost surely, the three
transversality conditions combine into `WhitneyConditions`. This isolates the
remaining genericity argument from the Bad3 parameter-surjectivity proofs. -/
theorem ae_whitneyConditions_of_ae_bad3 (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hbad0 : ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      ∀ x, (x, a) ∈ whitneyBad3Domain h 0 → whitneyBad3Map h 0 (x, a) ≠ 0)
    (hbad1 : ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      ∀ x, (x, a) ∈ whitneyBad3Domain h 1 → whitneyBad3Map h 1 (x, a) ≠ 0) :
    ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      WhitneyConditions (fun x => h x + whitneyPerturbation a x) := by
  filter_upwards [ae_whitneyPerturbed_deriv_ne_zero h hh,
    ae_whitneyPerturbed_jacobian_regular h hh, hbad0, hbad1]
      with a hfirst hregular havoid0 havoid1
  refine ⟨hfirst, hregular, ?_⟩
  intro i x hrow hcusp
  have hg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : E2 => h y + whitneyPerturbation a y) :=
    hh.add (contDiff_whitneyPerturbation a)
  have hJ : planeJac (fun y : E2 => h y + whitneyPerturbation a y) x = 0 := by
    have hcoord := congrArg (fun z : E2 => z 0) hcusp
    simpa [cuspFun, toSp2] using hcoord
  have hgrad := hregular x hJ
  have hdom : (x, a) ∈ whitneyBad3Domain h i :=
    (mem_whitneyBad3Domain_iff hh a x i).2 ⟨hrow, hgrad⟩
  have havoid : whitneyBad3Map h i (x, a) ≠ 0 := by
    fin_cases i
    · exact havoid0 x hdom
    · exact havoid1 x hdom
  intro hdet
  apply havoid
  exact (whitneyBad3Map_eq_zero_iff hh a x i).2 ⟨hJ, hcusp, hdet⟩

/-- A linear map to three coordinates is onto if its image contains three
lower-triangular pivot directions. -/
theorem surjective_of_whitney_triangular_directions
    (L : WhitneyParameter →ₗ[ℝ] (Fin 3 → ℝ))
    (b₀ b₁ b₂ : WhitneyParameter)
    (h00 : L b₀ 0 ≠ 0)
    (h10 : L b₁ 0 = 0) (h11 : L b₁ 1 ≠ 0)
    (h20 : L b₂ 0 = 0) (h21 : L b₂ 1 = 0) (h22 : L b₂ 2 ≠ 0) :
    Function.Surjective L := by
  intro y
  let c₀ := y 0 / L b₀ 0
  let c₁ := (y 1 - c₀ * L b₀ 1) / L b₁ 1
  let c₂ := (y 2 - c₀ * L b₀ 2 - c₁ * L b₁ 2) / L b₂ 2
  refine ⟨c₀ • b₀ + c₁ • b₁ + c₂ • b₂, ?_⟩
  funext k
  fin_cases k
  · simp [map_add, map_smul, h10, h20, c₀]
    field_simp [h00]
  · simp [map_add, map_smul, h21, h10, h20, c₀, c₁]
    field_simp [h00, h11]
    ring
  · simp [map_add, map_smul, h10, h20, h21, c₀, c₁, c₂]
    field_simp [h00, h11, h22]
    ring

/-- Evaluation at one coordinate commutes with the Fréchet derivative of a
map into a finite product. -/
theorem fderiv_pi_coordinate {F : WhitneyParameter → (Fin 3 → ℝ)}
    {a : WhitneyParameter}
    (hF : DifferentiableAt ℝ F a) (k : Fin 3) :
    fderiv ℝ (fun p => F p k) a =
      (ContinuousLinearMap.proj k).comp (fderiv ℝ F a) := by
  let ev : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hcomp := ev.hasFDerivAt.comp a hF.hasFDerivAt
  have heq : (fun p => F p k) = ev ∘ F := by
    funext p
    simp [ev]
  rw [heq]
  exact hcomp.fderiv

theorem fderiv_pi_coordinate_apply {F : WhitneyParameter → (Fin 3 → ℝ)}
    {a : WhitneyParameter}
    (hF : DifferentiableAt ℝ F a) (k : Fin 3) (b : WhitneyParameter) :
    fderiv ℝ (fun p => F p k) a b = (fderiv ℝ F a b) k := by
  rw [fderiv_pi_coordinate hF k]
  rfl

/-- Full parameter surjectivity for each cusp map. The degree-one, quadratic,
and cubic directions give successive pivots in `J`, `ψᵢ`, and `Δᵢ`. -/
theorem surjective_fderiv_whitneyBad3_parameters {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (a : WhitneyParameter)
    (i : Fin 2) (hq : (x, a) ∈ whitneyBad3Domain h i) :
    Function.Surjective
      (fderiv ℝ (fun p : WhitneyParameter => whitneyBad3Map h i (x, p)) a) := by
  let g : E2 → E2 := fun y => h y + whitneyPerturbation a y
  let F : WhitneyParameter → (Fin 3 → ℝ) := fun p => whitneyBad3Map h i (x, p)
  let G : WhitneyParameter → (Fin 3 → ℝ) := fun p => whitneyBad2Map h (x, p)
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F := by
    exact (contDiff_whitneyBad3Map hh i).comp (contDiff_const.prodMk contDiff_id)
  have hGcd : ContDiff ℝ (⊤ : ℕ∞) G := by
    exact (contDiff_whitneyBad2Map hh).comp (contDiff_const.prodMk contDiff_id)
  have hFd : DifferentiableAt ℝ F a :=
    (hFcd.contDiffAt (x := a)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G a :=
    (hGcd.contDiffAt (x := a)).differentiableAt (by simp)
  let D : WhitneyParameter →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ F a
  let L : WhitneyParameter →ₗ[ℝ] (Fin 3 → ℝ) := D.toLinearMap
  have hq' :
      (whitneyBad1Map h (x, a) ⟨2 * i.val, by omega⟩ ≠ 0 ∨
        whitneyBad1Map h (x, a) ⟨2 * i.val + 1, by omega⟩ ≠ 0) ∧
      (whitneyDeterminantXDerivative h (x, a) 0 ≠ 0 ∨
        whitneyDeterminantXDerivative h (x, a) 1 ≠ 0) := hq
  have hrow : whitneyJetM g x i 0 ≠ 0 ∨ whitneyJetM g x i 1 ≠ 0 := by
    rcases hq'.1 with h0 | h1
    · left
      have heq : whitneyBad1Map h (x, a) ⟨2 * i.val, by omega⟩ =
          whitneyJetM g x i 0 := by
        simpa [g, whitneyJetM] using whitneyBad1Map_row_entry hh a x i 0
      rw [heq] at h0
      exact h0
    · right
      have heq : whitneyBad1Map h (x, a) ⟨2 * i.val + 1, by omega⟩ =
          whitneyJetM g x i 1 := by
        simpa [g, whitneyJetM] using whitneyBad1Map_row_entry hh a x i 1
      rw [heq] at h1
      exact h1
  have hgrad : whitneyJetJderiv g x 0 ≠ 0 ∨ whitneyJetJderiv g x 1 ≠ 0 := by
    rcases hq'.2 with h0 | h1
    · left
      rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 0] at h0
      simpa [g, whitneyJetJderiv] using h0
    · right
      rw [whitneyDeterminantXDerivative_eq_planeJac_fderiv hh a x 1] at h1
      simpa [g, whitneyJetJderiv] using h1
  have hdom2 : (x, a) ∈ whitneyBad2Domain h := by
    change whitneyBad1Map h (x, a) ≠ 0
    intro hz
    have hder0 := (whitneyBad1Map_eq_zero_iff hh a x).1 hz
    have hder : fderiv ℝ g x = 0 := by simpa [g] using hder0
    rcases hrow with hrow | hrow
    · apply hrow
      simpa [whitneyJetM] using congrArg (fun A : E2 →L[ℝ] E2 => A (basisVector 0) i) hder
    · apply hrow
      simpa [whitneyJetM] using congrArg (fun A : E2 →L[ℝ] E2 => A (basisVector 1) i) hder
  have hF0G0 : (fun p => F p 0) = fun p => G p 0 := by
    funext p
    simp [F, G, whitneyBad3Map, whitneyBad2Map]
  let v₀ : Fin 3 → ℝ := fun k => if k.val = 0 then 1 else 0
  obtain ⟨b₀, hb₀⟩ :=
    (surjective_fderiv_whitneyBad2_parameters hh x a hdom2) v₀
  have h00 : L b₀ 0 ≠ 0 := by
    have hscalar := congrArg (fun f : WhitneyParameter → ℝ => fderiv ℝ f a) hF0G0
    have hv := congrArg (fun v : Fin 3 → ℝ => v 0) hb₀
    have hv' : (fderiv ℝ G a b₀) 0 = 1 := by simpa [v₀] using hv
    have hzero : L b₀ 0 = 1 := by
      change (fderiv ℝ F a b₀) 0 = 1
      rw [← fderiv_pi_coordinate_apply hFd 0 b₀, hscalar,
        fderiv_pi_coordinate_apply hGd 0 b₀]
      exact hv'
    exact hzero ▸ one_ne_zero
  obtain ⟨b₁, hb₁M, hb₁ψ⟩ :=
    exists_whitney_quadratic_direction_for_bad3_psi g x i hrow 1
  have h10 : L b₁ 0 = 0 := by
    have hscalar := congrArg (fun f : WhitneyParameter → ℝ => fderiv ℝ f a) hF0G0
    have hderB2 := fderiv_whitneyBad2Map_parameter_direction hh x a b₁
    have hpert0 : fderiv ℝ (whitneyPerturbation b₁) x = 0 := by
      have hcoord : ∀ p q : Fin 2,
          fderiv ℝ (whitneyPerturbation b₁) x (basisVector q) p = 0 := by
        intro p q
        simpa [whitneyJetM] using hb₁M p q
      apply ContinuousLinearMap.ext
      intro v
      ext j
      rw [plane_vector_expansion v]
      simp only [map_add, map_smul]
      simp [hcoord]
    have hlinzero : (whitneyBad2LinearVariation h a b₁ x) 0 = 0 := by
      simpa [whitneyBad2LinearVariation] using
        whitneyDeterminantLinearVariation_eq_zero_of_fderiv_eq_zero h a b₁ x hpert0
    have hderzero : (fderiv ℝ G a b₁) 0 = 0 := by
      have hv := congrArg (fun v : Fin 3 → ℝ => v 0) hderB2
      simpa [G] using hv.trans hlinzero
    calc
      L b₁ 0 = fderiv ℝ (fun p => F p 0) a b₁ := by
        change (fderiv ℝ F a b₁) 0 = _
        rw [← fderiv_pi_coordinate_apply hFd 0 b₁]
      _ = fderiv ℝ (fun p => G p 0) a b₁ := by rw [hscalar]
      _ = (fderiv ℝ G a b₁) 0 := fderiv_pi_coordinate_apply hGd 0 b₁
      _ = 0 := hderzero
  have h11 : L b₁ 1 ≠ 0 := by
    have hcoord := fderiv_pi_coordinate_apply hFd (1 : Fin 3) b₁
    have hder := fderiv_whitneyBad3Psi_parameter_direction_quadratic
      hh x a b₁ i hb₁M
    have hval : L b₁ 1 = 1 := by
      change (fderiv ℝ F a b₁) 1 = 1
      rw [← hcoord]
      simpa [F] using hder.trans hb₁ψ
    exact hval ▸ one_ne_zero
  obtain ⟨b₂, hb₂M, hb₂S, hb₂⟩ :=
    exists_whitney_cubic_direction_for_bad3_last_coordinate g x i hrow hgrad 1
  have hder₂ := fderiv_whitneyBad3Map_parameter_direction_cubic hh x a b₂ i hb₂M hb₂S
  have h20 : L b₂ 0 = 0 := by
    change (fderiv ℝ F a b₂) 0 = 0
    have hc := congrArg (fun v : Fin 3 → ℝ => v 0) hder₂
    simpa [F, whitneyBad3CubicVariation] using hc
  have h21 : L b₂ 1 = 0 := by
    change (fderiv ℝ F a b₂) 1 = 0
    have hc := congrArg (fun v : Fin 3 → ℝ => v 1) hder₂
    simpa [F, whitneyBad3CubicVariation] using hc
  have h22 : L b₂ 2 ≠ 0 := by
    have hval : L b₂ 2 = 1 := by
      change (fderiv ℝ F a b₂) 2 = 1
      have hv2 := congrArg (fun v : Fin 3 → ℝ => v 2) hder₂
      simpa [F] using hv2.trans hb₂
    exact hval ▸ one_ne_zero
  have hLsurj : Function.Surjective L :=
    surjective_of_whitney_triangular_directions L b₀ b₁ b₂ h00 h10 h11 h20 h21 h22
  intro y
  obtain ⟨b, hb⟩ := hLsurj y
  refine ⟨b, ?_⟩
  exact hb

/-- The transversality lemma immediately makes the `i`th cusp bad-parameter
set null. The only remaining input is surjectivity of the parameter
differential at zeros in the open domain. -/
theorem volume_whitneyBad3_parameters_eq_zero (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2)
    (hsurj : ∀ q, q ∈ whitneyBad3Domain h i → whitneyBad3Map h i q = 0 →
      Function.Surjective
        (fderiv ℝ (fun a => whitneyBad3Map h i (q.1, a)) q.2)) :
    volume {a : WhitneyParameter | ∃ x : E2,
      (x, a) ∈ whitneyBad3Domain h i ∧ whitneyBad3Map h i (x, a) = 0} = 0 := by
  have hbad := volume_bad_parameters_eq_zero (P := WhitneyParameter)
      (μ := (volume : Measure WhitneyParameter)) (k := 3) (by omega)
      (U := whitneyBad3Domain h i) (isOpen_whitneyBad3Domain hh i)
      (F := whitneyBad3Map h i) (contDiffOn_whitneyBad3Map hh i _)
      (by
        intro q hq hzero
        exact hsurj q hq hzero)
  simpa using hbad

/-- Almost every parameter avoids the `i`th `Bad3` zero set. -/
theorem ae_whitneyBad3_map_ne_zero (h : E2 → E2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2)
    (hsurj : ∀ q, q ∈ whitneyBad3Domain h i → whitneyBad3Map h i q = 0 →
      Function.Surjective
        (fderiv ℝ (fun a => whitneyBad3Map h i (q.1, a)) q.2)) :
    ∀ᵐ a ∂(volume : Measure WhitneyParameter),
      ∀ x, (x, a) ∈ whitneyBad3Domain h i → whitneyBad3Map h i (x, a) ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null ?_ (volume_whitneyBad3_parameters_eq_zero h hh i hsurj)
  intro a ha
  simp only [Set.mem_setOf_eq, not_forall, Classical.not_imp, not_ne_iff] at ha ⊢
  obtain ⟨x, hdom, hzero⟩ := ha
  exact ⟨x, hdom, hzero⟩

/-- Assembly of Whitney's almost-sure genericity from the two `Bad3`
parameter-surjectivity statements. -/
theorem whitneyGenericAE_of_bad3_surjective
    (hsurj : ∀ (h : E2 → E2) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin 2)
      (q : E2 × WhitneyParameter), q ∈ whitneyBad3Domain h i →
      whitneyBad3Map h i q = 0 →
      Function.Surjective
        (fderiv ℝ (fun a => whitneyBad3Map h i (q.1, a)) q.2)) :
    WhitneyGenericAE := by
  intro h hh
  exact ae_whitneyConditions_of_ae_bad3 h hh
    (ae_whitneyBad3_map_ne_zero h hh 0 (hsurj h hh 0))
    (ae_whitneyBad3_map_ne_zero h hh 1 (hsurj h hh 1))

/-- Almost every finite polynomial perturbation satisfies all three Whitney
genericity conditions. -/
theorem whitneyGenericAE_proof : WhitneyGenericAE := by
  apply whitneyGenericAE_of_bad3_surjective
  intro h hh i q hq hzero
  exact surjective_fderiv_whitneyBad3_parameters hh q.1 q.2 i hq

end

end BenBelgacemBennequin
