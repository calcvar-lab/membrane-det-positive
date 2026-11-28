import BenBelgacemBennequin.GEWhitneyTypical

/-!
# Coordinate jets for the Whitney conditions

This module fixes the iterated coordinate derivatives used in the transversality
calculation and records the determinant and cusp-coordinate identities needed
to compare them with the article's notation.
-/

namespace BenBelgacemBennequin

noncomputable section

def whitneyJetM (h : E2 → E2) (x : E2) (i j : Fin 2) : ℝ :=
  fderiv ℝ h x (basisVector j) i

def whitneyJetS (h : E2 → E2) (x : E2) (i j k : Fin 2) : ℝ :=
  fderiv ℝ (fun z => whitneyJetM h z i j) x (basisVector k)

def whitneyJetT (h : E2 → E2) (x : E2) (i j k l : Fin 2) : ℝ :=
  fderiv ℝ (fun z => whitneyJetS h z i j k) x (basisVector l)

def whitneyJetJ (h : E2 → E2) (x : E2) : ℝ :=
  whitneyJetM h x 0 0 * whitneyJetM h x 1 1 -
    whitneyJetM h x 0 1 * whitneyJetM h x 1 0

def whitneyJetJk (h : E2 → E2) (x : E2) (k : Fin 2) : ℝ :=
  whitneyJetS h x 0 0 k * whitneyJetM h x 1 1 +
    whitneyJetM h x 0 0 * whitneyJetS h x 1 1 k -
    whitneyJetS h x 0 1 k * whitneyJetM h x 1 0 -
    whitneyJetM h x 0 1 * whitneyJetS h x 1 0 k

def whitneyJetJkl (h : E2 → E2) (x : E2) (k l : Fin 2) : ℝ :=
  whitneyJetT h x 0 0 k l * whitneyJetM h x 1 1 +
    whitneyJetS h x 0 0 k * whitneyJetS h x 1 1 l +
    whitneyJetS h x 0 0 l * whitneyJetS h x 1 1 k +
    whitneyJetM h x 0 0 * whitneyJetT h x 1 1 k l -
    whitneyJetT h x 0 1 k l * whitneyJetM h x 1 0 -
    whitneyJetS h x 0 1 k * whitneyJetS h x 1 0 l -
    whitneyJetS h x 0 1 l * whitneyJetS h x 1 0 k -
    whitneyJetM h x 0 1 * whitneyJetT h x 1 0 k l

theorem whitneyJetJ_eq_planeJac (h : E2 → E2) (x : E2) :
    whitneyJetJ h x = planeJac h x := by
  rw [planeJac_eq_det22]
  simp [whitneyJetJ, whitneyJetM, det22]
  ring

private theorem differentiableAt_whitneyJetM {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i j : Fin 2) (x : E2) :
    DifferentiableAt ℝ (fun z => whitneyJetM h z i j) x := by
  have hc := contDiff_top_fderiv_apply hh (basisVector j)
  have hcomp : ContDiff ℝ (⊤ : ℕ∞)
      (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ)
        (fderiv ℝ h z (basisVector j))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff.comp hc
  exact (hcomp.contDiffAt (x := x)).differentiableAt (by simp)

private theorem contDiff_whitneyJetM {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => whitneyJetM h z i j) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff.comp
    (contDiff_top_fderiv_apply hh (basisVector j))

private theorem differentiableAt_whitneyJetS {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i j k : Fin 2) (x : E2) :
    DifferentiableAt ℝ (fun z => whitneyJetS h z i j k) x := by
  have hM := contDiff_whitneyJetM hh i j
  have hD := hM.fderiv_right (m := (⊤ : ℕ∞)) (by exact le_of_eq (by rfl))
  have hEval : ContDiff ℝ (⊤ : ℕ∞)
      (fun z => fderiv ℝ (fun y => whitneyJetM h y i j) z (basisVector k)) :=
    hD.clm_apply contDiff_const
  exact (hEval.contDiffAt (x := x)).differentiableAt (by simp)

def whitneyJetJderiv (h : E2 → E2) (x : E2) (k : Fin 2) : ℝ :=
  fderiv ℝ (planeJac h) x (basisVector k)

/-- Product-rule formula for the first derivatives of the determinant jet. -/
theorem whitneyJetJderiv_eq_whitneyJetJk {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (k : Fin 2) :
    whitneyJetJderiv h x k = whitneyJetJk h x k := by
  rw [whitneyJetJderiv]
  have hdet : planeJac h = fun z => det22 (fderiv ℝ h z) := funext (planeJac_eq_det22 h)
  rw [hdet]
  simp only [det22]
  change fderiv ℝ (fun z =>
    (fderiv ℝ h z (basisVector 0)) 0 * (fderiv ℝ h z (basisVector 1)) 1 -
    (fderiv ℝ h z (basisVector 0)) 1 * (fderiv ℝ h z (basisVector 1)) 0)
    x (basisVector k) = _
  have h00 := differentiableAt_whitneyJetM hh 0 0 x
  have h11 := differentiableAt_whitneyJetM hh 1 1 x
  have h01 := differentiableAt_whitneyJetM hh 0 1 x
  have h10 := differentiableAt_whitneyJetM hh 1 0 x
  have h00' : DifferentiableAt ℝ
      (fun z => (fderiv ℝ h z (basisVector 0)) 0) x := by simpa [whitneyJetM] using h00
  have h11' : DifferentiableAt ℝ
      (fun z => (fderiv ℝ h z (basisVector 1)) 1) x := by simpa [whitneyJetM] using h11
  have h01' : DifferentiableAt ℝ
      (fun z => (fderiv ℝ h z (basisVector 1)) 0) x := by simpa [whitneyJetM] using h01
  have h10' : DifferentiableAt ℝ
      (fun z => (fderiv ℝ h z (basisVector 0)) 1) x := by simpa [whitneyJetM] using h10
  let f : E2 → ℝ := fun z => (fderiv ℝ h z (basisVector 0)) 0 *
    (fderiv ℝ h z (basisVector 1)) 1
  let g : E2 → ℝ := fun z => (fderiv ℝ h z (basisVector 1)) 0 *
    (fderiv ℝ h z (basisVector 0)) 1
  have hfg : (fun z => (fderiv ℝ h z (basisVector 0)) 0 *
      (fderiv ℝ h z (basisVector 1)) 1 -
      (fderiv ℝ h z (basisVector 0)) 1 * (fderiv ℝ h z (basisVector 1)) 0) = f - g := by
    funext z
    dsimp [f, g]
    ring
  rw [hfg]
  change fderiv ℝ (f - g) x (basisVector k) = _
  have hsub := fderiv_sub (h00'.mul h11') (h01'.mul h10')
  have hsubk := congrArg (fun L : E2 →L[ℝ] ℝ => L (basisVector k)) hsub
  change (fderiv ℝ
    (((fun z : E2 => (fderiv ℝ h z (basisVector 0)) 0) *
        (fun z : E2 => (fderiv ℝ h z (basisVector 1)) 1)) -
      ((fun z : E2 => (fderiv ℝ h z (basisVector 1)) 0) *
        (fun z : E2 => (fderiv ℝ h z (basisVector 0)) 1))) x)
    (basisVector k) = _
  rw [hsubk]
  change (fderiv ℝ (fun z : E2 =>
      (fderiv ℝ h z (basisVector 0)) 0 * (fderiv ℝ h z (basisVector 1)) 1) x -
    fderiv ℝ (fun z : E2 =>
      (fderiv ℝ h z (basisVector 1)) 0 * (fderiv ℝ h z (basisVector 0)) 1) x)
      (basisVector k) = _
  rw [fderiv_fun_mul h00' h11', fderiv_fun_mul h01' h10']
  simp [whitneyJetJk, whitneyJetM, whitneyJetS, smul_eq_mul]
  ring

/-- The second derivative of the determinant is the iterated product-rule
formula `J_kl` from the Whitney jet calculation. -/
theorem whitneyJetJderiv_deriv_eq_whitneyJetJkl {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (k l : Fin 2) :
    fderiv ℝ (fun z => whitneyJetJderiv h z k) x (basisVector l) =
      whitneyJetJkl h x k l := by
  have hEq : (fun z => whitneyJetJderiv h z k) =
      (fun z => whitneyJetJk h z k) := by
    funext z
    exact whitneyJetJderiv_eq_whitneyJetJk hh z k
  rw [hEq]
  let A : E2 → ℝ := fun z => whitneyJetS h z 0 0 k * whitneyJetM h z 1 1
  let B : E2 → ℝ := fun z => whitneyJetM h z 0 0 * whitneyJetS h z 1 1 k
  let C : E2 → ℝ := fun z => whitneyJetS h z 0 1 k * whitneyJetM h z 1 0
  let D : E2 → ℝ := fun z => whitneyJetM h z 0 1 * whitneyJetS h z 1 0 k
  have hJk : (fun z => whitneyJetJk h z k) = (A + B) - (C + D) := by
    funext z
    simp [whitneyJetJk, A, B, C, D]
    ring
  rw [hJk]
  have hA : DifferentiableAt ℝ A x := by
    apply (differentiableAt_whitneyJetS hh 0 0 k x).mul
    exact differentiableAt_whitneyJetM hh 1 1 x
  have hB : DifferentiableAt ℝ B x := by
    apply (differentiableAt_whitneyJetM hh 0 0 x).mul
    exact differentiableAt_whitneyJetS hh 1 1 k x
  have hC : DifferentiableAt ℝ C x := by
    apply (differentiableAt_whitneyJetS hh 0 1 k x).mul
    exact differentiableAt_whitneyJetM hh 1 0 x
  have hD : DifferentiableAt ℝ D x := by
    apply (differentiableAt_whitneyJetM hh 0 1 x).mul
    exact differentiableAt_whitneyJetS hh 1 0 k x
  change fderiv ℝ ((A + B) - (C + D)) x (basisVector l) = _
  rw [fderiv_sub (hA.add hB) (hC.add hD)]
  change (fderiv ℝ (A + B) x - fderiv ℝ (C + D) x) (basisVector l) = _
  rw [fderiv_add hA hB, fderiv_add hC hD]
  change (fderiv ℝ A x + fderiv ℝ B x - (fderiv ℝ C x + fderiv ℝ D x))
      (basisVector l) = _
  rw [fderiv_fun_mul (differentiableAt_whitneyJetS hh 0 0 k x)
      (differentiableAt_whitneyJetM hh 1 1 x),
    fderiv_fun_mul (differentiableAt_whitneyJetM hh 0 0 x)
      (differentiableAt_whitneyJetS hh 1 1 k x),
    fderiv_fun_mul (differentiableAt_whitneyJetS hh 0 1 k x)
      (differentiableAt_whitneyJetM hh 1 0 x),
    fderiv_fun_mul (differentiableAt_whitneyJetM hh 0 1 x)
      (differentiableAt_whitneyJetS hh 1 0 k x)]
  simp [whitneyJetJkl, whitneyJetM, whitneyJetS, whitneyJetT, smul_eq_mul]
  ring

def whitneyPsi (h : E2 → E2) (x : E2) (i : Fin 2) : ℝ :=
  -whitneyJetM h x i 1 * whitneyJetJderiv h x 0 +
    whitneyJetM h x i 0 * whitneyJetJderiv h x 1

def whitneyDPsi (h : E2 → E2) (x : E2) (i l : Fin 2) : ℝ :=
  -whitneyJetS h x i 1 l * whitneyJetJderiv h x 0 -
    whitneyJetM h x i 1 * fderiv ℝ (fun z => whitneyJetJderiv h z 0) x (basisVector l) +
    whitneyJetS h x i 0 l * whitneyJetJderiv h x 1 +
    whitneyJetM h x i 0 * fderiv ℝ (fun z => whitneyJetJderiv h z 1) x (basisVector l)

/-- The formula `Dψᵢ` is the derivative of the cusp scalar coordinate `ψᵢ`. -/
theorem whitneyPsi_deriv_eq_whitneyDPsi {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (i l : Fin 2) :
    fderiv ℝ (fun z => whitneyPsi h z i) x (basisVector l) =
      whitneyDPsi h x i l := by
  let A : E2 → ℝ := fun z => (-whitneyJetM h z i 1) * whitneyJetJderiv h z 0
  let B : E2 → ℝ := fun z => whitneyJetM h z i 0 * whitneyJetJderiv h z 1
  have hpsi : (fun z => whitneyPsi h z i) = A + B := by
    funext z
    simp [whitneyPsi, A, B]
  rw [hpsi]
  have hJ : ContDiff ℝ (⊤ : ℕ∞) (planeJac h) := contDiff_planeJac hh
  have hJ0 : ContDiff ℝ (⊤ : ℕ∞) (fun z => whitneyJetJderiv h z 0) :=
    contDiff_top_fderiv_apply hJ (basisVector 0)
  have hJ1 : ContDiff ℝ (⊤ : ℕ∞) (fun z => whitneyJetJderiv h z 1) :=
    contDiff_top_fderiv_apply hJ (basisVector 1)
  have hA₁ : DifferentiableAt ℝ (fun z => -whitneyJetM h z i 1) x :=
    (differentiableAt_whitneyJetM hh i 1 x).neg
  have hA₂ : DifferentiableAt ℝ (fun z => whitneyJetJderiv h z 0) x :=
    (hJ0.contDiffAt (x := x)).differentiableAt (by simp)
  have hB₁ : DifferentiableAt ℝ (fun z => whitneyJetM h z i 0) x :=
    differentiableAt_whitneyJetM hh i 0 x
  have hB₂ : DifferentiableAt ℝ (fun z => whitneyJetJderiv h z 1) x :=
    (hJ1.contDiffAt (x := x)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A x := hA₁.mul hA₂
  have hB : DifferentiableAt ℝ B x := hB₁.mul hB₂
  rw [fderiv_add hA hB]
  change (fderiv ℝ A x + fderiv ℝ B x) (basisVector l) = _
  rw [fderiv_fun_mul hA₁ hA₂, fderiv_fun_mul hB₁ hB₂]
  simp [A, B, whitneyDPsi, whitneyJetS, smul_eq_mul]
  ring

def whitneyDelta (h : E2 → E2) (x : E2) (i : Fin 2) : ℝ :=
  whitneyJetJderiv h x 0 * whitneyDPsi h x i 1 -
    whitneyJetJderiv h x 1 * whitneyDPsi h x i 0

/-- The scalar cusp coordinate in `cuspFun` is the negative of `ψᵢ` because
`perpVec` uses the opposite orientation to the vector `wᵢ` in the plan. -/
theorem cuspFun_second_eq_neg_whitneyPsi (h : E2 → E2) (x : E2) (i : Fin 2) :
    cuspFun h i x 1 = -whitneyPsi h x i := by
  simp only [cuspFun]
  rw [perpVec_rowForm_eq]
  simp [toSp2, whitneyPsi, whitneyJetM, whitneyJetJderiv, map_sub, map_smul, smul_eq_mul]
  ring

/-- `Δᵢ` is the negative determinant of the differential of `cuspFun`;
the minus sign comes from the orientation convention in `perpVec`. -/
theorem whitneyDelta_eq_neg_det22_fderiv_cuspFun {h : E2 → E2}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) (i : Fin 2) :
    whitneyDelta h x i = -det22 (fderiv ℝ (cuspFun h i) x) := by
  have hcd : DifferentiableAt ℝ (cuspFun h i) x :=
    ((contDiff_cuspFun hh i).contDiffAt (x := x)).differentiableAt (by simp)
  have hcoord (j k : Fin 2) :
      fderiv ℝ (fun z => cuspFun h i z j) x (basisVector k) =
        (fderiv ℝ (cuspFun h i) x (basisVector k)) j := by
    have hproj : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) j : E2 →L[ℝ] ℝ)
        (EuclideanSpace.proj (𝕜 := ℝ) j) (cuspFun h i x) := by
      exact (EuclideanSpace.proj (𝕜 := ℝ) j : E2 →L[ℝ] ℝ).hasFDerivAt
    have hcomp := hproj.comp x hcd.hasFDerivAt
    have h := congrArg (fun L : E2 →L[ℝ] ℝ => L (basisVector k)) hcomp.fderiv
    simpa [Function.comp_def] using h
  have hfirst : (fun z => cuspFun h i z 0) = planeJac h := by
    funext z
    simp [cuspFun, toSp2]
  have hsecond : (fun z => cuspFun h i z 1) = fun z => -whitneyPsi h z i := by
    funext z
    exact cuspFun_second_eq_neg_whitneyPsi h z i
  have h00 : (fderiv ℝ (cuspFun h i) x (basisVector 0)) 0 =
      whitneyJetJderiv h x 0 := by
    rw [← hcoord 0 0, hfirst]
    rfl
  have h01 : (fderiv ℝ (cuspFun h i) x (basisVector 1)) 0 =
      whitneyJetJderiv h x 1 := by
    rw [← hcoord 0 1, hfirst]
    rfl
  have h10 : (fderiv ℝ (cuspFun h i) x (basisVector 0)) 1 =
      -whitneyDPsi h x i 0 := by
    rw [← hcoord 1 0, hsecond]
    change fderiv ℝ (-(fun z => whitneyPsi h z i)) x (basisVector 0) = _
    rw [fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply]
    rw [whitneyPsi_deriv_eq_whitneyDPsi hh]
  have h11 : (fderiv ℝ (cuspFun h i) x (basisVector 1)) 1 =
      -whitneyDPsi h x i 1 := by
    rw [← hcoord 1 1, hsecond]
    change fderiv ℝ (-(fun z => whitneyPsi h z i)) x (basisVector 1) = _
    rw [fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply]
    rw [whitneyPsi_deriv_eq_whitneyDPsi hh]
  rw [whitneyDelta, det22]
  rw [h00, h01, h10, h11]
  ring

end

end BenBelgacemBennequin
