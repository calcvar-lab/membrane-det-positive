import BenBelgacemBennequin.CrossProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Simultaneous scaling of the source and target

The source and target scalings cancel in the derivative. Consequently,
the lower bound for the two-dimensional Jacobian is unchanged. The
Sobolev convergence of the concentrating modifications is not proved here.
-/

namespace BenBelgacemBennequin

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Simultaneously rescale the source and target about the origin. -/
noncomputable def rescale (ε : ℝ) (f : E → F) (x : E) : F := ε • f (ε⁻¹ • x)

/-- The derivative of the simultaneous rescaling has no scalar factor. -/
theorem hasFDerivAt_rescale {ε : ℝ} (hε : ε ≠ 0) {f : E → F}
    {x : E} {A : E →L[ℝ] F} (hf : HasFDerivAt f A (ε⁻¹ • x)) :
    HasFDerivAt (rescale ε f) A x := by
  have h := (hf.comp x ((hasFDerivAt_id x).const_smul ε⁻¹)).const_smul ε
  have hA : ε • (A.comp (ε⁻¹ • ContinuousLinearMap.id ℝ E)) = A := by
    ext y
    simp [smul_smul, hε]
  change HasFDerivAt (rescale ε f)
    (ε • (A.comp (ε⁻¹ • ContinuousLinearMap.id ℝ E))) x at h
  rwa [hA] at h

theorem fderiv_rescale {ε : ℝ} (hε : ε ≠ 0) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f (ε⁻¹ • x)) :
    fderiv ℝ (rescale ε f) x = fderiv ℝ f (ε⁻¹ • x) :=
  (hasFDerivAt_rescale hε hf.hasFDerivAt).fderiv

theorem contDiff_rescale {n : WithTop ℕ∞} {f : E → F}
    (hf : ContDiff ℝ n f) (ε : ℝ) : ContDiff ℝ n (rescale ε f) := by
  exact ContDiff.const_smul ε (hf.comp (contDiff_id.const_smul ε⁻¹))

/-- Homogeneous maps are fixed by simultaneous positive scaling. -/
theorem rescale_eq_of_homogeneous {f : E → F}
    (hf : ∀ (a : ℝ), 0 < a → ∀ x, f (a • x) = a • f x)
    {ε : ℝ} (hε : 0 < ε) : rescale ε f = f := by
  funext x
  simp [rescale, hf ε⁻¹ (inv_pos.mpr hε), smul_smul, hε.ne']

/-- A rescaled modification agrees with its homogeneous reference
outside the correspondingly rescaled ball. -/
theorem rescale_eq_outside_ball {f g : E → F}
    (hg : ∀ (a : ℝ), 0 < a → ∀ x, g (a • x) = a • g x)
    {R ε : ℝ} (hε : 0 < ε) (hfg : ∀ x, R ≤ ‖x‖ → f x = g x)
    {x : E} (hx : ε * R ≤ ‖x‖) : rescale ε f x = g x := by
  have hx' : R ≤ ‖ε⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    exact (le_inv_mul_iff₀ hε).mpr hx
  change ε • f (ε⁻¹ • x) = g x
  rw [hfg _ hx', hg _ (inv_pos.mpr hε)]
  simp [smul_smul, hε.ne']

end General

/-- Canonical vectors in the Euclidean parameter plane. -/
def basisVector (i : Fin 2) : E2 := WithLp.toLp 2 (Pi.single i 1)

/-- Two-dimensional Euclidean Jacobian of a linear differential. -/
noncomputable def jacobian2Linear (A : E2 →L[ℝ] E3) : ℝ :=
  ‖cross (A (basisVector 0)) (A (basisVector 1))‖

/-- Two-dimensional Euclidean Jacobian of a differentiable map. -/
noncomputable def jacobian2 (f : E2 → E3) (x : E2) : ℝ :=
  jacobian2Linear (fderiv ℝ f x)

theorem jacobian2_rescale {ε : ℝ} (hε : ε ≠ 0) {f : E2 → E3} {x : E2}
    (hf : DifferentiableAt ℝ f (ε⁻¹ • x)) :
    jacobian2 (rescale ε f) x = jacobian2 f (ε⁻¹ • x) := by
  unfold jacobian2
  rw [fderiv_rescale hε hf]

/-- A global positive Jacobian lower bound survives concentration. -/
theorem jacobian2_rescale_lower_bound {ε δ : ℝ} (hε : ε ≠ 0)
    {f : E2 → E3} (hf : Differentiable ℝ f) (hδ : ∀ y, δ ≤ jacobian2 f y) :
    ∀ x, δ ≤ jacobian2 (rescale ε f) x := by
  intro x
  rw [jacobian2_rescale hε (hf _)]
  exact hδ _

end BenBelgacemBennequin
