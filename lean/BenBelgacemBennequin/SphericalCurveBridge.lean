import BenBelgacemBennequin.ConeLink
import BenBelgacemBennequin.SphericalDirections
import BenBelgacemBennequin.PlaneAngles
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# From periodic curve families to degree-zero maps on the punctured plane

A jointly C¹ family `G (t, θ)` of `2π`-periodic curves defines the degree-zero
map `(t, x) ↦ G (t, arg x)` on `ℝ × (E2 \ {0})`. It is C¹ there (locally the
argument has a smooth branch, and periodicity removes the branch ambiguity),
and its angular derivative at `(t, x)` is the curve derivative
`∂θ G (t, arg x)`. Conversely an embedded spherical link gives a closed
regular simple curve `θ ↦ L (cos θ, sin θ)`.
-/

namespace BenBelgacemBennequin

open Set Filter Real
open scoped Topology

noncomputable section

/-- Argument of a plane vector. -/
def angleOf (x : E2) : ℝ := Complex.arg (planeToComplex x)

theorem planeToComplex_smul (a : ℝ) (x : E2) :
    planeToComplex (a • x) = (a : ℂ) * planeToComplex x := by
  apply Complex.ext <;> simp

theorem angleDirection_angleOf {x : E2} (hx : x ≠ 0) :
    angleDirection (angleOf x) = ‖x‖⁻¹ • x := by
  apply planeToComplex_injective
  rw [planeToComplex_angleDirection, planeToComplex_smul, Circle.coe_exp]
  have hz : planeToComplex x ≠ 0 := fun h => hx (planeToComplex_injective (by
    rw [h]; apply Complex.ext <;> simp))
  have hn : (‖planeToComplex x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have h := Complex.norm_mul_exp_arg_mul_I (planeToComplex x)
  rw [norm_planeToComplex] at h hn
  rw [angleOf]
  conv_rhs => rw [← h]
  field_simp
  push_cast
  field_simp

theorem angleOf_smul {a : ℝ} (ha : 0 < a) (x : E2) : angleOf (a • x) = angleOf x := by
  rw [angleOf, planeToComplex_smul, Complex.arg_real_mul _ ha, angleOf]

/-- Periodic families do not see the choice of angle. -/
theorem family_eq_of_angleDirection_eq {G : ℝ × ℝ → E3}
    (hper : ∀ t θ, G (t, θ + 2 * π) = G (t, θ)) {a b : ℝ}
    (h : angleDirection a = angleDirection b) (t : ℝ) : G (t, a) = G (t, b) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp ((angleDirection_eq_iff_exp_eq a b).mp h)
  have hp : Function.Periodic (fun θ => G (t, θ)) (2 * π) := fun θ => hper t θ
  rw [hk]
  have := (hp.zsmul k) b
  simpa [zsmul_eq_mul, mul_comm] using this

/-- The degree-zero map of a family of curves. -/
def coneOfFamily (G : ℝ × ℝ → E3) (p : ℝ × E2) : E3 := G (p.1, angleOf p.2)

theorem coneOfFamily_eq {G : ℝ × ℝ → E3} (hper : ∀ t θ, G (t, θ + 2 * π) = G (t, θ))
    {t θ : ℝ} {x : E2} (hx : x ≠ 0) (h : angleDirection θ = ‖x‖⁻¹ • x) :
    coneOfFamily G (t, x) = G (t, θ) :=
  family_eq_of_angleDirection_eq hper ((angleDirection_angleOf hx).trans h.symm) t

theorem coneOfFamily_degree_zero (G : ℝ × ℝ → E3) {a : ℝ} (ha : 0 < a) (t : ℝ) (x : E2) :
    coneOfFamily G (t, a • x) = coneOfFamily G (t, x) := by
  simp [coneOfFamily, angleOf_smul ha]

theorem contDiff_planeToComplex : ContDiff ℝ 1 planeToComplex := by
  have h0 : ContDiff ℝ 1 (fun x : E2 => x 0) := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ 1 (fun x : E2 => x 1) := contDiff_piLp_apply 2
  exact (Complex.ofRealCLM.contDiff.comp h0).add
    ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

/-- A smooth local branch of the argument near every nonzero vector. -/
theorem exists_local_angle {x₀ : E2} (hx₀ : x₀ ≠ 0) :
    ∃ α : E2 → ℝ, ContDiffAt ℝ 1 α x₀ ∧
      ∀ᶠ x in 𝓝 x₀, x ≠ 0 ∧ angleDirection (α x) = ‖x‖⁻¹ • x := by
  set θ₀ := angleOf x₀
  set w : ℂ := Complex.exp (-(θ₀ : ℂ) * Complex.I)
  let z : E2 → ℂ := fun x => planeToComplex x * w
  have hw : ‖w‖ = 1 := by
    have : w = Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) := by simp [w]
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  have hz0 : z x₀ = (‖x₀‖ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (planeToComplex x₀)
    rw [norm_planeToComplex] at h
    change planeToComplex x₀ * w = _
    conv_lhs => rw [← h]
    rw [mul_assoc, ← Complex.exp_add]
    simp [θ₀, angleOf]
  have hslit : z x₀ ∈ Complex.slitPlane := by
    rw [hz0]; exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr hx₀)
  have hzc : ContDiff ℝ 1 z := contDiff_planeToComplex.mul contDiff_const
  have harg : ContDiffAt ℝ 1 (fun x => Complex.arg (z x)) x₀ := by
    have hlog : ContDiffAt ℝ 1 Complex.log (z x₀) :=
      (Complex.contDiffAt_log hslit).restrict_scalars ℝ
    have := (Complex.imCLM.contDiff.contDiffAt).comp x₀ (hlog.comp x₀ hzc.contDiffAt)
    simpa [Function.comp_def, Complex.log_im] using this
  refine ⟨fun x => θ₀ + Complex.arg (z x), contDiffAt_const.add harg, ?_⟩
  have hne : ∀ᶠ x in 𝓝 x₀, x ≠ 0 := isOpen_ne.mem_nhds hx₀
  filter_upwards [hne] with x hx
  refine ⟨hx, ?_⟩
  apply planeToComplex_injective
  rw [planeToComplex_angleDirection, planeToComplex_smul, Circle.coe_exp]
  have hzx : z x ≠ 0 := mul_ne_zero (fun h => hx (planeToComplex_injective (by
    rw [h]; apply Complex.ext <;> simp))) (Complex.exp_ne_zero _)
  have hnz : ‖z x‖ = ‖x‖ := by
    simp [z, norm_mul, hw, norm_planeToComplex]
  have h := Complex.norm_mul_exp_arg_mul_I (z x)
  rw [hnz] at h
  have hxn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have hwinv : Complex.exp ((θ₀ : ℂ) * Complex.I) * w = 1 := by
    simp [w, ← Complex.exp_add]
  have e1 : Complex.exp ((Complex.arg (z x) : ℂ) * Complex.I) = z x / ‖x‖ := by
    rw [eq_div_iff hxn, mul_comm]; exact h
  have e2 : Complex.exp (((θ₀ + Complex.arg (z x) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp ((Complex.arg (z x) : ℂ) * Complex.I) := by
    push_cast; rw [add_mul, Complex.exp_add]
  rw [e2, e1]
  simp only [z]
  rw [show Complex.exp ((θ₀ : ℂ) * Complex.I) * (planeToComplex x * w / ‖x‖) =
    (Complex.exp ((θ₀ : ℂ) * Complex.I) * w) * planeToComplex x / ‖x‖ by ring, hwinv]
  push_cast
  ring

theorem contDiffAt_coneOfFamily {G : ℝ × ℝ → E3} (hG : ContDiff ℝ 1 G)
    (hper : ∀ t θ, G (t, θ + 2 * π) = G (t, θ)) {t : ℝ} {x : E2} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (coneOfFamily G) (t, x) := by
  obtain ⟨α, hα, hev⟩ := exists_local_angle hx
  have hloc : ContDiffAt ℝ 1 (fun p : ℝ × E2 => G (p.1, α p.2)) (t, x) :=
    hG.contDiffAt.comp (t, x) (contDiffAt_fst.prodMk (hα.comp (t, x) contDiffAt_snd))
  apply hloc.congr_of_eventuallyEq
  have hev' : ∀ᶠ p : ℝ × E2 in 𝓝 (t, x), p.2 ≠ 0 ∧
      angleDirection (α p.2) = ‖p.2‖⁻¹ • p.2 :=
    (continuous_snd.tendsto (t, x)).eventually hev
  filter_upwards [hev'] with p hp
  obtain ⟨p1, p2⟩ := p
  exact coneOfFamily_eq hper hp.1 hp.2

/-- Rotating a vector by `ε`. -/
def rotPlane (ε : ℝ) (x : E2) : E2 := Real.cos ε • x + Real.sin ε • quarterTurn x

theorem angleDirection_add_eq_rotPlane (a ε : ℝ) :
    angleDirection (a + ε) = rotPlane ε (angleDirection a) := by
  ext i
  fin_cases i <;> simp [rotPlane, angleDirection_zero_coord, angleDirection_one_coord,
    Real.cos_add, Real.sin_add] <;> ring

theorem rotPlane_smul (ε r : ℝ) (x : E2) : rotPlane ε (r • x) = r • rotPlane ε x := by
  simp only [rotPlane, map_smul]; rw [smul_add, smul_comm (Real.cos ε) r, smul_comm (Real.sin ε) r]

theorem hasDerivAt_rotPlane (x : E2) : HasDerivAt (fun ε => rotPlane ε x) (quarterTurn x) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const x).add ((Real.hasDerivAt_sin 0).smul_const
    (quarterTurn x))
  unfold rotPlane
  convert h using 1
  all_goals first | rfl | simp

/-- The angular derivative of the cone of a family is the curve derivative. -/
theorem angularDerivative_coneOfFamily {G : ℝ × ℝ → E3} (hG : ContDiff ℝ 1 G)
    (hper : ∀ t θ, G (t, θ + 2 * π) = G (t, θ)) {t : ℝ} {x : E2} (hx : x ≠ 0) :
    angularDerivative (coneOfFamily G) t x = deriv (fun θ => G (t, θ)) (angleOf x) := by
  have hdiff : DifferentiableAt ℝ (coneOfFamily G) (t, x) :=
    (contDiffAt_coneOfFamily hG hper hx).differentiableAt one_ne_zero
  have hcurve : HasDerivAt (fun ε : ℝ => ((t, rotPlane ε x) : ℝ × E2)) (0, quarterTurn x) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t) (hasDerivAt_rotPlane x)
  have hrot0 : rotPlane 0 x = x := by simp [rotPlane]
  have h1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by rw [hrot0])
  -- along the rotation, the cone follows the curve
  have hx' : ‖x‖⁻¹ • x = angleDirection (angleOf x) := (angleDirection_angleOf hx).symm
  have hxr : x = ‖x‖ • angleDirection (angleOf x) := by
    rw [← hx', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have heq : (fun ε => coneOfFamily G (t, rotPlane ε x)) =
      fun ε => G (t, angleOf x + ε) := by
    funext ε
    have hrx : rotPlane ε x = ‖x‖ • angleDirection (angleOf x + ε) := by
      conv_lhs => rw [hxr]
      rw [rotPlane_smul, angleDirection_add_eq_rotPlane]
    have hne : rotPlane ε x ≠ 0 := by
      rw [hrx]; exact smul_ne_zero (norm_ne_zero_iff.mpr hx) (fun h => by
        have := norm_angleDirection (angleOf x + ε); rw [h, norm_zero] at this
        exact zero_ne_one this)
    apply coneOfFamily_eq hper hne
    have hn : ‖rotPlane ε x‖ = ‖x‖ := by
      rw [hrx, norm_smul, norm_angleDirection, norm_norm, mul_one]
    rw [hn, hrx, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have h2 : HasDerivAt (fun ε => G (t, angleOf x + ε))
      (deriv (fun θ => G (t, θ)) (angleOf x)) 0 := by
    have hd : DifferentiableAt ℝ (fun θ => G (t, θ)) (0 + angleOf x) := by
      rw [zero_add]
      exact (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero _
    have := hd.hasDerivAt.comp_add_const 0 (angleOf x)
    simp only [zero_add] at this
    simpa [add_comm] using this
  rw [Function.comp_def, heq] at h1
  have := h1.unique h2
  simpa [angularDerivative, spatialPart] using this

end

end BenBelgacemBennequin
