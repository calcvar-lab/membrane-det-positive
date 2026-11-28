import BenBelgacemBennequin.VertexEdgeJoin
import BenBelgacemBennequin.Scaling

/-! Place a rescaled vertex smoothing at a vertex in the parameter plane. -/
namespace BenBelgacemBennequin

noncomputable def placedVertexSmoothing (s : E2) (q : E3) (r : ℝ)
    (F : E2 → E3) (x : E2) : E3 := q + rescale r F (x - s)

/-- A C¹ vertex correction stays C¹ after translation and simultaneous scaling. -/
theorem contDiff_placedVertexSmoothing {s : E2} {q : E3} {r : ℝ}
    {F : E2 → E3} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (placedVertexSmoothing s q r F) := by
  unfold placedVertexSmoothing
  exact contDiff_const.add ((contDiff_rescale hF r).comp (contDiff_id.sub contDiff_const))

/-- Outside the disk of radius `r R` the placed map agrees with the translated
homogeneous edge-smoothed cone. -/
theorem placedVertexSmoothing_eq_outside_ball {s : E2} {q : E3} {r R : ℝ}
    (hr : 0 < r) {F G : E2 → E3}
    (hG : ∀ a : ℝ, 0 < a → ∀ x, G (a • x) = a • G x)
    (hFG : ∀ x, R ≤ ‖x‖ → F x = G x)
    {x : E2} (hx : r * R ≤ ‖x - s‖) :
    placedVertexSmoothing s q r F x = q + G (x - s) := by
  unfold placedVertexSmoothing
  rw [rescale_eq_outside_ball hG hr hFG hx]

/-- A linear core remains the same linear core after simultaneous scaling. -/
theorem placedVertexSmoothing_eq_near_center {s : E2} {q : E3} {r r₀ : ℝ}
    (hr : 0 < r) {F : E2 → E3}
    (hF : ∀ y, ‖y‖ < r₀ → F y = equatorInclusion y)
    {x : E2} (hx : ‖x - s‖ < r * r₀) :
    placedVertexSmoothing s q r F x = q + equatorInclusion (x - s) := by
  have hsmall : ‖r⁻¹ • (x - s)‖ < r₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_lt_iff₀ hr).mpr hx
  rw [placedVertexSmoothing, rescale, hF _ hsmall, map_smul, smul_smul]
  simp [hr.ne']

/-- Translation and simultaneous scaling leave the derivative unchanged,
up to evaluation at the rescaled point. -/
theorem fderiv_placedVertexSmoothing
    {s : E2} {q : E3} {r : ℝ} (hr : r ≠ 0)
    {F : E2 → E3} (hF : Differentiable ℝ F) (x : E2) :
    fderiv ℝ (placedVertexSmoothing s q r F) x =
      fderiv ℝ F (r⁻¹ • (x - s)) := by
  have hsub : HasFDerivAt (fun y : E2 => y - s) (ContinuousLinearMap.id ℝ E2) x :=
    (hasFDerivAt_id x).sub_const s
  have hres : HasFDerivAt (rescale r F)
      (fderiv ℝ F (r⁻¹ • (x - s))) (x - s) :=
    hasFDerivAt_rescale hr (hF _).hasFDerivAt
  have hplaced : HasFDerivAt (placedVertexSmoothing s q r F)
      (fderiv ℝ F (r⁻¹ • (x - s))) x := by
    change HasFDerivAt (fun y : E2 => q + rescale r F (y - s)) _ x
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hres.comp x hsub).const_add q
  exact hplaced.fderiv

/-- The Jacobian lower bound survives placing the local smoothing in a disk. -/
theorem jacobian2_placedVertexSmoothing_lower_bound
    {s : E2} {q : E3} {r δ : ℝ} (hr : r ≠ 0)
    {F : E2 → E3} (hF : Differentiable ℝ F)
    (hδ : ∀ y, δ ≤ jacobian2 F y) :
    ∀ x, δ ≤ jacobian2 (placedVertexSmoothing s q r F) x := by
  intro x
  rw [jacobian2, fderiv_placedVertexSmoothing hr hF]
  exact hδ _

/-- The uniform derivative bound also survives placement. -/
theorem norm_fderiv_placedVertexSmoothing_le
    {s : E2} {q : E3} {r C : ℝ} (hr : r ≠ 0)
    {F : E2 → E3} (hF : Differentiable ℝ F)
    (hC : ∀ y, ‖fderiv ℝ F y‖ ≤ C) :
    ∀ x, ‖fderiv ℝ (placedVertexSmoothing s q r F) x‖ ≤ C := by
  intro x
  rw [fderiv_placedVertexSmoothing hr hF]
  exact hC _

end BenBelgacemBennequin
