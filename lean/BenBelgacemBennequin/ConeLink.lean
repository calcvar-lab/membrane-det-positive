import BenBelgacemBennequin.RadialLift

/-!
# The spherical link of a locally injective cone

Local injectivity at the origin and positive homogeneity imply global
injectivity. Radial normalization then gives an injective unit-sphere
link. These hypotheses are proved here from the original cone, rather
than supplied separately to the topological step.
-/

namespace BenBelgacemBennequin

open Set

theorem homogeneous_map_zero {f : E2 → E3}
    (hf : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x) : f 0 = 0 := by
  have h := hf 2 (by norm_num) 0
  simp only [smul_zero, two_smul] at h
  exact add_eq_left.mp h.symm

/-- A homogeneous map injective on one ball about its vertex is
injective on the whole parameter plane. -/
theorem homogeneous_injective_of_injOn_ball {f : E2 → E3}
    (hf : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    {r : ℝ} (hr : 0 < r) (hinj : InjOn f (Metric.ball 0 r)) : Function.Injective f := by
  intro x y hxy
  let d := ‖x‖ + ‖y‖ + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let a := r / d
  have ha : 0 < a := div_pos hr hd
  have had : a * d = r := by dsimp [a]; field_simp
  have hxb : a • x ∈ Metric.ball (0 : E2) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul_of_nonneg ha.le]
    calc
      a * ‖x‖ < a * d := mul_lt_mul_of_pos_left (by dsimp [d]; linarith [norm_nonneg y]) ha
      _ = r := had
  have hyb : a • y ∈ Metric.ball (0 : E2) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul_of_nonneg ha.le]
    calc
      a * ‖y‖ < a * d := mul_lt_mul_of_pos_left (by dsimp [d]; linarith [norm_nonneg x]) ha
      _ = r := had
  have heq : f (a • x) = f (a • y) := by rw [hf a ha, hf a ha, hxy]
  exact (smul_right_injective E2 ha.ne') (hinj hxb hyb heq)

theorem homogeneous_ne_zero_of_injective {f : E2 → E3}
    (hf : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    (hinj : Function.Injective f) {x : E2} (hx : x ≠ 0) : f x ≠ 0 := by
  intro hz
  apply hx
  apply hinj
  rw [hz, homogeneous_map_zero hf]

theorem unitDirection_smul_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) {a : ℝ} (ha : 0 < a) : unitDirection (a • x) = unitDirection x := by
  simp [unitDirection, norm_smul_of_nonneg ha.le, smul_smul, mul_inv_rev, ha.ne']

/-- Normalized image of a source ray. -/
noncomputable def normalizedCone (f : E2 → E3) (x : E2) : E3 := unitDirection (f x)

theorem normalizedCone_degree_zero {f : E2 → E3}
    (hf : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    {a : ℝ} (ha : 0 < a) (x : E2) : normalizedCone f (a • x) = normalizedCone f x := by
  unfold normalizedCone
  rw [hf a ha, unitDirection_smul_pos _ ha]

theorem norm_normalizedCone {f : E2 → E3}
    (hf : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    (hinj : Function.Injective f) {x : E2} (hx : x ≠ 0) : ‖normalizedCone f x‖ = 1 :=
  norm_unitDirection (homogeneous_ne_zero_of_injective hf hinj hx)

set_option maxHeartbeats 1000000 in
/-- The normalized cone is injective when restricted to the unit source
circle, even though it is constant along positive rays. -/
theorem normalizedCone_injOn_sphere {f : E2 → E3}
    (hf : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    (hinj : Function.Injective f) : InjOn (normalizedCone f) (Metric.sphere 0 1) := by
  intro x hx y hy hnorm
  have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hyn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hxn
  have hy0 : y ≠ 0 := by intro hz; simp [hz] at hyn
  have hfx := homogeneous_ne_zero_of_injective hf hinj hx0
  have hfy := homogeneous_ne_zero_of_injective hf hinj hy0
  have hpx : 0 < ‖f x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hfx)
  have hpy : 0 < ‖f y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hfy)
  have heq : ‖f x‖⁻¹ • x = ‖f y‖⁻¹ • y := by
    apply hinj
    rw [hf _ hpx, hf _ hpy]
    exact hnorm
  have hlength : ‖f x‖⁻¹ = ‖f y‖⁻¹ := by
    have h := congrArg norm heq
    simpa only [norm_smul_of_nonneg hpx.le, norm_smul_of_nonneg hpy.le,
      hxn, hyn, mul_one] using h
  rw [hlength] at heq
  exact (smul_right_injective E2 hpy.ne') heq

theorem contDiffAt_normalizedCone {f : E2 → E3} {x : E2}
    (hfx : f x ≠ 0) (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (normalizedCone f) x := by
  exact ((hf.norm ℝ hfx).inv (norm_ne_zero_iff.mpr hfx)).smul hf

set_option maxHeartbeats 1000000 in
/-- Rank two of the original cone implies regularity of its normalized
link. No angular nondegeneracy is assumed separately. -/
theorem normalizedCone_angular_ne_zero {f : E2 → E3}
    (hhom : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    {x : E2} (hx : x ≠ 0) (hfx : f x ≠ 0) (hf : ContDiffAt ℝ 1 f x)
    (hJ : 0 < jacobian2 f x) :
    fderiv ℝ (normalizedCone f) x (quarterTurn x) ≠ 0 := by
  have hcross : cross (f x) (fderiv ℝ f x (quarterTurn x)) ≠ 0 := by
    have harea : areaVector (fderiv ℝ f x) ≠ 0 := norm_pos_iff.mp hJ
    have hr := (areaVector_ne_zero_iff_radial_frame (fderiv ℝ f x) hx).mp harea
    rwa [euler_identity hhom (hf.differentiableAt one_ne_zero).hasFDerivAt] at hr
  let a : E2 → ℝ := fun y => ‖f y‖⁻¹
  have ha : ContDiffAt ℝ 1 a x := (hf.norm ℝ hfx).inv (norm_ne_zero_iff.mpr hfx)
  have hprod := (ha.differentiableAt one_ne_zero).hasFDerivAt.smul
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hderiv : fderiv ℝ (normalizedCone f) x =
      a x • fderiv ℝ f x + (fderiv ℝ a x).smulRight (f x) := hprod.fderiv
  have hnormcross : cross (normalizedCone f x)
      (fderiv ℝ (normalizedCone f) x (quarterTurn x)) ≠ 0 := by
    rw [hderiv]
    change cross (a x • f x)
      ((a x • fderiv ℝ f x + (fderiv ℝ a x).smulRight (f x)) (quarterTurn x)) ≠ 0
    rw [cross_smul_spatial_update]
    exact smul_ne_zero (pow_ne_zero 2 (inv_ne_zero (norm_ne_zero_iff.mpr hfx))) hcross
  intro hz
  exact hnormcross (by rw [hz, cross_zero_right])

/-- A regular embedded link, represented by its degree-zero extension
to the punctured parameter plane. This is the exact input needed for the
remaining topological construction. -/
structure EmbeddedSphericalLink where
  map : E2 → E3
  degree_zero : ∀ a : ℝ, 0 < a → ∀ x, map (a • x) = map x
  contDiff : ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 map x
  norm_eq_one : ∀ x : E2, x ≠ 0 → ‖map x‖ = 1
  angular_regular : ∀ x : E2, x ≠ 0 → fderiv ℝ map x (quarterTurn x) ≠ 0
  injective_on_circle : InjOn map (Metric.sphere 0 1)

/-- Package the spherical link using only the cone's original
homogeneity, local injectivity, C¹ regularity and rank-two hypotheses. -/
noncomputable def embeddedSphericalLinkOfCone {f : E2 → E3}
    (hhom : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    (hC1 : ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hJ : ∀ x : E2, x ≠ 0 → 0 < jacobian2 f x)
    {r : ℝ} (hr : 0 < r) (hinj : InjOn f (Metric.ball 0 r)) : EmbeddedSphericalLink := by
  have hglobal := homogeneous_injective_of_injOn_ball hhom hr hinj
  have hne := fun x hx => homogeneous_ne_zero_of_injective hhom hglobal (x := x) hx
  exact {
    map := normalizedCone f
    degree_zero := fun a ha x => normalizedCone_degree_zero hhom ha x
    contDiff := fun x hx => contDiffAt_normalizedCone (hne x hx) (hC1 x hx)
    norm_eq_one := fun x hx => norm_normalizedCone hhom hglobal hx
    angular_regular := fun x hx => normalizedCone_angular_ne_zero hhom hx (hne x hx)
      (hC1 x hx) (hJ x hx)
    injective_on_circle := normalizedCone_injOn_sphere hhom hglobal
  }

@[simp] theorem embeddedSphericalLinkOfCone_map {f : E2 → E3}
    (hhom : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    (hC1 : ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hJ : ∀ x : E2, x ≠ 0 → 0 < jacobian2 f x)
    {r : ℝ} (hr : 0 < r) (hinj : InjOn f (Metric.ball 0 r)) (x : E2) :
    (embeddedSphericalLinkOfCone hhom hC1 hJ hr hinj).map x = normalizedCone f x := rfl

end BenBelgacemBennequin
