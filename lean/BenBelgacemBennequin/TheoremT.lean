import BenBelgacemBennequin.StationaryFamilies
import BenBelgacemBennequin.StereoExplicit
import BenBelgacemBennequin.SphericalCurveBridge
import BenBelgacemBennequin.PlaneCurveClassification
import BenBelgacemBennequin.SphericalCurveAvoidance

/-!
# The spherical homotopy statement (T)

Every embedded spherical link is the end of a spherical regular homotopy
starting at the equator. Following the note: rotate a point off the curve to
the north pole, project stereographically, apply Hopf + Whitney–Graustein in
the plane, come back with the inverse projection, correct the orientation by
a half-turn if needed, concatenate the stationary pieces and reverse time.
-/

namespace BenBelgacemBennequin

open Set Real Matrix

noncomputable section

/-- The equator curve. -/
def equator (θ : ℝ) : E3 := WithLp.toLp 2 ![cos θ, sin θ, 0]

/-- The standard inclusion of the plane as the horizontal plane. -/
def equatorInclusion : E2 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }

theorem equatorInclusion_apply (x : E2) : equatorInclusion x = WithLp.toLp 2 ![x 0, x 1, 0] :=
  rfl

/-- Slice condition for spherical loops. -/
def SphereLoop (c : ℝ → E3) : Prop :=
  Function.Periodic c (2 * π) ∧ (∀ θ, ‖c θ‖ = 1) ∧ ∀ θ, deriv c θ ≠ 0

/-- Matrix action as a continuous linear map. -/
def rotCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotApply A
      map_add' := fun x y => by simp [rotApply, mulVec_add]
      map_smul' := fun a x => by simp [rotApply, mulVec_smul] }

theorem rotCLM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : rotCLM A x = rotApply A x := rfl

theorem orth_of_SO3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A ∈ specialOrthogonalGroup (Fin 3) ℝ) : A ∈ orthogonalGroup (Fin 3) ℝ :=
  (mem_specialOrthogonalGroup_iff.mp h).1

/-- Rotating a spherical loop by an orthogonal matrix gives a spherical loop. -/
theorem sphereLoop_rot {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ orthogonalGroup (Fin 3) ℝ)
    {c : ℝ → E3} (hc : ContDiff ℝ 1 c) (hS : SphereLoop c) :
    SphereLoop (fun θ => rotApply A (c θ)) := by
  obtain ⟨hp, hn, hr⟩ := hS
  refine ⟨fun θ => by simp only [hp θ], fun θ => by rw [norm_rotApply hA, hn], fun θ => ?_⟩
  have hd : HasDerivAt (fun θ => rotApply A (c θ)) (rotApply A (deriv c θ)) θ := by
    exact (rotCLM A).hasFDerivAt.comp_hasDerivAt θ
      ((hc.differentiable one_ne_zero θ).hasDerivAt)
  rw [hd.deriv]
  intro h0
  have := norm_rotApply hA (deriv c θ)
  rw [h0, norm_zero] at this
  exact hr θ (norm_eq_zero.mp this.symm)

theorem eq_northPole_of_sphere {x : E3} (hx : ‖x‖ = 1) (h2 : x 2 = 1) : x = northPole := by
  have hs := norm_sq_E3 x
  rw [hx, h2] at hs
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i; fin_cases i <;> simp [northPole, h0, h1, h2]

theorem rotApply_injective {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ orthogonalGroup (Fin 3) ℝ)
    {x y : E3} (h : rotApply A x = rotApply A y) : x = y := by
  have h' : rotCLM A (x - y) = 0 := by rw [map_sub, rotCLM_apply, rotCLM_apply, h, sub_self]
  have := norm_rotApply hA (x - y)
  rw [← rotCLM_apply, h', norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)

theorem stereoInv_angleDirection (a : ℝ) : stereoInv (angleDirection a) = equator a := by
  rw [stereoInv_of_norm_one (by simp)]
  simp [equator]

theorem norm_equator (θ : ℝ) : ‖equator θ‖ = 1 := by
  rw [← stereoInv_angleDirection]; exact norm_stereoInv _

theorem rotX_pi_equator_neg (θ : ℝ) : rotApply (rotX (π * 1)) (equator (-θ)) = equator θ := by
  have := halfTurn_path.2.2.2 θ
  simpa [equator, cos_neg, sin_neg] using this

/-- The link curve of an embedded spherical link. -/
def linkCurve (L : EmbeddedSphericalLink) (θ : ℝ) : E3 := L.map (angleDirection θ)

theorem angleDirection_ne_zero (a : ℝ) : angleDirection a ≠ 0 := fun h => by
  have := norm_angleDirection a; rw [h, norm_zero] at this; exact zero_ne_one this

theorem quarterTurn_angleDirection (a : ℝ) :
    quarterTurn (angleDirection a) = angleDirection (a + π / 2) := by
  ext i; fin_cases i <;> simp [cos_add_pi_div_two, sin_add_pi_div_two]

theorem contDiff_linkCurve (L : EmbeddedSphericalLink) : ContDiff ℝ 1 (linkCurve L) :=
  contDiff_iff_contDiffAt.mpr fun θ =>
    (L.contDiff _ (angleDirection_ne_zero θ)).comp θ contDiff_angleDirection.contDiffAt

theorem linkCurve_sphereLoop (L : EmbeddedSphericalLink) : SphereLoop (linkCurve L) := by
  refine ⟨fun θ => ?_, fun θ => L.norm_eq_one _ (angleDirection_ne_zero θ), fun θ => ?_⟩
  · simp only [linkCurve]
    congr 1
    exact (angleDirection_eq_iff_exp_eq _ _).mpr (Circle.exp_eq_exp.mpr ⟨1, by ring⟩)
  · have hd := ((L.contDiff _ (angleDirection_ne_zero θ)).differentiableAt one_ne_zero
      ).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_angleDirection θ)
    rw [show linkCurve L = L.map ∘ angleDirection from rfl, hd.deriv,
      ← quarterTurn_angleDirection]
    exact L.angular_regular _ (angleDirection_ne_zero θ)

theorem linkCurve_injOn (L : EmbeddedSphericalLink) : InjOn (linkCurve L) (Ico 0 (2 * π)) := by
  intro a ha b hb h
  have hs : ∀ c, angleDirection c ∈ Metric.sphere (0 : E2) 1 := fun c => by
    simp [norm_angleDirection]
  have he := L.injective_on_circle (hs a) (hs b) h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp ((angleDirection_eq_iff_exp_eq a b).mp he)
  have hlo : (-1 : ℝ) < k := by
    by_contra hc; push Not at hc; nlinarith [ha.1, ha.2, hb.1, hb.2, pi_pos]
  have hhi : (k : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith [ha.1, ha.2, hb.1, hb.2, pi_pos]
  have hk0 : k = 0 := by
    have h1 : -1 < k := by exact_mod_cast hlo
    have h2 : k < 1 := by exact_mod_cast hhi
    omega
  rw [hk, hk0]; simp

theorem contDiff_rot_family_comp {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, ContDiff ℝ 1 (fun t => M t i j)) {c : ℝ → E3} (hc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ => rotApply (M q.1) (c q.2)) :=
  (contDiff_rotApply_family hM).comp (contDiff_fst.prodMk (hc.comp contDiff_snd))

theorem equator_eq (θ : ℝ) : equator θ = stereoInv (angleDirection θ) :=
  (stereoInv_angleDirection θ).symm

theorem contDiff_equator : ContDiff ℝ 1 equator := by
  rw [show equator = stereoInv ∘ angleDirection from funext equator_eq]
  exact contDiff_stereoInv.comp contDiff_angleDirection

theorem sphereLoop_equator_neg : SphereLoop (fun θ => equator (-θ)) := by
  refine ⟨fun θ => ?_, fun θ => norm_equator _, fun θ => ?_⟩
  · simp only
    rw [show -(θ + 2 * π) = -θ - 2 * π by ring]
    simp [equator, cos_sub_two_pi, sin_sub_two_pi]
  · simp only [equator_eq]
    apply stereoInv_curve_regular
    · exact (contDiff_angleDirection.comp contDiff_neg).differentiable one_ne_zero θ
    · have hd := (hasDerivAt_angleDirection (-θ)).scomp θ (hasDerivAt_neg θ)
      rw [show (fun t => angleDirection (-t)) = angleDirection ∘ Neg.neg from rfl, hd.deriv]
      simp only [neg_one_smul, ne_eq, neg_eq_zero]
      exact angleDirection_ne_zero _

/-- **(T)** Every embedded spherical link is the end of a spherical regular
homotopy starting at the equator. -/
theorem exists_spherical_regular_homotopy (L : EmbeddedSphericalLink) :
    ∃ Q : SphericalRegularHomotopy,
      (∀ x : E2, x ≠ 0 → Q.map (0, x) = ‖x‖⁻¹ • equatorInclusion x) ∧
      (∀ x : E2, x ≠ 0 → Q.map (1, x) = L.map x) := by
  have hτ : (0 : ℝ) < 2 * π := by positivity
  set γ := linkCurve L with hγdef
  have hγc := contDiff_linkCurve L
  have hγS := linkCurve_sphereLoop L
  have hγi := linkCurve_injOn L
  -- Step 1: a point off the curve, rotated to the north pole
  obtain ⟨p, hpS, hpR⟩ :=
    exists_unitSphere_point_not_mem_range_periodic_C1 hγc hτ hγS.1 hγS.2.1
  have hp1 : ‖p‖ = 1 := by simpa using hpS
  obtain ⟨M, hMSO, hMc, hM0, hM1⟩ := exists_rotation_path_to_north hp1
  let K1 : ℝ × ℝ → E3 := fun q => rotApply (M q.1) (γ q.2)
  have hK1 : ContDiff ℝ 1 K1 := contDiff_rot_family_comp (hMc 1) hγc
  have hK1S : ∀ s ∈ Icc (0 : ℝ) 1, SphereLoop (fun θ => K1 (s, θ)) :=
    fun s _ => sphereLoop_rot (A := M s) (c := γ) (orth_of_SO3 (hMSO s)) hγc hγS
  have P1 := isStationaryHomotopy_of_reparam hK1 hK1S
  have e0 : (fun θ => K1 (0, θ)) = γ := by funext θ; simp [K1, hM0]
  rw [e0] at P1
  set δ : ℝ → E3 := fun θ => K1 (1, θ) with hδdef
  have hRo := orth_of_SO3 (hMSO 1)
  have hδS : SphereLoop δ := hK1S 1 ⟨zero_le_one, le_rfl⟩
  have hδc : ContDiff ℝ 1 δ := (rotCLM (M 1)).contDiff.comp hγc
  have hδN : ∀ θ, δ θ 2 ≠ 1 := by
    intro θ h
    have hN := eq_northPole_of_sphere (hδS.2.1 θ) h
    rw [← hM1] at hN
    exact hpR ⟨θ, rotApply_injective hRo hN⟩
  -- Step 2: stereographic projection to a simple closed plane curve
  let c : ℝ → E2 := fun θ => stereo (δ θ)
  have hcc : ContDiff ℝ 1 c := contDiff_iff_contDiffAt.mpr fun θ =>
    (contDiffAt_stereo (hδN θ)).comp θ hδc.contDiffAt
  have hcr : ∀ θ, deriv c θ ≠ 0 := fun θ =>
    stereo_curve_regular (hδc.differentiable one_ne_zero θ) hδS.2.1 hδN (hδS.2.2 θ)
  have hcp : Function.Periodic c (2 * π) := fun θ => by simp only [c, hδS.1 θ]
  have hci : InjOn c (Ico 0 (2 * π)) := by
    intro a ha b hb h
    have hab := stereo_injOn (hδS.2.1 a) (hδS.2.1 b) (hδN a) (hδN b) h
    exact hγi ha hb (rotApply_injective hRo hab)
  obtain ⟨ε, hε, G2, η, hη, hG2, hG2s, hG2e, hG2r, hG2p⟩ :=
    exists_regular_homotopy_to_circle hcc hcr hτ hcp hci
  -- back to the sphere
  have hcirc : ∀ θ, stereoInv (circleCurve (2 * π) ε θ) = equator (ε * θ) := by
    intro θ
    rw [← stereoInv_angleDirection]
    congr 1
    simp [circleCurve, div_self (ne_of_gt hτ)]
  have P2 : IsStationaryHomotopy SphereLoop (fun q => stereoInv (G2 q)) δ
      (fun θ => equator (ε * θ)) := by
    refine ⟨contDiff_stereoInv.comp hG2, ⟨η, hη, fun s hs θ => ?_, fun s hs θ => ?_⟩,
      fun s hs => ⟨fun θ => ?_, fun θ => norm_stereoInv _, fun θ => ?_⟩⟩
    · simp only; rw [hG2s s hs θ]; exact stereoInv_stereo (hδS.2.1 θ) (hδN θ)
    · simp only; rw [hG2e s hs θ, hcirc]
    · simp only [hG2p s θ]
    · exact stereoInv_curve_regular
        ((hG2.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero θ)
        (hG2r s hs θ)
  -- Step 3: orientation, then concatenation
  have hTot : ∃ G : ℝ × ℝ → E3, IsStationaryHomotopy SphereLoop G γ equator := by
    rcases hε with rfl | rfl
    · have e1 : (fun θ => equator (((1 : ℤ) : ℝ) * θ)) = equator := by funext θ; simp
      rw [e1] at P2
      exact ⟨_, P1.concat P2⟩
    · have e1 : (fun θ => equator (((-1 : ℤ) : ℝ) * θ)) = fun θ => equator (-θ) := by
        funext θ; simp
      rw [e1] at P2
      let K4 : ℝ × ℝ → E3 := fun q => rotApply (rotX (π * q.1)) (equator (-q.2))
      have hK4 : ContDiff ℝ 1 K4 :=
        contDiff_rot_family_comp (M := fun t => rotX (π * t)) (contDiff_rotX_family π)
          (c := fun θ => equator (-θ)) (contDiff_equator.comp contDiff_neg)
      have hK4S : ∀ s ∈ Icc (0 : ℝ) 1, SphereLoop (fun θ => K4 (s, θ)) := fun s _ =>
        sphereLoop_rot (A := rotX (π * s)) (c := fun θ => equator (-θ))
          (orth_of_SO3 (rotX_mem (π * s))) (contDiff_equator.comp contDiff_neg)
          sphereLoop_equator_neg
      have P3 := isStationaryHomotopy_of_reparam hK4 hK4S
      have e2 : (fun θ => K4 (0, θ)) = fun θ => equator (-θ) := by
        funext θ; simp [K4, rotX_zero]
      have e3 : (fun θ => K4 (1, θ)) = equator := by
        funext θ; exact rotX_pi_equator_neg θ
      rw [e2, e3] at P3
      exact ⟨_, (P1.concat P2).concat P3⟩
  obtain ⟨G, hG⟩ := hTot
  -- Step 4: reverse time and package
  have hR := hG.reverse
  set G' : ℝ × ℝ → E3 := fun q => G (1 - q.1, q.2) with hG'def
  obtain ⟨hGc, ⟨μ, hμ, h0, h1⟩, hGS⟩ := hR
  have hper : ∀ t θ, G' (t, θ + 2 * π) = G' (t, θ) := by
    intro t θ
    obtain ⟨s', hs', heq⟩ := hG.reverse.slice_mem t
    have hl := (hGS s' hs').1 θ
    have h := congrFun heq
    simp only at h hl
    show G (1 - t, θ + 2 * π) = G (1 - t, θ)
    rw [h (θ + 2 * π), h θ]; exact hl
  refine ⟨{ map := coneOfFamily G'
            degree_zero := fun a ha t x => coneOfFamily_degree_zero G' ha t x
            contDiff := fun t _ x hx => contDiffAt_coneOfFamily hGc hper hx
            norm_eq_one := fun t ht x _ => (hGS t ht).2.1 _
            angular_regular := fun t ht x hx => by
              rw [angularDerivative_coneOfFamily hGc hper hx]; exact (hGS t ht).2.2 _ },
    fun x hx => ?_, fun x hx => ?_⟩
  · change G' (0, angleOf x) = _
    rw [h0 0 hμ.le]
    have ha := angleDirection_angleOf hx
    have c0 := congrArg (fun v : E2 => v 0) ha
    have c1 := congrArg (fun v : E2 => v 1) ha
    simp only [angleDirection_zero_coord, angleDirection_one_coord, PiLp.smul_apply,
      smul_eq_mul] at c0 c1
    ext i; fin_cases i <;> simp [equator, equatorInclusion_apply, c0, c1]
  · change G' (1, angleOf x) = _
    rw [h1 1 (by linarith)]
    simp only [hγdef, linkCurve]
    rw [angleDirection_angleOf hx, L.degree_zero _ (inv_pos.mpr (norm_pos_iff.mpr hx))]

end

end BenBelgacemBennequin
