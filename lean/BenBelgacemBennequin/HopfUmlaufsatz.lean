import BenBelgacemBennequin.HopfSecantMap
import BenBelgacemBennequin.HalfPlaneAngle
import BenBelgacemBennequin.AngleIndex

/-!
# Hopf's Umlaufsatz

A closed regular C¹ plane curve which is injective on one period has
rotation index `1` or `-1`. Proof: base the curve at a lowest point, lift the
continuous secant map of Hopf's triangle (through a retraction of the plane)
to a real angle on the simply connected plane, and compare the increment
along the diagonal with the increments along the two legs, each of which
stays in a closed half-plane and contributes exactly `±π`.
-/

namespace BenBelgacemBennequin

open Set Filter Real
open scoped Topology

/-- Angle lift of a continuous unit field on a simply connected, locally
path-connected space. -/
theorem exists_continuous_angle_lift_of_simplyConnected {A : Type*}
    [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {q : A → E2} (hq : Continuous q) (hnorm : ∀ a, ‖q a‖ = 1) (a₀ : A) :
    ∃ φ : A → ℝ, Continuous φ ∧ ∀ a, angleDirection (φ a) = q a := by
  let Q : C(A, Circle) :=
    ⟨fun a => unitPlaneCircle (q a) (hnorm a),
      (continuous_planeToComplex.comp hq).subtype_mk (fun a =>
        (unitPlaneCircle (q a) (hnorm a)).property)⟩
  obtain ⟨φ, hφ, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts Q a₀
    (Complex.arg (Q a₀)) (Circle.exp_arg (Q a₀))
  refine ⟨φ, φ.continuous, fun a => ?_⟩
  apply planeToComplex_injective
  rw [planeToComplex_angleDirection]
  exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hφ.2 a)

/-- Clamp to `[0, P]`. -/
noncomputable def clampP (P x : ℝ) : ℝ := max 0 (min x P)

theorem continuous_clampP (P : ℝ) : Continuous (clampP P) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clampP_mem {P : ℝ} (hP : 0 ≤ P) (x : ℝ) : clampP P x ∈ Icc 0 P :=
  ⟨le_max_left _ _, max_le hP (min_le_right _ _)⟩

theorem clampP_of_mem {P x : ℝ} (hx : x ∈ Icc 0 P) : clampP P x = x := by
  simp [clampP, hx.1, hx.2]

/-- A retraction of the plane onto Hopf's triangle. -/
noncomputable def hopfRetract (P : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (min (clampP P q.1) (clampP P q.2), clampP P q.2)

theorem continuous_hopfRetract (P : ℝ) : Continuous (hopfRetract P) :=
  (((continuous_clampP P).comp continuous_fst).min
    ((continuous_clampP P).comp continuous_snd)).prodMk
    ((continuous_clampP P).comp continuous_snd)

theorem hopfRetract_mem {P : ℝ} (hP : 0 ≤ P) (q : ℝ × ℝ) :
    hopfRetract P q ∈ hopfTriangle P :=
  ⟨le_min (clampP_mem hP _).1 (clampP_mem hP _).1, min_le_right _ _, (clampP_mem hP _).2⟩

theorem hopfRetract_of_mem {P : ℝ} {q : ℝ × ℝ} (hq : q ∈ hopfTriangle P) :
    hopfRetract P q = q := by
  obtain ⟨h0, h1, h2⟩ := hq
  have hq1 : clampP P q.1 = q.1 := clampP_of_mem ⟨h0, h1.trans h2⟩
  have hq2 : clampP P q.2 = q.2 := clampP_of_mem ⟨h0.trans h1, h2⟩
  simp [hopfRetract, hq1, hq2, h1]

variable {f : ℝ → E2} {P : ℝ}

/-- Core case of the Umlaufsatz: the curve is based at a lowest point. -/
theorem hopf_umlaufsatz_of_lowest (hf : ContDiff ℝ 1 f) (hreg : ∀ t, deriv f t ≠ 0)
    (hP : 0 < P) (hp : Function.Periodic f P) (hinj : InjOn f (Ico 0 P))
    (hlow : ∀ t, f 0 1 ≤ f t 1) :
    HasAngleIncrement (normalizedVelocity f) P 1 ∨
      HasAngleIncrement (normalizedVelocity f) P (-1) := by
  -- horizontal unit tangent at the lowest point
  have hmin : IsLocalMin (fun t => f t 1) 0 := Filter.Eventually.of_forall hlow
  have hcoord : HasDerivAt (fun t => f t 1) (deriv f 0 1) 0 := by
    have hd := ((hf.differentiable one_ne_zero) 0).hasDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hd1 : deriv f 0 1 = 0 := hmin.hasDerivAt_eq_zero hcoord
  have hv1 : normalizedVelocity f 0 1 = 0 := by
    simp [normalizedVelocity, unitDirection, hd1]
  set ε := normalizedVelocity f 0 0 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by
    have hn := norm_normalizedVelocity hreg 0
    have hsq := norm_sq_plane (normalizedVelocity f 0)
    rw [hn, hv1] at hsq
    have h2 : (ε - 1) * (ε + 1) = 0 := by rw [hεdef]; nlinarith
    rcases mul_eq_zero.mp h2 with h | h
    · left; linarith
    · right; linarith
  have hvP : normalizedVelocity f P = normalizedVelocity f 0 := by
    simpa using periodic_normalizedVelocity hp 0
  have hfP : f P = f 0 := by simpa using hp 0
  -- the lift
  have hS := continuousOn_hopfSecant hf hreg hP hp hinj
  have hF : Continuous (fun q => hopfSecant f P (hopfRetract P q)) :=
    hS.comp_continuous (continuous_hopfRetract P) (hopfRetract_mem hP.le)
  obtain ⟨Φ, hΦ, hlift⟩ := exists_continuous_angle_lift_of_simplyConnected hF
    (fun q => norm_hopfSecant hreg hP hp hinj (hopfRetract_mem hP.le q)) (0, 0)
  have hΦT : ∀ q ∈ hopfTriangle P, angleDirection (Φ q) = hopfSecant f P q := by
    intro q hq
    rw [hlift, hopfRetract_of_mem hq]
  have hcos : ∀ q ∈ hopfTriangle P, cos (Φ q) = hopfSecant f P q 0 := by
    intro q hq; rw [← hΦT q hq, angleDirection_zero_coord]
  have hsin : ∀ q ∈ hopfTriangle P, sin (Φ q) = hopfSecant f P q 1 := by
    intro q hq; rw [← hΦT q hq, angleDirection_one_coord]
  have hT00 : ((0 : ℝ), (0 : ℝ)) ∈ hopfTriangle P := ⟨le_rfl, le_rfl, hP.le⟩
  have hT0P : ((0 : ℝ), P) ∈ hopfTriangle P := ⟨le_rfl, hP.le, le_rfl⟩
  have hTPP : (P, P) ∈ hopfTriangle P := ⟨hP.le, le_rfl, le_rfl⟩
  -- first leg: chords from the lowest point point upwards
  have hleg1 : Φ (0, P) - Φ (0, 0) = ε * π := by
    have hmem : ∀ t ∈ Icc (0 : ℝ) P, ((0 : ℝ), t) ∈ hopfTriangle P :=
      fun t ht => ⟨le_rfl, ht.1, ht.2⟩
    apply angle_increment_upper (φ := fun t => Φ (0, t)) hP.le
      (hΦ.comp (continuous_const.prodMk continuous_id)).continuousOn
    · intro t ht
      rw [hsin _ (hmem t ht)]
      by_cases h0 : (0 : ℝ) = t
      · subst h0; rw [hopfSecant_diag]; exact hv1.ge
      · by_cases hc : (0 : ℝ) = 0 ∧ t = P
        · rw [hc.2, hopfSecant_corner f hP]; simp [hv1]
        · rw [hopfSecant_off h0 hc]
          simp only [secantDirection, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by linarith [hlow t])
    · exact hε
    · show cos (Φ (0, 0)) = ε
      rw [hcos _ hT00, hopfSecant_diag]
    · show cos (Φ (0, P)) = -ε
      rw [hcos _ hT0P, hopfSecant_corner f hP]; simp [hεdef]
  -- second leg: chords towards the lowest point point downwards
  have hleg2 : Φ (P, P) - Φ (0, P) = ε * π := by
    have hmem : ∀ s ∈ Icc (0 : ℝ) P, (s, P) ∈ hopfTriangle P :=
      fun s hs => ⟨hs.1, hs.2, le_rfl⟩
    apply angle_increment_lower (φ := fun s => Φ (s, P)) hP.le
      (hΦ.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro s hs
      rw [hsin _ (hmem s hs)]
      by_cases hd : s = P
      · rw [hd, hopfSecant_diag, hvP]; exact hv1.le
      · by_cases hc : s = 0 ∧ P = P
        · rw [hc.1, hopfSecant_corner f hP]; simp [hv1]
        · rw [hopfSecant_off hd hc]
          simp only [secantDirection, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hfP]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
            (by linarith [hlow s])
    · exact hε
    · show cos (Φ (0, P)) = -ε
      rw [hcos _ hT0P, hopfSecant_corner f hP]; simp [hεdef]
    · show cos (Φ (P, P)) = ε
      rw [hcos _ hTPP, hopfSecant_diag, hvP]
  -- the diagonal lift agrees with a periodic tangent lift up to a constant
  obtain ⟨ψ, k, hψc, hψe, hψi⟩ := exists_periodic_angle_lift
    (continuous_normalizedVelocity hf hreg) (norm_normalizedVelocity hreg)
    (periodic_normalizedVelocity hp)
  have hdiagT : ∀ t, (clampP P t, clampP P t) ∈ hopfTriangle P := fun t =>
    ⟨(clampP_mem hP.le t).1, le_rfl, (clampP_mem hP.le t).2⟩
  obtain ⟨n, hn⟩ := angle_lifts_differ_by_constant
    (φ := fun t => ψ (clampP P t)) (ψ := fun t => Φ (clampP P t, clampP P t))
    (hψc.comp (continuous_clampP P))
    (hΦ.comp ((continuous_clampP P).prodMk (continuous_clampP P)))
    (fun t => by rw [hψe, hΦT _ (hdiagT t), hopfSecant_diag])
  have hc0 : clampP P 0 = 0 := clampP_of_mem ⟨le_rfl, hP.le⟩
  have hcP : clampP P P = P := clampP_of_mem ⟨hP.le, le_rfl⟩
  have hn0 := hn 0
  have hnP := hn P
  simp only [hc0, hcP] at hn0 hnP
  have hk : ψ P = ψ 0 + (k : ℝ) * (2 * π) := by simpa using hψi 0
  have hkε : (k : ℝ) = ε := by
    have : (k : ℝ) * (2 * π) = ε * (2 * π) := by linarith
    exact mul_right_cancel₀ (by positivity) this
  rcases hε with h | h
  · left
    have : k = 1 := by exact_mod_cast hkε.trans h
    exact this ▸ ⟨ψ, hψc, hψe, hψi⟩
  · right
    have : k = -1 := by exact_mod_cast hkε.trans h
    exact this ▸ ⟨ψ, hψc, hψe, hψi⟩

/-- A periodic function agrees with its value at the reduction modulo the
period. -/
theorem periodic_eq_toIcoMod {F : Type*} {g : ℝ → F} {P : ℝ} (hP : 0 < P)
    (hg : Function.Periodic g P) (z : ℝ) : g z = g (toIcoMod hP 0 z) := by
  conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hP 0 z]
  exact (hg.zsmul _) _

/-- Injectivity on one period survives a shift of the parameter. -/
theorem injOn_Ico_shift (hP : 0 < P) (hp : Function.Periodic f P)
    (hinj : InjOn f (Ico 0 P)) (t₀ : ℝ) :
    InjOn (fun t => f (t + t₀)) (Ico 0 P) := by
  intro x hx y hy hxy
  have hmod := fun z => toIcoMod_mem_Ico hP 0 z
  have hr : toIcoMod hP 0 (x + t₀) = toIcoMod hP 0 (y + t₀) := by
    apply hinj (by simpa using hmod (x + t₀)) (by simpa using hmod (y + t₀))
    rw [← periodic_eq_toIcoMod hP hp, ← periodic_eq_toIcoMod hP hp]
    exact hxy
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hP).mp hr
  have hyx : y - x = n * P := by
    have : y + t₀ - (x + t₀) = (n : ℝ) * P := by simpa [zsmul_eq_mul] using hn
    linarith
  have hlo : (-1 : ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hhi : (n : ℝ) < 1 := by
    by_contra h
    push Not at h
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hn0 : n = 0 := by
    have h1 : -1 < n := by exact_mod_cast hlo
    have h2 : n < 1 := by exact_mod_cast hhi
    omega
  rw [hn0] at hyx
  simp at hyx
  linarith

/-- **Hopf's Umlaufsatz.** A closed regular C¹ plane curve, injective on one
period, has rotation index `1` or `-1`. -/
theorem hopf_umlaufsatz (hf : ContDiff ℝ 1 f) (hreg : ∀ t, deriv f t ≠ 0)
    (hP : 0 < P) (hp : Function.Periodic f P) (hinj : InjOn f (Ico 0 P)) :
    HasAngleIncrement (normalizedVelocity f) P 1 ∨
      HasAngleIncrement (normalizedVelocity f) P (-1) := by
  -- a lowest point
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hP.le) ((continuous_apply 1).comp
      ((PiLp.continuous_ofLp 2 _).comp hf.continuous)).continuousOn
  have hlow : ∀ t, f t₀ 1 ≤ f t 1 := by
    intro t
    rw [periodic_eq_toIcoMod hP hp t]
    have hm := toIcoMod_mem_Ico hP 0 t
    exact hmin ⟨by simpa using hm.1, by simpa using hm.2.le⟩
  -- the shifted curve
  set g : ℝ → E2 := fun t => f (t + t₀) with hgdef
  have hderiv : ∀ t, deriv g t = deriv f (t + t₀) := fun t =>
    deriv_comp_add_const (f := f) (a := t₀) (x := t)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.add contDiff_const)
  have hgreg : ∀ t, deriv g t ≠ 0 := fun t => by rw [hderiv]; exact hreg _
  have hgp : Function.Periodic g P := fun t => by
    simp only [hgdef, add_right_comm t P t₀]; exact hp _
  have hglow : ∀ t, g 0 1 ≤ g t 1 := fun t => by simpa [hgdef] using hlow (t + t₀)
  have hnv : ∀ t, normalizedVelocity g t = normalizedVelocity f (t + t₀) := fun t => by
    simp only [normalizedVelocity, hderiv]
  have htransfer : ∀ k : ℤ, HasAngleIncrement (normalizedVelocity g) P k →
      HasAngleIncrement (normalizedVelocity f) P k := by
    rintro k ⟨φ, hφc, hφe, hφi⟩
    refine ⟨fun t => φ (t - t₀), hφc.comp (continuous_id.sub continuous_const),
      fun t => ?_, fun t => ?_⟩
    · simp only; rw [hφe, hnv, sub_add_cancel]
    · simp only; rw [show t + P - t₀ = (t - t₀) + P by ring, hφi]
  rcases hopf_umlaufsatz_of_lowest hg hgreg hP hgp (injOn_Ico_shift hP hp hinj t₀)
    hglow with h | h
  · exact Or.inl (htransfer 1 h)
  · exact Or.inr (htransfer (-1) h)

end BenBelgacemBennequin
