import BenBelgacemBennequin.IntroClassical

/-!
# Chapter 2: reusable plane relaxation results

The dimension is fixed to `m = 3`, `N = 2`, the only case needed by the membrane
application. Classical inputs are named in `IntroClassical`; the relaxation identities
below are derived from the project recovery and lower-semicontinuity theorems.
-/

namespace BenBelgacemBennequin

open MeasureTheory Filter Topology Homogenization
open scoped ENNReal NNReal

noncomputable section

variable {m N : ℕ}

/-- A globally rank-one-convex function in Homogenization's normalized-vector convention is
rank-one convex in the article's covector convention. -/
theorem isRankOneConvex_of_rankOneConvexOn_univ
    {m N : ℕ} {f : Mat m N → ℝ≥0∞}
    (hf : Homogenization.RankOneConvexOn Set.univ f) : IsRankOneConvex f := by
  intro F a b t ht0 ht1
  have hweighted (x : ℝ≥0∞) :
      x ≤ ENNReal.ofReal t * x + ENNReal.ofReal (1 - t) * x := by
    have hc : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ t) (by linarith : 0 ≤ 1 - t)]
      norm_num
    rw [← add_mul, hc, one_mul]
  by_cases ha : a = 0
  · subst a
    simpa [rankOne] using hweighted (f F)
  by_cases hb : b = 0
  · subst b
    simpa [rankOne] using hweighted (f F)
  let bv : Sp N := fun j => b (Pi.single j 1)
  have hbv : bv ≠ 0 := by
    intro hz
    apply hb
    ext x
    have hx : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Sp N) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hzj : ∀ j, b (Pi.single j 1) = 0 := by
      intro j
      have := congrFun hz j
      simpa [bv] using this
    have hbx : b x = 0 := by
      rw [hx]
      simp [map_sum, hzj]
    exact hbx
  let ν : Sp N := ‖bv‖⁻¹ • bv
  have hν : ‖ν‖ = 1 := by
    change ‖‖bv‖⁻¹ • bv‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hbv)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hbv)
  have hscale : ‖bv‖ • ν = bv := by
    change ‖bv‖ • (‖bv‖⁻¹ • bv) = bv
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hbv), one_smul]
  have hrank0 : rankOne a b = Homogenization.rankOne a bv := by
    symm
    exact Homogenization.rankOne_eq_smulRight a bv b (by intro j; rfl)
  have hcoeff : ∀ j, (‖bv‖⁻¹ • b) (Pi.single j 1) = ν j := by
    intro j
    simp [ν, bv, smul_eq_mul]
  have hrank : rankOne a b = ‖bv‖ • Homogenization.rankOne a ν := by
    calc
      rankOne a b = b.smulRight a := rfl
      _ = ‖bv‖ • ((‖bv‖⁻¹ • b).smulRight a) := by
        ext x i
        change b x * a i = ‖bv‖ * ((‖bv‖⁻¹ * b x) * a i)
        field_simp [norm_ne_zero_iff.mpr hbv]
      _ = ‖bv‖ • Homogenization.rankOne a ν := by
        rw [← Homogenization.rankOne_eq_smulRight a ν (‖bv‖⁻¹ • b) hcoeff]
  have ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have h := hf (F + (t : ℝ) • rankOne a b) (Set.mem_univ _) a ha ν hν
    (‖bv‖) t ht
  have hD : ‖bv‖ • Homogenization.rankOne a ν = rankOne a b := by
    calc
      ‖bv‖ • Homogenization.rankOne a ν =
          Homogenization.rankOne a (‖bv‖ • ν) := by
        unfold Homogenization.rankOne
        apply (Homogenization.matCoordEquiv m N).injective
        funext ij
        simp [smul_eq_mul]
        ring
      _ = Homogenization.rankOne a bv := congrArg (Homogenization.rankOne a) hscale
      _ = rankOne a b := hrank0.symm
  have hplus : F + t • rankOne a b +
      ((1 - t) * ‖bv‖) • Homogenization.rankOne a ν = F + rankOne a b := by
    calc
      _ = F + t • rankOne a b +
          (1 - t) • (‖bv‖ • Homogenization.rankOne a ν) := by rw [← smul_smul]
      _ = F + t • rankOne a b + (1 - t) • rankOne a b := by rw [hD]
      _ = _ := by module
  have hminus : F + t • rankOne a b -
      (t * ‖bv‖) • Homogenization.rankOne a ν = F := by
    calc
      _ = F + t • rankOne a b - t • (‖bv‖ • Homogenization.rankOne a ν) := by
        rw [← smul_smul]
      _ = F + t • rankOne a b - t • rankOne a b := by rw [hD]
      _ = _ := by module
  rw [hplus, hminus] at h
  simpa [ENNReal.ofReal_one, mul_comm] using h

/-- The cited Fonseca cell-envelope proposition, at a bounded open cell with null frontier.
The first clause is the domain-independent cell formula; the remaining clauses are its
rank-one-convexity, continuity, and quasiconvexity consequences. -/
theorem fonsecaProperties_of_cited
    {m N : ℕ} {W : Mat m N → ℝ≥0∞}
    (D : Set (Sp N)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDn : D.Nonempty) (hDf : volume (frontier D) = 0) :
    (∀ F : Mat m N,
      ZW W F = ⨅ φ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
        (volume D)⁻¹ * ∫⁻ x in D, W (F + fderiv ℝ φ x)) ∧
    (∀ F : Mat m N, ∀ φ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
      ZW W F ≤ (volume D)⁻¹ * ∫⁻ x in D, W (F + fderiv ℝ φ x)) ∧
    ((∀ F : Mat m N, ZW W F ≠ ⊤) → IsRankOneConvex (ZW W)) ∧
    ((∀ F : Mat m N, ZW W F ≠ ⊤) → Continuous (ZW W)) ∧
    (∀ F : Mat m N, ∀ φ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
      ZW W F ≤ (volume D)⁻¹ * ∫⁻ x in D, ZW W (F + fderiv ℝ φ x)) := by
  have hD0 : volume D ≠ 0 := ne_of_gt (volume_pos_of_isOpen_nonempty hDo hDn)
  have hDtop : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hinv0 : (volume D)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hDtop
  have hinvTop : (volume D)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hD0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F
    have hdomain := Homogenization.aff0_domainIndependence W hDo hDb hDn hDf F
    have hdomain' :
        (volume D)⁻¹ *
            (⨅ φ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
              ∫⁻ x in D, W (F + fderiv ℝ φ x)) = Homogenization.Zaff W F := by
      simpa only [Homogenization.Yt] using hdomain
    have hdomain'' := hdomain'
    simp_rw [ENNReal.mul_iInf_of_ne hinv0 hinvTop] at hdomain''
    calc
      ZW W F = Homogenization.Zaff W F :=
        (congrFun (Zaff_eq_ZW W) F).symm
      _ = _ := hdomain''.symm
  · intro F φ hφ
    calc
      ZW W F =
          ⨅ ψ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
            (volume D)⁻¹ * ∫⁻ x in D, W (F + fderiv ℝ ψ x) := by
        have hdomain := Homogenization.aff0_domainIndependence W hDo hDb hDn hDf F
        have hdomain' :
            (volume D)⁻¹ *
                (⨅ ψ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
                  ∫⁻ x in D, W (F + fderiv ℝ ψ x)) = Homogenization.Zaff W F := by
          simpa only [Homogenization.Yt] using hdomain
        have hdomain'' := hdomain'
        simp_rw [ENNReal.mul_iInf_of_ne hinv0 hinvTop] at hdomain''
        calc
          ZW W F = Homogenization.Zaff W F :=
            (congrFun (Zaff_eq_ZW W) F).symm
          _ = _ := hdomain''.symm
      _ ≤ (volume D)⁻¹ * ∫⁻ x in D, W (F + fderiv ℝ φ x) :=
        iInf_le_of_le φ (iInf_le_of_le hφ le_rfl)
  · intro hfinite
    have hZafffinite (F : Mat m N) : Homogenization.Zaff W F ≠ ⊤ := by
      rw [congrFun (Zaff_eq_ZW W) F]
      exact hfinite F
    have hdom : Homogenization.dom (Homogenization.Zaff W) = Set.univ := by
      ext F
      simp only [Homogenization.dom, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_top_iff_ne_top.mpr (hZafffinite F)
    have hrank := Homogenization.Zaff_rankOneConvexOn W
    have hrank' : Homogenization.RankOneConvexOn Set.univ (Homogenization.Zaff W) := by
      simpa [hdom] using hrank
    have hglobal := isRankOneConvex_of_rankOneConvexOn_univ hrank'
    simpa only [Zaff_eq_ZW W] using hglobal
  · intro hfinite
    exact continuous_ZW_of_finite_values hfinite
  · intro F φ hφ
    have hmean := Homogenization.meanZaff W hDo hDb hDn hDf hφ F
    simpa only [Zaff_eq_ZW W] using hmean

/-- The full cell-envelope package formerly listed as `CitedFonsecaProperties` is now a
theorem, with all clauses obtained from Homogenization. -/
theorem citedFonsecaProperties_of_homogenization
    {m N : ℕ} (W : Mat m N → ℝ≥0∞) : CitedFonsecaProperties m N W := by
  intro D hDo hDb hDn hDf
  exact fonsecaProperties_of_cited D hDo hDb hDn hDf

/-- Fonseca's local rank-one-convexity lemma, in the article's `ZW` notation. This is proved
by the affine-cell argument formalized in the read-only Homogenization library. -/
theorem prop_fonseca_ball_morrey (W : Mat m N → ℝ≥0∞) :
    Homogenization.RankOneConvexOn
      (interior (Homogenization.dom (Homogenization.Zaff W)))
      (Homogenization.Zaff W) :=
  Homogenization.Zaff_rankOneConvexOn W

/-- A set is lamination-convex if it contains every segment joining two of its points whose
difference is a rank-one matrix. -/
def IsLaminationConvexSet (U : Set (Mat m N)) : Prop :=
  ∀ F G, F ∈ U → G ∈ U → (∃ a b, G - F = rankOne a b) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • F + (1 - t) • G ∈ U

/-- Dacorogna's separate-convexity continuity consequence follows from the coordinate-convex
local-Lipschitz theorem proved in Homogenization. -/
theorem citedLaminationContinuity_of_homogenization : CitedLaminationContinuity m N := by
  intro U f hOpen hfinite _hLam hRank
  have hcoord := hRank.coordConvex
  have hloc := Homogenization.locallyLipschitzOn_of_matCoordConvex
    hOpen hfinite hcoord
  intro x hx
  obtain ⟨K, s, hs, hLip⟩ := hloc x hx
  have hreal : ContinuousAt (fun y => ENNReal.ofReal (f y).toReal) x :=
    ENNReal.continuous_ofReal.continuousAt.comp (hLip.continuousOn.continuousAt hs)
  have heq : (fun y => ENNReal.ofReal (f y).toReal) =ᶠ[𝓝 x] f := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact ENNReal.ofReal_toReal (hfinite y hy)
  exact (hreal.congr heq).continuousWithinAt

/-- **Lamination corollary.** On an open lamination-convex effective domain, the affine-cell
envelope is locally rank-one convex and continuous there; continuity follows from the proved
coordinate-convex local-Lipschitz result in Homogenization. -/
theorem lamination
    (W : Mat m N → ℝ≥0∞)
    (hOpen : IsOpen (Homogenization.dom (Homogenization.Zaff W)))
    (hLam : IsLaminationConvexSet (Homogenization.dom (Homogenization.Zaff W))) :
    Homogenization.RankOneConvexOn
        (Homogenization.dom (Homogenization.Zaff W)) (Homogenization.Zaff W) ∧
      ContinuousOn (Homogenization.Zaff W)
        (Homogenization.dom (Homogenization.Zaff W)) := by
  have hInterior : interior (Homogenization.dom (Homogenization.Zaff W)) =
      Homogenization.dom (Homogenization.Zaff W) :=
    interior_eq_iff_isOpen.mpr hOpen
  have hRank := prop_fonseca_ball_morrey W
  rw [hInterior] at hRank
  have hfinite : ∀ F ∈ Homogenization.dom (Homogenization.Zaff W),
      Homogenization.Zaff W F ≠ ⊤ := by
    intro F hF
    exact (lt_top_iff_ne_top.mp hF)
  exact ⟨hRank, citedLaminationContinuity_of_homogenization _ _ hOpen hfinite hLam hRank⟩

/-- The lamination corollary stated directly in the article's `ZW` notation. Its proof is only
the extensional transport `Zaff = ZW`; all rank-one convexity and continuity arguments are
proved by `prop_fonseca_ball_morrey` and the coordinate-convex continuity theorem from
Homogenization. -/
theorem lamination_ZW
    (W : Mat m N → ℝ≥0∞)
    (hOpen : IsOpen (Homogenization.dom (ZW W)))
    (hLam : IsLaminationConvexSet (Homogenization.dom (ZW W))) :
    Homogenization.RankOneConvexOn (Homogenization.dom (ZW W)) (ZW W) ∧
      ContinuousOn (ZW W) (Homogenization.dom (ZW W)) := by
  have hdom : Homogenization.dom (Homogenization.Zaff W) =
      Homogenization.dom (ZW W) := congrArg Homogenization.dom (Zaff_eq_ZW W)
  have hOpen' : IsOpen (Homogenization.dom (Homogenization.Zaff W)) := by
    simpa only [hdom] using hOpen
  have hLam' : IsLaminationConvexSet (Homogenization.dom (Homogenization.Zaff W)) := by
    simpa only [hdom] using hLam
  obtain ⟨hRank, hCont⟩ := lamination W hOpen' hLam'
  constructor
  · simpa only [← Zaff_eq_ZW W] using hRank
  · simpa only [← Zaff_eq_ZW W] using hCont

/-- Growth of the cell envelope implies its pointwise finiteness. -/
theorem zw_finite_of_growth {p : ℝ} {W : Mat m N → ℝ≥0∞}
    (hGrowth : HasGrowth p (ZW W)) : ∀ F, ZW W F ≠ ⊤ := by
  obtain ⟨c, hc, hbound⟩ := hGrowth
  intro F htop
  exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound F)) htop

/-- Coercivity passes from an integrand to its affine-cell envelope. The Frobenius power is a
convex minorant of `W`; monotonicity of `Zaff` and its identity on convex functions therefore
give the same coercivity constant for `ZW W`. -/
theorem zw_coercive_of_coercive {p : ℝ} {W : Mat m N → ℝ≥0∞}
    (hp : 1 ≤ p) (hW : IsCoercive p W) : IsCoercive p (ZW W) := by
  obtain ⟨C, hC, hW⟩ := hW
  let c₀ : ℝ≥0 := ⟨C, le_of_lt hC⟩
  let f : Mat m N → ℝ≥0∞ := fun F =>
    ENNReal.ofReal ((c₀ : ℝ) * matrixFrobeniusNorm F ^ p)
  have hconvexReal : ConvexOn ℝ Set.univ
      (fun F : Mat m N => (c₀ : ℝ) * matrixFrobeniusNorm F ^ p) := by
    simpa [smul_eq_mul] using
      (Homogenization.frobeniusNorm_rpow_convexOn (m := m) (N := N) p hp).smul c₀.2
  have hnonneg : ∀ F : Mat m N,
      0 ≤ (c₀ : ℝ) * matrixFrobeniusNorm F ^ p := by
    intro F
    exact mul_nonneg c₀.2 (Real.rpow_nonneg (norm_nonneg _) _)
  have hconvex : Homogenization.ConvexENN f := by
    exact Homogenization.convexENN_of_nonneg_convexOn hnonneg hconvexReal
  have hminorant : f ≤ W := by
    intro F
    dsimp [f]
    change ENNReal.ofReal (C * matrixFrobeniusNorm F ^ p) ≤ W F
    exact hW F
  have hmono := Homogenization.Zaff_mono hminorant
  have heq : Homogenization.Zaff f = f := hconvex.Zaff_eq
  refine ⟨C, hC, ?_⟩
  intro F
  calc
    ENNReal.ofReal (C * matrixFrobeniusNorm F ^ p) = f F := by
      congr 1
    _ = Homogenization.Zaff f F := by rw [heq]
    _ ≤ Homogenization.Zaff W F := hmono F
    _ = ZW W F := congrFun (Zaff_eq_ZW W) F

/-- Weak relaxation restricted to sequences of piecewise-affine Sobolev maps. This is the
operator denoted `\overline I_aff` in §2.1. Affineness is imposed termwise, while convergence
is the same weak `W¹ᵖ` convergence used by `relaxedEnergy`. -/
def affineRelaxedEnergy (p : ℝ≥0∞) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞)
    (v : W1p N m p Ω) : ℝ≥0∞ :=
  ⨅ (u : ℕ → W1p N m p Ω),
    ⨅ (_ : (∀ n, u n ∈ AffSet p Ω) ∧ WeakW1pTendsto p Ω u v),
      liminf (fun n => energy W (u n)) atTop

/-- Restricting the admissible sequences can only increase the weak relaxation. -/
theorem relaxedEnergy_le_affineRelaxedEnergy
    {p : ℝ≥0∞} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (v : W1p N m p Ω) :
    relaxedEnergy p Ω W v ≤ affineRelaxedEnergy p Ω W v := by
  unfold relaxedEnergy affineRelaxedEnergy
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  exact iInf_le_of_le u (iInf_le_of_le hu.2 le_rfl)

/-- Any affine weak-recovery sequence bounds the restricted relaxation by its energy limit. -/
theorem affineRelaxedEnergy_le_of_recovery
    {p : ℝ≥0∞} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    {v : W1p N m p Ω} (u : ℕ → W1p N m p Ω)
    (hu : ∀ n, u n ∈ AffSet p Ω)
    (hweak : WeakW1pTendsto p Ω u v)
    {E : ℝ≥0∞}
    (henergy : Tendsto (fun n => energy W (u n)) atTop (𝓝 E)) :
    affineRelaxedEnergy p Ω W v ≤ E := by
  unfold affineRelaxedEnergy
  apply iInf_le_of_le u
  apply iInf_le_of_le ⟨hu, hweak⟩
  rw [henergy.liminf_eq]

/-- **Constructive affine part of FundamentalLemmma1.** For a finite piecewise-affine
target, the cell formula gives a weak recovery sequence for the original (possibly extended-
valued) integrand, with exact convergence of energies to the integral of `ZW`. The proof is
the Vitali-cell gluing and vanishing-amplitude diagonal construction from `IntroPWAWeakRecovery`.
This is the affine recovery statement used in the article's proof of the fundamental lemma;
the equality of the two affine relaxation operators is not silently assumed here. -/
theorem affine_energy_ne_top_of_finite_density
    {p : ℝ≥0∞} {Ω : Set (Sp N)} {V : Mat m N → ℝ≥0∞}
    (hΩ : GoodDomain Ω) (hVfinite : ∀ F, V F ≠ ⊤)
    (u : W1p N m p Ω) (hu : u ∈ AffSet p Ω) : energy V u ≠ ⊤ := by
  rcases hu.1 with ⟨_hLip, n, U, ξ, hUo, hUΩ, hUd, _hUf, hUc, hderiv⟩
  have hgradPiece (i : Fin n) : ∀ᵐ x ∂(volume.restrict (U i)), u.grad x = ξ i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hUΩ i) hu.2,
      ae_restrict_mem (hUo i).measurableSet] with x hxGrad hxU
    rw [hxGrad, (hderiv i x hxU).fderiv]
  have hEnergy : energy V u = ∑ i, volume (U i) * V (ξ i) := by
    unfold energy
    rw [lintegral_eq_sum_pieces hUo hUΩ hUd hUc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hae : (fun x => V (u.grad x)) =ᵐ[volume.restrict (U i)]
        (fun _ => V (ξ i)) :=
      (hgradPiece i).mono fun _ hx => congrArg V hx
    rw [lintegral_congr_ae hae, setLIntegral_const, mul_comm]
  rw [hEnergy, ENNReal.sum_ne_top]
  intro i _
  apply ENNReal.mul_ne_top
  · apply ne_of_lt
    exact (measure_mono (hUΩ i)).trans_lt hΩ.2.1.measure_lt_top
  · exact hVfinite (ξ i)

/-- **Constructive affine part of FundamentalLemmma1.** For a finite piecewise-affine
 target, the cell formula gives a weak recovery sequence for the original (possibly extended-
 valued) integrand, with exact convergence of energies to the integral of `ZW`. Only finiteness
 of the cell energy on the finitely many slopes is used; no global `p`-growth bound is needed. -/
theorem fundamentalLemmma1_affine_recovery
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W)
    (hFormula : QW W = ZW W)
    (u : W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : u ∈ AffSet (ENNReal.ofReal p) Ω) :
    ∃ w : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω,
      WeakW1pTendsto (ENNReal.ofReal p) Ω w u ∧
      Tendsto (fun n => energy W (w n)) atTop (𝓝 (energy (ZW W) u)) ∧
      (∀ n, w n ∈ AffSet (ENNReal.ofReal p) Ω) := by
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F
    simpa only [hFormula] using hZWfinite F
  have hEnergy : energy (QW W) u ≠ ⊤ := by
    apply affine_energy_ne_top_of_finite_density hΩ hQfinite u hu
  have hrec := exists_pwaffine_weak_recovery_energy_tendsto
    hp hΩ hQfinite hCoer hFormula u hu hEnergy
  simpa only [hFormula] using hrec

/-- **Diagonal form of FundamentalLemmma1.** A strongly convergent family of affine-piece
targets with convergent relaxed energies and a uniform finite relaxed-energy bound admits a
weak recovery family for the original integrand. Coercivity transfers to `ZW W` and supplies the
gradient bound needed for weak compactness. Every recovery term is again affine by pieces. -/
theorem fundamentalLemmma1_affine_sequence_recovery
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W) (hFormula : QW W = ZW W)
    {v : W1p 2 3 (ENNReal.ofReal p) Ω}
    (u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : ∀ n, u n ∈ AffSet (ENNReal.ofReal p) Ω)
    (hfun : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n => eLpNorm ((u n).grad - v.grad)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n => energy (ZW W) (u n)) atTop
      (𝓝 (energy (ZW W) v)))
    (hEnergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, energy (ZW W) (u n) ≤ B) :
    ∃ w : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω,
      WeakW1pTendsto (ENNReal.ofReal p) Ω w v ∧
      Tendsto (fun n => energy W (w n)) atTop (𝓝 (energy (ZW W) v)) ∧
      (∀ n, w n ∈ AffSet (ENNReal.ofReal p) Ω) := by
  have hEnergyQ : Tendsto (fun n => energy (QW W) (u n)) atTop
      (𝓝 (energy (QW W) v)) := by
    simpa only [hFormula] using hEnergy
  have hEnergyBoundQ : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, energy (QW W) (u n) ≤ B := by
    simpa only [hFormula] using hEnergyBound
  obtain ⟨BQ, hBQtop, hBQ⟩ := hEnergyBound
  have hGradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ L :=
    coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
      (lt_trans zero_lt_one hp) (zw_coercive_of_coercive (le_of_lt hp) hCoer)
      hBQ hBQtop
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F
    simpa only [hFormula] using hZWfinite F
  obtain ⟨w, hweak, hWenergy, hWAffine⟩ :=
    exists_weak_recovery_of_strong_AffSet_approximation
      hp hΩ hQfinite hCoer hFormula u hu hfun hgrad hEnergyQ
      hEnergyBoundQ hGradBound
  exact ⟨w, hweak, by simpa only [hFormula] using hWenergy, hWAffine⟩

/-- **Weak-target form of the affine fundamental lemma.** Starting from an already weakly
convergent sequence of piecewise-affine maps with uniformly bounded `ZW` energy, the Vitali
cell construction can be applied separately to each term with correction amplitudes tending to
zero. The transferred coercivity bounds the target gradients, while the preceding weak-target
gluing lemma shows that the corrected sequence has the same weak limit. The explicit `ZW`-
finiteness assumption ensures the cell competitors exist at every slope appearing in the affine
targets. -/
theorem fundamentalLemmma1_weak_affine_sequence_recovery
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W) (hFormula : QW W = ZW W)
    {v : W1p 2 3 (ENNReal.ofReal p) Ω}
    (u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : ∀ n, u n ∈ AffSet (ENNReal.ofReal p) Ω)
    (hWeak : WeakW1pTendsto (ENNReal.ofReal p) Ω u v)
    (hEnergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, energy (ZW W) (u n) ≤ B) :
    ∃ z : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω,
      WeakW1pTendsto (ENNReal.ofReal p) Ω z v ∧
      (∀ n, energy W (z n) ≤ energy (ZW W) (u n) +
        volume Ω * ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
      (∀ n, z n ∈ AffSet (ENNReal.ofReal p) Ω) := by
  classical
  let r := p
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq : 1 < q := by
    dsimp [q]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hp)).2 hp
  have hqTop : q ≠ ⊤ := by dsimp [q]; exact ENNReal.ofReal_ne_top
  have hq1 : 1 ≤ q := le_of_lt hq
  letI : Fact (1 ≤ q) := ⟨hq1⟩
  obtain ⟨B, hBtop, hB⟩ := hEnergyBound
  have hEnergyQBound (n : ℕ) : energy (QW W) (u n) ≤ B := by
    simpa only [hFormula] using hB n
  have hEnergyBoundQ : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, energy (QW W) (u n) ≤ B := ⟨B, hBtop, hEnergyQBound⟩
  have hGradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ L :=
    coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
      (lt_trans zero_lt_one hp) (zw_coercive_of_coercive (le_of_lt hp) hCoer)
      hB hBtop
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hcompetitor : ∀ n, ∃ z : W1p 2 3 q Ω, ∃ g : Sp 2 → Tgt 3,
      z.toFun = (u n).toFun + g ∧ z.grad = (u n).grad + fderiv ℝ g ∧
      (∃ K : ℝ≥0, LipschitzWith K g) ∧ (∀ x, x ∉ Ω → g x = 0) ∧
      (∃ b : ℝ, 0 ≤ b ∧ (∀ x, ‖g x‖ ≤ b) ∧
        ENNReal.ofReal b ≤ ENNReal.ofReal (δ n)) ∧
      energy W z ≤ energy (QW W) (u n) + volume Ω * ENNReal.ofReal (δ n) ∧
      energy (QW W) (u n) ≤ energy W z ∧ z ∈ AffSet q Ω := by
    intro n
    obtain ⟨zSeq, gSeq, hfunEq, hgradEq, hLip, _hLipUniform, hzero,
        ⟨bSeq, hbSeq, hbound⟩, hE, hELower, hAffine⟩ :=
      exists_pwaffine_energy_competitor hp hΩ
        (fun F => by simpa only [hFormula] using hZWfinite F)
        hFormula (u n) (hu n) (hδpos n)
    have hsmall : ∀ᶠ k : ℕ in atTop,
        ENNReal.ofReal (bSeq k) < ENNReal.ofReal (δ n) := by
      have hmem : Set.Iio (ENNReal.ofReal (δ n)) ∈ 𝓝 (0 : ℝ≥0∞) :=
        isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hδpos n))
      filter_upwards [hbSeq.eventually hmem] with k hk
      exact hk
    obtain ⟨k, hk⟩ := hsmall.exists
    have hbnonneg : 0 ≤ bSeq k := le_trans (norm_nonneg (gSeq k 0)) (hbound k 0)
    exact ⟨zSeq k, gSeq k, hfunEq k, hgradEq k, hLip k, hzero k,
      ⟨bSeq k, hbnonneg, hbound k, hk.le⟩, hE k, hELower k, hAffine k⟩
  choose z hz using hcompetitor
  choose g hg using hz
  choose b hb using fun n => (hg n).2.2.2.2.1
  have hfunEq (n : ℕ) := (hg n).1
  have hgradEq (n : ℕ) := (hg n).2.1
  have hLip (n : ℕ) := (hg n).2.2.1
  have hzero (n : ℕ) := (hg n).2.2.2.1
  have hb0 (n : ℕ) := (hb n).1
  have hgbound (n : ℕ) := (hb n).2.1
  have hbsmall (n : ℕ) := (hb n).2.2
  have hE (n : ℕ) := (hg n).2.2.2.2.2.1
  have hAffine (n : ℕ) : z n ∈ AffSet q Ω := by
    rcases hg n with ⟨_, _, _, _, _, _, _, hAff⟩
    exact hAff
  have hbT : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (0 : ℝ≥0∞)) (h := fun n => ENNReal.ofReal (δ n))
    · exact tendsto_const_nhds
    · rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards [] with n
      exact bot_le
    · exact Filter.Eventually.of_forall hbsmall
  have hBtotal : B + volume Ω * 1 ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨hBtop, ENNReal.mul_ne_top hΩ.2.1.measure_lt_top.ne ENNReal.one_ne_top⟩
  have henergyUniform : ∀ n, energy W (z n) ≤ B + volume Ω * 1 := by
    intro n
    calc
      energy W (z n) ≤ energy (QW W) (u n) + volume Ω * ENNReal.ofReal (δ n) := hE n
      _ ≤ B + volume Ω * 1 := by
        gcongr
        · exact hEnergyQBound n
        · have hδle : δ n ≤ 1 := by
            dsimp [δ]
            apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
            have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hδle
  have hweak := weakW1pTendsto_of_weak_targets_and_small_gluing_corrections
    hp hΩ u z g b hWeak hfunEq hgradEq hLip hzero hb0 hgbound hbT
    hGradBound ⟨B + volume Ω * 1, hBtotal, henergyUniform⟩ hCoer
  exact ⟨z, hweak, fun n => by simpa only [hFormula] using hE n, hAffine⟩

/-- Limsup consequence of the weak-target fundamental-lemma construction. If the cell energies
of an affine weakly convergent target sequence tend to a finite value, the glued affine
competitors have the same weak limit and original energies with limsup bounded by that value. -/
theorem fundamentalLemmma1_weak_affine_limsup_recovery
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W) (hFormula : QW W = ZW W)
    {v : W1p 2 3 (ENNReal.ofReal p) Ω} {E : ℝ≥0∞}
    (u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : ∀ n, u n ∈ AffSet (ENNReal.ofReal p) Ω)
    (hWeak : WeakW1pTendsto (ENNReal.ofReal p) Ω u v)
    (hEnergy : Tendsto (fun n => energy (ZW W) (u n)) atTop (𝓝 E))
    (hEnergyBound : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ n, energy (ZW W) (u n) ≤ B) :
    ∃ z : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω,
      WeakW1pTendsto (ENNReal.ofReal p) Ω z v ∧
      limsup (fun n => energy W (z n)) atTop ≤ E ∧
      (∀ n, z n ∈ AffSet (ENNReal.ofReal p) Ω) := by
  obtain ⟨z, hWeakZ, hEnergyZ, hAffineZ⟩ :=
    fundamentalLemmma1_weak_affine_sequence_recovery hp hΩ hZWfinite hCoer hFormula
      u hu hWeak hEnergyBound
  let δ : ℕ → ℝ≥0∞ := fun n => volume Ω *
    ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hsmall : Tendsto
        (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul := ENNReal.tendsto_mul (a := volume Ω) (b := 0)
      (Or.inr ENNReal.zero_ne_top)
      (Or.inr hΩ.2.1.measure_lt_top.ne)
    simpa [δ, Function.comp_def] using
      hmul.comp (tendsto_const_nhds.prodMk_nhds hsmall)
  have hupper : Tendsto (fun n => energy (ZW W) (u n) + δ n) atTop (𝓝 E) :=
    by simpa using hEnergy.add hδ
  refine ⟨z, hWeakZ, ?_, hAffineZ⟩
  exact (limsup_le_limsup (Filter.Eventually.of_forall fun n => hEnergyZ n)).trans
    hupper.limsup_eq.le

set_option maxHeartbeats 10000000 in
/-- **Liminf form of the affine fundamental lemma.** If a weakly convergent sequence of
piecewise-affine targets has finite liminf of its relaxed energies, a subsequence realizing that
liminf can be chosen with a uniform finite energy bound. Applying the weak-target cell gluing to
that subsequence gives a weak recovery sequence for the original integrand with the same
limsup bound. The finite-liminf hypothesis is essential only to obtain coercive compactness. -/
theorem fundamentalLemmma1_weak_affine_liminf_recovery
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W) (hFormula : QW W = ZW W)
    {v : W1p 2 3 (ENNReal.ofReal p) Ω}
    (u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : ∀ n, u n ∈ AffSet (ENNReal.ofReal p) Ω)
    (hWeak : WeakW1pTendsto (ENNReal.ofReal p) Ω u v)
    (hLiminf : liminf (fun n => energy (ZW W) (u n)) atTop ≠ ⊤) :
    ∃ z : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω,
      WeakW1pTendsto (ENNReal.ofReal p) Ω z v ∧
      limsup (fun n => energy W (z n)) atTop ≤
        liminf (fun n => energy (ZW W) (u n)) atTop ∧
      (∀ n, z n ∈ AffSet (ENNReal.ofReal p) Ω) := by
  let e : ℝ≥0∞ := liminf (fun n => energy (ZW W) (u n)) atTop
  have heTop : e ≠ ⊤ := by simpa [e] using hLiminf
  obtain ⟨s, hsEnergy, hsAtTop⟩ :=
    exists_seq_tendsto_liminf (f := atTop)
      (u := fun n => energy (ZW W) (u n))
  let b : ℝ≥0∞ := e + 1
  have hbTop : b ≠ ⊤ := by
    dsimp [b]
    exact ENNReal.add_ne_top.mpr ⟨heTop, ENNReal.one_ne_top⟩
  have heb : e < b := by
    apply (ENNReal.toReal_lt_toReal heTop hbTop).mp
    rw [show b = e + 1 by rfl, ENNReal.toReal_add heTop ENNReal.one_ne_top,
      ENNReal.toReal_one]
    have heNonneg : 0 ≤ e.toReal := ENNReal.toReal_nonneg
    linarith
  have hEventually : ∀ᶠ n : ℕ in atTop,
      energy (ZW W) (u (s n)) < b :=
    hsEnergy.eventually (isOpen_Iio.mem_nhds heb)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hEventually
  let t : ℕ → ℕ := fun n => s (n + n₀)
  have htTop : Tendsto t atTop atTop := hsAtTop.comp (tendsto_add_atTop_nat n₀)
  have htEnergy : Tendsto (fun n => energy (ZW W) (u (t n))) atTop (𝓝 e) := by
    simpa [t, Function.comp_def] using hsEnergy.comp (tendsto_add_atTop_nat n₀)
  have htBound : ∀ n, energy (ZW W) (u (t n)) ≤ b := by
    intro n
    exact (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).le
  have hsubGradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u (t n)).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ L :=
    coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
      (lt_trans zero_lt_one hp) (zw_coercive_of_coercive (le_of_lt hp) hCoer)
      (fun n => htBound n) hbTop
  have hsubWeak : WeakW1pTendsto (ENNReal.ofReal p) Ω (fun n => u (t n)) v := by
    constructor
    · intro q ℓ hconj hℓ
      simpa [Function.comp_def] using (hWeak.1 q ℓ hconj hℓ).comp htTop
    · intro q ℓ hconj hℓ
      simpa [Function.comp_def] using (hWeak.2 q ℓ hconj hℓ).comp htTop
  obtain ⟨z, hzWeak, hzLimsup, hzAffine⟩ :=
    fundamentalLemmma1_weak_affine_limsup_recovery hp hΩ hZWfinite hCoer hFormula
      (fun n => u (t n)) (fun n => hu (t n)) hsubWeak htEnergy
      ⟨b, hbTop, htBound⟩
  exact ⟨z, hzWeak, by simpa [e] using hzLimsup, hzAffine⟩

/-- Relaxation inequality furnished by the liminf form of FundamentalLemmma1: every weakly
convergent piecewise-affine target sequence with finite `ZW`-energy liminf bounds the weak
relaxation at its limit by that liminf. -/
theorem fundamentalLemmma1_weak_affine_liminf_bound
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W) (hFormula : QW W = ZW W)
    {v : W1p 2 3 (ENNReal.ofReal p) Ω}
    (u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : ∀ n, u n ∈ AffSet (ENNReal.ofReal p) Ω)
    (hWeak : WeakW1pTendsto (ENNReal.ofReal p) Ω u v)
    (hLiminf : liminf (fun n => energy (ZW W) (u n)) atTop ≠ ⊤) :
    relaxedEnergy (ENNReal.ofReal p) Ω W v ≤
      liminf (fun n => energy (ZW W) (u n)) atTop := by
  obtain ⟨z, hzWeak, hzLimsup, _hzAffine⟩ :=
    fundamentalLemmma1_weak_affine_liminf_recovery hp hΩ hZWfinite hCoer hFormula
      u hu hWeak hLiminf
  have hlim : liminf (fun n => energy W (z n)) atTop ≤
      limsup (fun n => energy W (z n)) atTop := Filter.liminf_le_limsup
  unfold relaxedEnergy
  exact iInf_le_of_le z (iInf_le_of_le hzWeak (hlim.trans hzLimsup))

/-- **Affine-target inequality in FundamentalLemmma1.** In the same hypotheses, the weak
relaxation of `I_W` is bounded above by the `ZW` energy for every piecewise-affine target.
This follows by inserting the explicitly constructed recovery sequence into the defining
infimum for `relaxedEnergy`. -/
theorem fundamentalLemmma1_affine_relaxation_upper_bound
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W)
    (hFormula : QW W = ZW W)
    (u : W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : u ∈ AffSet (ENNReal.ofReal p) Ω) :
    relaxedEnergy (ENNReal.ofReal p) Ω W u ≤ energy (ZW W) u := by
  obtain ⟨w, hwWeak, hEnergy, _hwAffine⟩ := fundamentalLemmma1_affine_recovery
    hp hΩ hZWfinite hCoer hFormula u hu
  have hrelax : relaxedEnergy (ENNReal.ofReal p) Ω W u ≤
      liminf (fun n => energy W (w n)) atTop := by
    unfold relaxedEnergy
    exact iInf_le_of_le w (iInf_le_of_le hwWeak le_rfl)
  exact hrelax.trans (by rw [hEnergy.liminf_eq])

/-- **FundamentalLemmma1, affine-target upper bound.** The affine relaxation of the
original integrand is bounded by the `ZW` energy at every piecewise-affine target. This is the
direct operator inequality supplied by the no-growth affine recovery sequence above. -/
theorem fundamentalLemmma1_affine_operator_upper_bound
    {p : ℝ} {Ω : Set (Sp 2)} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 1 < p) (hΩ : GoodDomain Ω)
    (hZWfinite : ∀ F, ZW W F ≠ ⊤)
    (hCoer : IsCoercive p W)
    (hFormula : QW W = ZW W)
    (u : W1p 2 3 (ENNReal.ofReal p) Ω)
    (hu : u ∈ AffSet (ENNReal.ofReal p) Ω) :
    affineRelaxedEnergy (ENNReal.ofReal p) Ω W u ≤ energy (ZW W) u := by
  obtain ⟨w, hwWeak, hEnergy, hwAffine⟩ :=
    fundamentalLemmma1_affine_recovery hp hΩ hZWfinite hCoer hFormula u hu
  exact affineRelaxedEnergy_le_of_recovery w hwAffine hwWeak hEnergy

/-- Under the membrane determinant-growth hypothesis, `W₀W` is finite on every injective
plane matrix. Applying the proved rank-reduction lemma `Homogenization.lemmaree` then shows
that its affine-cell envelope is finite everywhere. This is the finiteness step at the start
of the article's `ThExample:m=N+1` proof; it is not an extra assumption on the envelope. -/
theorem membrane_ZW_finite_of_local_cross_growth
    {p : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 ≤ p)
    (hLocal : ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ ξ : Mat 3 2,
      α ≤ ‖cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)‖ →
      W0 W ξ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm ξ ^ p))) :
    ∀ F : Mat 3 2, ZW (W0 W) F ≠ ⊤ := by
  have hfull : ∀ ξ : Mat 3 2,
      Function.Injective (ξ : Sp 2 → Sp 3) → W0 W ξ ≠ ⊤ := by
    intro ξ hξ
    obtain ⟨ζ, hζ⟩ := exists_vector_not_mem_range_of_injective_plane ξ hξ
    have hjoin : Function.Injective (matJoin ξ ζ : Sp 3 → Sp 3) :=
      matJoin_injective_of_plane_injective_of_not_mem_range ξ ζ hξ hζ
    have hdet : matDet (matJoin ξ ζ) ≠ 0 := by
      intro hzero
      have hker : LinearMap.ker (matJoin ξ ζ : Sp 3 →ₗ[ℝ] Sp 3) ≠ ⊥ :=
        (LinearMap.det_eq_zero_iff_ker_ne_bot).mp hzero
      exact hker (LinearMap.ker_eq_bot.mpr hjoin)
    have hcross :
        cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ) ≠ 0 := by
      intro hz
      apply hdet
      rw [matDet_join_eq_inner_cross, hz]
      simp
    let α : ℝ := ‖cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)‖
    have hα : 0 < α := norm_pos_iff.mpr hcross
    obtain ⟨c, hc, hbound⟩ := hLocal α hα
    have hξbound : W0 W ξ ≤ ENNReal.ofReal
        (c * (1 + matrixFrobeniusNorm ξ ^ p)) := by
      apply hbound ξ
      rfl
    exact ne_of_lt (lt_of_le_of_lt hξbound ENNReal.ofReal_lt_top)
  have hL : ∀ ξ : Mat 3 2,
      LinearMap.ker (ξ : Sp 2 →ₗ[ℝ] Sp 3) = ⊥ → W0 W ξ ≠ ⊤ := by
    intro ξ hker
    exact hfull ξ (LinearMap.ker_eq_bot.mp hker)
  intro F
  have hfinite : Homogenization.Zaff (W0 W) F ≠ ⊤ :=
    Homogenization.lemmaree (by norm_num : 2 ≤ 3) (W0 W) hL F
  exact ne_of_eq_of_ne (congrFun (Zaff_eq_ZW (W0 W)) F).symm hfinite

/-- Hyp1 supplies the local cross-product growth used to prove finiteness of `ZW(W₀W)`. -/
theorem membrane_ZW_finite_of_Hyp1
    {p : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 ≤ p) (hHyp1 : Hyp1 p W) :
    ∀ F : Mat 3 2, ZW (W0 W) F ≠ ⊤ := by
  apply membrane_ZW_finite_of_local_cross_growth hp
  intro α hα
  exact W0_has_growth_of_cross_lower_bound hp hα hHyp1

/-- The second step of `ThExample:m=N+1` for the membrane reduction: once the cell envelope
is finite, Fonseca's local rank-one convexity and the four-state laminate upgrade the
intermediate estimate to a global `p`-growth bound. The finiteness hypothesis is explicit
because it is exactly what licenses the rank-one-convexity input. -/
theorem thExample_mNplus1_membrane_of_finite_envelope
    {p α : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 < p) (hα : 0 < α) (hHyp1 : Hyp1 p W)
    (hZfinite : ∀ F, ZW (W0 W) F ≠ ⊤) :
    HasGrowth p (ZW (W0 W)) := by
  have hZcont : Continuous (ZW (W0 W)) := continuous_ZW_of_finite_values hZfinite
  have hZqc : IsQuasiconvex (ZW (W0 W)) :=
    isQuasiconvex_ZW_of_finite_ZW
      aff0GradientCompactApproximation_proof hZfinite
  have hRank : IsRankOneConvex (ZW (W0 W)) :=
    quasiconvex_finite_imp_rankOneConvex_proof 3 2 (ZW (W0 W))
      hZcont.measurable hZfinite hZqc
  have hIntermediate := membrane_intermediate_growth_of_Hyp1
    (le_of_lt hp) hα hHyp1 hRank
  exact membrane_hasGrowth_of_intermediate hp hα hRank hIntermediate

/-- **`ThExample:m=N+1` for the membrane reduction.** The determinant-growth hypothesis
implies finiteness of `ZW(W₀W)` by the rank-reduction lemma, after which the local rank-one
convexity and four-state laminate prove the global `p`-growth estimate. -/
theorem thExample_mNplus1_membrane_proof
    {p : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 < p) (hHyp1 : Hyp1 p W) :
    HasGrowth p (ZW (W0 W)) := by
  have hα : (0 : ℝ) < 1 := by norm_num
  have hZfinite := membrane_ZW_finite_of_Hyp1 hp.le hHyp1
  exact thExample_mNplus1_membrane_of_finite_envelope hp hα hHyp1 hZfinite

/-- Positive-determinant variant of the membrane `m=N+1` estimate. This is the exact
specialization required by ThMemb2: only positively oriented completions are used. -/
theorem thExample_mNplus1_membrane_of_Hyp3
    {p : ℝ} {W : Mat 3 3 → ℝ≥0∞}
    (hp : 1 < p) (hHyp3 : Hyp3 p W) :
    HasGrowth p (ZW (W0 W)) := by
  have hα : (0 : ℝ) < 1 := by norm_num
  have hLocal : ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ ξ : Mat 3 2,
      α ≤ ‖cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)‖ →
      W0 W ξ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm ξ ^ p)) := by
    intro α hα'
    exact W0_has_growth_of_cross_lower_bound_of_positive_det hp.le hα' hHyp3
  have hZfinite := membrane_ZW_finite_of_local_cross_growth hp.le hLocal
  have hZcont : Continuous (ZW (W0 W)) := continuous_ZW_of_finite_values hZfinite
  have hZqc : IsQuasiconvex (ZW (W0 W)) :=
    isQuasiconvex_ZW_of_finite_ZW aff0GradientCompactApproximation_proof hZfinite
  have hRank : IsRankOneConvex (ZW (W0 W)) :=
    quasiconvex_finite_imp_rankOneConvex_proof 3 2 (ZW (W0 W))
      hZcont.measurable hZfinite hZqc
  have hIntermediate := membrane_intermediate_growth_of_local_bound
    hp.le hα (hLocal 1 hα) hRank
  exact membrane_hasGrowth_of_intermediate hp hα hRank hIntermediate

/-- **GeneralThRelax**, for the reusable `3 × 2` case. The original integrand may be extended
valued; only the cell envelope is assumed to have `p`-growth. The result is proved using the
named Acerbi--Fusco input, not postulated as a classical hypothesis. -/
theorem generalThRelax_3x2
    (hAF : CitedAcerbiFusco3x2)
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v =
        ∫⁻ x in Ω, QW W (v.grad x) := by
  have hZfinite : ∀ F, ZW W F ≠ ⊤ := zw_finite_of_growth hZGrowth
  exact generalThRelax_3x2_of_acerbiFusco2_ZW_finite_growth
    hAF p Ω W hΩ hp hZfinite hZGrowth hCoer

/-- **GeneralThRelax-bis**, formulated as equality of the weak relaxations of `I` and `ZI`.
The proof uses the representation in `GeneralThRelax` and the Acerbi--Fusco lower bound for
the finite, continuous, quasiconvex integrand `ZW`. -/
theorem generalThRelax_bis_3x2
    (hAF : CitedAcerbiFusco3x2)
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    (∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v =
        relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v) ∧
    (∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v = energy (ZW W) v) := by
  have hgeneral := generalThRelax_3x2 hAF p Ω W hΩ hp hZGrowth hCoer
  obtain ⟨hQZ, hWrelax⟩ := hgeneral
  have hZfinite : ∀ F, ZW W F ≠ ⊤ := zw_finite_of_growth hZGrowth
  have hZcont : Continuous (ZW W) := continuous_ZW_of_finite_values hZfinite
  have hZqc : IsQuasiconvex (ZW W) :=
    isQuasiconvex_ZW_of_finite_ZW
      aff0GradientCompactApproximation_proof hZfinite
  have hZlsc : IsSWLSC (ENNReal.ofReal p) Ω (ZW W) :=
    hAF p Ω (ZW W) hΩ hp hZcont hZfinite hZqc hZGrowth
  have hZrelax (v : W1p 2 3 (ENNReal.ofReal p) Ω) :
      relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v = energy (ZW W) v := by
    unfold relaxedEnergy
    apply le_antisymm
    · let u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω := fun _ => v
      have hu : WeakW1pTendsto (ENNReal.ofReal p) Ω u v := by
        constructor
        · intro q ℓ hconj hℓ
          simp [u]
        · intro q ℓ hconj hℓ
          simp [u]
      have hlim : liminf (fun n => energy (ZW W) (u n)) atTop = energy (ZW W) v := by
        simp [u]
      exact iInf_le_of_le u (iInf_le_of_le hu hlim.le)
    · apply le_iInf
      intro u
      apply le_iInf
      intro hu
      exact hZlsc u v hu
  refine ⟨?_, hZrelax⟩
  intro v
  calc
    relaxedEnergy (ENNReal.ofReal p) Ω W v =
        ∫⁻ x in Ω, QW W (v.grad x) := hWrelax v
    _ = ∫⁻ x in Ω, ZW W (v.grad x) := by rw [hQZ]
    _ = energy (ZW W) v := rfl
    _ = relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v := (hZrelax v).symm

/-- **Affine-operator form of GeneralThRelax-bis.** On the bounded Lipschitz plane, the
restricted relaxation over piecewise-affine sequences has the same value as the unrestricted
weak relaxation. The proof first takes a geometrically accurate subsequence of the strong
`AffSet` approximation, obtains an integrable growth majorant for its gradients, and applies the
affine FundamentalLemmma1 diagonal. -/
theorem generalThRelax_bis_affine_3x2
    (hAF : CitedAcerbiFusco3x2)
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v =
        affineRelaxedEnergy (ENNReal.ofReal p) Ω W v ∧
      affineRelaxedEnergy (ENNReal.ofReal p) Ω W v = energy (ZW W) v := by
  have hgeneral := generalThRelax_3x2 hAF p Ω W hΩ hp hZGrowth hCoer
  obtain ⟨hQZ, hWrelax⟩ := hgeneral
  have hZfinite : ∀ F, ZW W F ≠ ⊤ := zw_finite_of_growth hZGrowth
  have hZcont : Continuous (ZW W) := continuous_ZW_of_finite_values hZfinite
  have hZqc : IsQuasiconvex (ZW W) :=
    isQuasiconvex_ZW_of_finite_ZW
      aff0GradientCompactApproximation_proof hZfinite
  have hZlsc : IsSWLSC (ENNReal.ofReal p) Ω (ZW W) :=
    hAF p Ω (ZW W) hΩ hp hZcont hZfinite hZqc hZGrowth
  have hZrelax (v : W1p 2 3 (ENNReal.ofReal p) Ω) :
      relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v = energy (ZW W) v := by
    unfold relaxedEnergy
    apply le_antisymm
    · let u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω := fun _ => v
      have hu : WeakW1pTendsto (ENNReal.ofReal p) Ω u v := by
        constructor <;> intro q ℓ hconj hℓ <;> simp [u]
      have hlim : liminf (fun n => energy (ZW W) (u n)) atTop = energy (ZW W) v := by
        simp [u]
      exact iInf_le_of_le u (iInf_le_of_le hu hlim.le)
    · apply le_iInf
      intro u
      apply le_iInf
      intro hu
      exact hZlsc u v hu
  intro v
  have hQGrowth : HasGrowth p (QW W) := by
    simpa only [hQZ] using hZGrowth
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F
    simpa only [hQZ] using hZfinite F
  obtain ⟨a, ha, hfun, hgrad⟩ :=
    exists_affSet_strong_approx_w1p_lipschitz_plane hΩ (by linarith) v
  obtain ⟨s, hsAtTop, hsGeom⟩ := exists_subsequence_with_geometric_error hgrad
  let u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω := fun n => a (s n)
  have hu (n : ℕ) : u n ∈ AffSet (ENNReal.ofReal p) Ω := ha (s n)
  have hgradErr (n : ℕ) :
      eLpNorm ((u n).grad - v.grad) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := hsGeom n
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    exact (summable_nat_add_iff 1).2 summable_geometric_two
  have hgeomNonneg (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hgeomENN : (∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hgeomNonneg hgeom]
    exact ENNReal.ofReal_ne_top
  have hGradSum :
      (∑' n, eLpNorm ((u n).grad - v.grad) (ENNReal.ofReal p)
        (volume.restrict Ω)) ≠ ∞ := by
    have hle := ENNReal.tsum_le_tsum hgradErr
    exact ne_of_lt (lt_of_le_of_lt hle hgeomENN.lt_top)
  obtain ⟨B, hBint, hBbound⟩ :=
    exists_growth_majorant_of_summable_gradient_errors
      (r := p) (Ω := Ω) (W := ZW W) (u := u) (g := v.grad)
      hp hΩ hZGrowth v.memLp_grad hGradSum
  have herrorMeas (n : ℕ) : AEStronglyMeasurable
      (fun x => (u n).grad x - v.grad x) (volume.restrict Ω) :=
    (u n).memLp_grad.1.sub v.memLp_grad.1
  have haeErr := ae_tendsto_zero_of_summable_eLpNorm
    (ENNReal.one_le_ofReal.mpr (by linarith)) herrorMeas hGradSum
  have hgradPoint : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n => (u n).grad x) atTop (𝓝 (v.grad x)) := by
    filter_upwards [haeErr] with x hx
    have hh := hx.add_const (v.grad x)
    simpa using hh
  have hEnergy := energy_tendsto_of_ae_grad_tendsto_of_integrable_majorant
    hΩ hZcont hBbound hBint hgradPoint
  have hEnergy' : Tendsto (fun n => energy (ZW W) (u n)) atTop
      (𝓝 (energy (ZW W) v)) := by
    simpa [energy] using hEnergy
  have hEnergyBound : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n, energy (ZW W) (u n) ≤ C := by
    refine ⟨∫⁻ x in Ω, B x, hBint, fun n => ?_⟩
    unfold energy
    exact lintegral_mono_ae (hBbound n)
  have hgradBound : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ L := by
    let L : ℝ≥0∞ := 1 + eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω)
    have hLtop : L ≠ ⊤ := by
      dsimp [L]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, v.memLp_grad.eLpNorm_ne_top⟩
    refine ⟨L, hLtop, fun n => ?_⟩
    have hsum := eLpNorm_add_le ((u n).memLp_grad.1.sub v.memLp_grad.1)
      v.memLp_grad.1 (ENNReal.one_le_ofReal.mpr (by linarith))
    have hrepr : (u n).grad = ((u n).grad - v.grad) + v.grad := by
      funext x
      ext i j
      simp
    calc
      eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict Ω) =
          eLpNorm (((u n).grad - v.grad) + v.grad)
            (ENNReal.ofReal p) (volume.restrict Ω) := congrArg
              (fun g : Sp 2 → Mat 3 2 =>
                eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω)) hrepr
      _ ≤ eLpNorm ((u n).grad - v.grad) (ENNReal.ofReal p) (volume.restrict Ω) +
          eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω) := hsum
      _ ≤ 1 + eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω) := by
        gcongr
        calc
          eLpNorm ((u n).grad - v.grad) (ENNReal.ofReal p) (volume.restrict Ω) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := hgradErr n
          _ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (pow_le_one₀ (by norm_num) (by norm_num))
  have hfun' : Tendsto (fun n => eLpNorm ((u n).toFun - v.toFun)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := hfun.comp hsAtTop
  have hgrad' : Tendsto (fun n => eLpNorm ((u n).grad - v.grad)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := hgrad.comp hsAtTop
  obtain ⟨w, hwWeak, hwEnergy, hwAffine⟩ :=
    fundamentalLemmma1_affine_sequence_recovery hp hΩ hZfinite hCoer hQZ
      u hu hfun' hgrad' hEnergy' hEnergyBound
  have hAffineLe : affineRelaxedEnergy (ENNReal.ofReal p) Ω W v ≤
      energy (ZW W) v :=
    affineRelaxedEnergy_le_of_recovery w hwAffine hwWeak hwEnergy
  have hRelaxEq : relaxedEnergy (ENNReal.ofReal p) Ω W v = energy (ZW W) v := by
    calc
      relaxedEnergy (ENNReal.ofReal p) Ω W v =
          ∫⁻ x in Ω, QW W (v.grad x) := hWrelax v
      _ = energy (ZW W) v := by rw [hQZ]; rfl
  have hRelaxLe : relaxedEnergy (ENNReal.ofReal p) Ω W v ≤
      affineRelaxedEnergy (ENNReal.ofReal p) Ω W v :=
    relaxedEnergy_le_affineRelaxedEnergy v
  refine ⟨le_antisymm hRelaxLe ?_, le_antisymm hAffineLe ?_⟩
  · rw [hRelaxEq]
    exact hAffineLe
  · rw [← hRelaxEq]
    exact hRelaxLe

/-- **FundamentalLemmma1, operator equality under the hypotheses used in §2.1.** For
`p`-growth cell envelopes and coercive integrands, the affine weak relaxation equals the full
weak relaxation; both are the integral of `ZW`. The first equality is precisely the
`\overline I_aff = \overline{ZI}_aff` conclusion of the article's fundamental lemma in this
plane setting. The second records the envelope representation needed by `GeneralThRelax-bis`.
The affine-target recovery sequence itself is available without the growth assumption in
`fundamentalLemmma1_affine_recovery`. -/
theorem fundamentalLemmma1_affine_operator_equality
    (hAF : CitedAcerbiFusco3x2)
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v =
        affineRelaxedEnergy (ENNReal.ofReal p) Ω W v ∧
      affineRelaxedEnergy (ENNReal.ofReal p) Ω W v = energy (ZW W) v :=
  generalThRelax_bis_affine_3x2 hAF p Ω W hΩ hp hZGrowth hCoer

/-- **FundamentalLemmma1 as stated in §2.1.** The relaxation over affine sequences of the
original density equals the affine relaxation of its cell envelope. Here the statement is
specialized to `3×2` and to the standing hypotheses of `GeneralThRelax` (finite `p`-growth
envelope, coercivity, and the quoted Acerbi--Fusco theorem). The fixed affine-target recovery
inequality above does not require `p`-growth. -/
theorem fundamentalLemmma1_affine_relaxations_equal
    (hAF : CitedAcerbiFusco3x2)
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      affineRelaxedEnergy (ENNReal.ofReal p) Ω W v =
        affineRelaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v := by
  have hgeneral := generalThRelax_bis_3x2 hAF p Ω W hΩ hp hZGrowth hCoer
  obtain ⟨_hWrelax, hZrelax⟩ := hgeneral
  have hZWleW : ZW W ≤ W := by
    intro F
    calc
      ZW W F = Homogenization.Zaff W F :=
        (congrFun (Zaff_eq_ZW W) F).symm
      _ ≤ W F := Homogenization.Zaff_le W F
  have hAffineMono : affineRelaxedEnergy (ENNReal.ofReal p) Ω (ZW W) ≤
      affineRelaxedEnergy (ENNReal.ofReal p) Ω W := by
    intro v
    unfold affineRelaxedEnergy
    apply iInf_mono
    intro u
    apply iInf_mono
    intro hu
    exact Filter.liminf_le_liminf
      (Filter.Eventually.of_forall fun n => by
      unfold energy
      exact lintegral_mono fun x => hZWleW ((u n).grad x))
      (by isBoundedDefault) (by isBoundedDefault)
  intro v
  apply le_antisymm
  · calc
      affineRelaxedEnergy (ENNReal.ofReal p) Ω W v = energy (ZW W) v :=
        (fundamentalLemmma1_affine_operator_equality hAF p Ω W hΩ hp
          hZGrowth hCoer v).2
      _ = relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v := (hZrelax v).symm
      _ ≤ affineRelaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v :=
        relaxedEnergy_le_affineRelaxedEnergy v
  · exact hAffineMono v

end

end BenBelgacemBennequin
