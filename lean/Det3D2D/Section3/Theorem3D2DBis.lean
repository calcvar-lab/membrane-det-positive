/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Remarque `ample-integrand`, seconde partie : Théorème `3D-2DTheoremBis`.** Si `W` est
borélienne, coercive et satisfait (`Hyp1Example:m=N`), alors `I_mem = Γ(π)-lim I_ε` avec
`W_mem = 𝒵W₀` — sans continuité de `W`, sans (`AdditionalCond`) ni (`Cst1prime`).

Résultats admis (hypothèses explicites, aucun axiome) :
* `CitedGeneralThRelax 3 3 p` (Théorème 2.1) ;
* `CitedLeDretRaoult p` (Théorème `LeDretRaoult`, [Le Dret–Raoult 1995]) ;
* `CitedCorExampleNBis p` : la conclusion `𝒵W(F) ≤ c(1+|F|ᵖ)` établie dans la preuve du
  Corollaire `CorollaryExample:m=NBis` (§2).

Preuve de l'article : `Γ(π)-lim 𝒵I_ε` par Le Dret–Raoult appliqué à `𝒵W` (continue par
Fonseca (c), `citedZaffLocLip`), puis `DimensionReductionAmpleTheorem` et `𝒵[𝒵W]₀ = 𝒵W₀`.
Dans la formalisation, `Σ_ε = Σ × ]−ε/2, ε/2[` est remis à l'échelle en `Σ₁` et `W_ε = W/ε`
devient `W(∇_ε ·)` (comme pour les Théorèmes 3.1 et 3.2).
-/
import Det3D2D.Section3.AvgMap
import Det3D2D.Section3.ZaffSlice
import Det3D2D.Section3.Theorem31
import Homogenization.EnvelopeGrowth
import Homogenization.Jensen

open Set Filter Topology MeasureTheory Homogenization Det3D2D.Sec2
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Les résultats admis -/

/-- **Théorème `LeDretRaoult`, admis.** Pour `W` continue, coercive et à croissance d'ordre `p`,
`I_mem = Γ(π)-lim I_ε` avec `W_mem = 𝒵W₀` (`= 𝒬W₀`). -/
def CitedLeDretRaoult (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] : Prop :=
  ∀ (S : Set (Sp 2)) (W : M33 → ℝ≥0∞), IsOpen S → Bornology.IsBounded S →
    HasLipschitzBoundary S → BenBelgacemBennequin.GoodDomain S → 1 < p →
      Continuous W → IsCoercive3 p W → GrowthP p W →
      Theorem32Statement (ENNReal.ofReal p) S W

/-- **Corollaire `CorollaryExample:m=NBis` (partie croissance), admis** : si `W` satisfait
(`Hyp1Example:m=N`), alors `𝒵W(F) ≤ c(1+|F|ᵖ)`. -/
def CitedCorExampleNBis (p : ℝ) : Prop :=
  1 < p → ∀ W : M33 → ℝ≥0∞, GrowthDetNe p W → GrowthP p (ZW W)

/-! ### Outils -/

/-- `diag(1, 1, ε⁻¹)` comme isomorphisme. -/
noncomputable def diagScaleCLE {ε : ℝ} (hε : ε ≠ 0) : Sp 3 ≃L[ℝ] Sp 3 :=
  ContinuousLinearEquiv.equivOfInverse (diagScale ε) (diagScale ε⁻¹)
    (fun y => by funext i; fin_cases i <;> simp [diagScale, hε])
    (fun y => by funext i; fin_cases i <;> simp [diagScale, hε])

lemma norm_diagScale_le (c : ℝ) : ‖diagScale c‖ ≤ 1 + |c⁻¹| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hy := norm_le_pi_norm y i
  have h1 : ‖y‖ ≤ (1 + |c⁻¹|) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) (by
    linarith [abs_nonneg c⁻¹])
  fin_cases i
  · simpa [diagScale] using hy.trans h1
  · simpa [diagScale] using hy.trans h1
  · simp only [diagScale, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    calc |c⁻¹| * |y 2| ≤ (1 + |c⁻¹|) * ‖y‖ := by
          gcongr
          · linarith
          · simpa using norm_le_pi_norm y 2

lemma scaleGrad_scaleGrad_inv {ε : ℝ} (hε : ε ≠ 0) (G : M33) :
    scaleGrad ε⁻¹ (scaleGrad ε G) = G := by
  ext y i
  simp only [scaleGrad, ContinuousLinearMap.comp_apply]
  rw [show diagScale ε (diagScale ε⁻¹ y) = y from by
    funext j; fin_cases j <;> simp [diagScale, hε]]

lemma continuous_scaleGrad (ε : ℝ) : Continuous (scaleGrad ε) :=
  continuous_id.clm_comp continuous_const

/-- Coercivité de `W(∇_ε ·)` pour `ε ≠ 0`. -/
lemma isCoerciveP_scaleGrad {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} (hcoer : IsCoercive3 p W)
    {ε : ℝ} (hε : ε ≠ 0) : Weak.IsCoerciveP p (fun G => W (scaleGrad ε G)) := by
  obtain ⟨C, hC, hCW⟩ := hcoer
  set K : ℝ := 1 + |ε|
  have hK : 0 < K := by positivity
  refine ⟨C / K ^ p, by positivity, fun G => le_trans ?_ (hCW (scaleGrad ε G))⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hG : ‖G‖ ≤ ‖scaleGrad ε G‖ * K := by
    conv_lhs => rw [← scaleGrad_scaleGrad_inv hε G]
    refine ((scaleGrad ε G).opNorm_comp_le _).trans ?_
    gcongr
    simpa [K, inv_inv] using norm_diagScale_le ε⁻¹
  have h1 : ‖G‖ ^ p ≤ (‖scaleGrad ε G‖ * K) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) hG hp0.le
  rw [Real.mul_rpow (norm_nonneg _) hK.le] at h1
  calc C / K ^ p * ‖G‖ ^ p ≤ C / K ^ p * (‖scaleGrad ε G‖ ^ p * K ^ p) := by gcongr
    _ = C * ‖scaleGrad ε G‖ ^ p := by
        field_simp

/-- `𝒵[W(∇_ε ·)](G) = 𝒵W(∇_ε G)`. -/
lemma Zaff_scaleGrad {W : M33 → ℝ≥0∞} {ε : ℝ} (hε : ε ≠ 0) (G : M33) :
    Zaff (fun H => W (scaleGrad ε H)) G = Zaff W (scaleGrad ε G) :=
  Zaff_comp_clm (diagScaleCLE hε) W G

/-- `W(∇_ε ·)` est `p`-ample si `𝒵W` est à croissance d'ordre `p`. -/
lemma isPAmple_scaleGrad {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} (hZ : GrowthP p (ZW W))
    {ε : ℝ} (hε : ε ≠ 0) : IsPAmple p (fun G => W (scaleGrad ε G)) := by
  obtain ⟨c, hc, hcZ⟩ := hZ
  set K : ℝ := 1 + |ε⁻¹|
  have hK : 0 < K := by positivity
  refine ⟨c * (1 + K ^ p), by positivity, fun G => ?_⟩
  change Zaff (fun H => W (scaleGrad ε H)) G ≤ _
  rw [Zaff_scaleGrad hε]
  refine (hcZ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hG : ‖scaleGrad ε G‖ ≤ ‖G‖ * K := (G.opNorm_comp_le _).trans (by
    gcongr; exact norm_diagScale_le ε)
  have h1 : ‖scaleGrad ε G‖ ^ p ≤ ‖G‖ ^ p * K ^ p := by
    rw [← Real.mul_rpow (norm_nonneg _) hK.le]
    exact Real.rpow_le_rpow (norm_nonneg _) hG hp0.le
  have hKp : 0 ≤ K ^ p := by positivity
  have hGp : 0 ≤ ‖G‖ ^ p := by positivity
  nlinarith

/-- `𝒵W` est continue dès qu'elle est finie (Fonseca (c), `citedZaffLocLip`). -/
lemma continuous_Zaff_of_growth {p : ℝ} {W : M33 → ℝ≥0∞} (hZ : GrowthP p (ZW W)) :
    Continuous (ZW W) := by
  obtain ⟨c, hc, hcZ⟩ := hZ
  have hfin : ∀ F, ZW W F ≠ ⊤ := fun F => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcZ F)
  have hdom : interior (Homogenization.dom (Zaff W)) = univ := by
    rw [show Homogenization.dom (Zaff W) = univ from eq_univ_of_forall fun F => lt_top_iff_ne_top.2 (hfin F),
      interior_univ]
  have hreal : Continuous fun F => (ZW W F).toReal := by
    refine continuous_iff_continuousAt.2 fun F => ?_
    obtain ⟨K, s, hs, hK⟩ := citedZaffLocLip (N := 3) (m := 3) W F (by rw [hdom]; trivial)
    exact (hK.continuousOn.continuousAt hs)
  have : ZW W = fun F => ENNReal.ofReal (ZW W F).toReal :=
    funext fun F => (ENNReal.ofReal_toReal (hfin F)).symm
  rw [this]
  exact ENNReal.continuous_ofReal.comp hreal

/-- Coercivité de `𝒵W`. -/
lemma isCoercive3_Zaff {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {W : M33 → ℝ≥0∞}
    (hcoer : IsCoercive3 p W) : IsCoercive3 p (ZW W) := by
  obtain ⟨C, hC, hCW⟩ := hcoer
  refine ⟨C, hC, fun F => ?_⟩
  have h := Zaff_mono (L := fun ξ : M33 => ENNReal.ofReal ((⟨C, hC.le⟩ : ℝ≥0) * ‖ξ‖ ^ p))
    (L' := W) (fun ξ => hCW ξ) F
  have hc := congrFun ((convexENN_coercive (N := 3) (m := 3) (p := p) ⟨C, hC.le⟩).Zaff_eq) F
  exact le_trans (le_of_eq hc.symm) h

/-- La Γ-convergence ne dépend que des `ε > 0`. -/
lemma gammaConverges_congr {X : Type*} [TopologicalSpace X] {F G : ℝ → X → ℝ≥0∞}
    {I : X → ℝ≥0∞} (h : ∀ ε > 0, F ε = G ε) (hF : GammaConverges F I) :
    GammaConverges G I := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, F ε u = G ε u :=
    eventually_nhdsWithin_of_forall fun ε hε u => by rw [h ε hε]
  intro u
  refine ⟨(hF u).1.trans (GammaLiminf_mono (hev.mono fun ε h u => (h u).le) u),
    (GammaLimsup_mono (hev.mono fun ε h u => (h u).ge) u).trans (hF u).2⟩

/-! ### Le théorème -/

/-- **Théorème `3D-2DTheoremBis`.** Si `W` est borélienne, coercive et satisfait
(`Hyp1Example:m=N`), alors `I_mem = Γ(π)-lim I_ε` avec `W_mem = 𝒵W₀`. -/
theorem theorem3D2DBis {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hTh21 : CitedGeneralThRelax 3 3 p) (hLDR : CitedLeDretRaoult p)
    (hCor : CitedCorExampleNBis p) {W : M33 → ℝ≥0∞} (hWm : Measurable W)
    (hcoer : IsCoercive3 p W) (hgrowth : GrowthDetNe p W) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (hDomain : BenBelgacemBennequin.GoodDomain S)
    (hThinGood : BenBelgacemBennequin.GoodDomain (thin S))
    (hThinLip : HasLipschitzBoundary (thin S)) :
    Theorem32Statement (ENNReal.ofReal p) S W := by
  have hp0 : 0 < p := by linarith
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hq : ENNReal.HolderConjugate (ENNReal.ofReal p) (1 - (ENNReal.ofReal p)⁻¹)⁻¹ :=
    ENNReal.holderConjugate_iff.2 (by
      rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hP1)])
  -- `𝒵W` : croissance, continuité, coercivité
  have hZg := hCor hp W hgrowth
  have hLR := hLDR S (ZW W) hSo hSb hSL hDomain hp
    (continuous_Zaff_of_growth hZg) (isCoercive3_Zaff hcoer) hZg
  -- `𝒵[𝒵W]₀ = 𝒵W₀`
  have hmem : memEnergy (P := ENNReal.ofReal p) (S := S) (ZW W) = memEnergy W := by
    funext ψ
    simp only [memEnergy, ZW, Zaff_W0_Zaff hWm]
  -- le Théorème `DimensionReductionAmpleTheorem`
  set π : ℝ → W1p 3 3 (ENNReal.ofReal p) (thin S) → W1p 2 3 (ENNReal.ofReal p) S :=
    fun _ => avgW1p hp.le hSo hSb
  have hZ : GammaConverges (fun ε => RedFun (π ε)
      (Weak.JInt (ZW (fun G => W (scaleGrad ε G))))) (memEnergy W) := by
    rw [← hmem]
    refine gammaConverges_congr (fun ε hε => ?_) hLR
    funext ψ
    rw [← RedFun_avgW1p_eq_energyRed hp.le hSo hSb]
    congr 1
    funext u
    simp only [Weak.JInt, ZW, Zaff_scaleGrad hε.ne']
  have h := dimensionReductionAmpleTheorem (N := 3) (m := 3) (k := 2)
    (q := (1 - (ENNReal.ofReal p)⁻¹)⁻¹) hp hTh21
    (Ωε := fun _ => thin S) π
    (fun _ _ => piWeakCompat_avgW1p (q := (1 - (ENNReal.ofReal p)⁻¹)⁻¹) hp hSo hSb hSL) (fun ε G => W (scaleGrad ε G))
    (fun ε _ => hWm.comp (continuous_scaleGrad ε).measurable)
    (fun ε hε => isCoerciveP_scaleGrad hp0 hcoer hε.ne')
    (fun ε hε => isPAmple_scaleGrad hp0 hZg hε.ne')
    (fun _ _ => hThinGood) (fun _ _ => hThinLip) (memEnergy W) hZ
  refine gammaConverges_congr (fun ε _ => ?_) h
  funext ψ
  exact RedFun_avgW1p_eq_energyRed hp.le hSo hSb W ε ψ

end Sec3

end Det3D2D
