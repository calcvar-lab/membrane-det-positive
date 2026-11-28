/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Représentation intégrale de `Ī`** (§3.1.3) : par le Théorème 2.1 et la croissance de
`𝒵W₀` obtenue de notre preuve du cas membrane de `ThExample:m=N+1`, `Ī = I_mem` avec
`W_mem = 𝒵W₀` :

* `Ibar_eq_integral_ZW` : `Ī(ψ) = ∫_Σ 𝒵W₀(∇ψ)` (relaxée `Lᵖ` du Lean ; le pont avec la relaxée
  faible de l'article est `IbarWeak_eq_Ibar`) ;
* `IdiffStar_eq_integral_ZW` : avec l'égalité (37), `Ī_diff*(ψ) = ∫_Σ 𝒵W₀(∇ψ)`.
-/
import Det3D2D.Section2.Cited
import Det3D2D.Section3.ExtConst
import BenBelgacemBennequin.IntroChapter2
import Det3D2D.Bridge.Definitions

set_option maxHeartbeats 1500000

open Set Filter Topology MeasureTheory Homogenization Det3D2D.Weak Det3D2D.Sec2
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {S : Set (Sp 2)}

lemma holderConjugate_ne_top {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    [h : ENNReal.HolderConjugate (ENNReal.ofReal p) q] : q ≠ ∞ := by
  intro hq
  have := (ENNReal.holderConjugate_iff.1 h)
  rw [hq, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at this
  have : p = 1 := by
    have h1 := congrArg ENNReal.toReal this
    rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at h1
  linarith

/-- `W₀` vérifie (`HypExample:m=N+1`). -/
lemma hypExampleNp1_W0 {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} (hgrowth : GrowthDetPos p W) :
    HypExampleNp1 p (W0 W) := by
  obtain ⟨c, hc, hcW⟩ := W0_growth hp0 hgrowth 1 one_pos
  exact ⟨1, one_pos, c, hc, hcW⟩

/-- The membrane specialization of `ThExample:m=N+1` is proved in Chapter 2. Convert the
article's operator-norm `GrowthDetNe` assumption to the Frobenius-norm `Hyp1` convention. -/
lemma growthDetNe_to_Hyp1 {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞}
    (hgrowth : GrowthDetNe p W) :
    BenBelgacemBennequin.Hyp1 p W := by
  obtain ⟨K, hK, hKbound⟩ :=
    BenBelgacemBennequin.DacorognaRelax.norm_le_frob (m := 3) (N := 3)
  intro δ hδ
  obtain ⟨c, hc, hbound⟩ := hgrowth δ hδ
  refine ⟨c * (1 + K ^ p), mul_pos hc (by positivity), fun F hF => ?_⟩
  have hnorm : ‖F‖ ^ p ≤ K ^ p * matrixFrobeniusNorm F ^ p := by
    calc
      ‖F‖ ^ p ≤ (K * matrixFrobeniusNorm F) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hKbound F) hp0.le
      _ = K ^ p * matrixFrobeniusNorm F ^ p :=
        Real.mul_rpow hK.le (norm_nonneg _)
  have hdet : δ ≤ |BenBelgacemBennequin.matDet F| := by
    simpa [det33] using hF
  have hbase : 0 ≤ matrixFrobeniusNorm F ^ p := Real.rpow_nonneg (norm_nonneg _) p
  have hfactor : 1 + K ^ p * matrixFrobeniusNorm F ^ p ≤
      (1 + K ^ p) * (1 + matrixFrobeniusNorm F ^ p) := by
    nlinarith [Real.rpow_nonneg hK.le p]
  calc
    W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := hbound F hdet
    _ ≤ ENNReal.ofReal (c * (1 + K ^ p * matrixFrobeniusNorm F ^ p)) := by
      gcongr
    _ ≤ ENNReal.ofReal (c * ((1 + K ^ p) *
          (1 + matrixFrobeniusNorm F ^ p))) := by
      gcongr
    _ = ENNReal.ofReal (c * (1 + K ^ p) *
          (1 + matrixFrobeniusNorm F ^ p)) := by ring_nf

/-- Convert the positive-determinant growth assumption to the local Frobenius-norm `Hyp3`. -/
lemma growthDetPos_to_Hyp3 {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞}
    (hgrowth : GrowthDetPos p W) : BenBelgacemBennequin.Hyp3 p W := by
  obtain ⟨K, hK, hKbound⟩ :=
    BenBelgacemBennequin.exists_operator_norm_le_frobenius (m := 3) (N := 3)
  intro δ hδ
  obtain ⟨c, hc, hbound⟩ := hgrowth δ hδ
  refine ⟨c * (1 + K ^ p), mul_pos hc (by positivity), fun F hF => ?_⟩
  have hdet : δ ≤ BenBelgacemBennequin.matDet F := by
    simpa [det33] using hF
  have hnorm : ‖F‖ ^ p ≤ K ^ p * matrixFrobeniusNorm F ^ p := by
    calc
      ‖F‖ ^ p ≤ (K * matrixFrobeniusNorm F) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hKbound F) hp0.le
      _ = K ^ p * matrixFrobeniusNorm F ^ p :=
        Real.mul_rpow hK.le (by unfold matrixFrobeniusNorm; positivity)
  have hfactor : 1 + K ^ p * matrixFrobeniusNorm F ^ p ≤
      (1 + K ^ p) * (1 + matrixFrobeniusNorm F ^ p) := by
    have hKp : 0 ≤ K ^ p := by positivity
    have hFp : 0 ≤ matrixFrobeniusNorm F ^ p := by
      exact Real.rpow_nonneg (by unfold matrixFrobeniusNorm; positivity) p
    nlinarith [mul_nonneg hKp hFp]
  calc
    W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := hbound F hdet
    _ ≤ ENNReal.ofReal (c * (1 + K ^ p * matrixFrobeniusNorm F ^ p)) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
    _ ≤ ENNReal.ofReal (c * (1 + K ^ p) *
        (1 + matrixFrobeniusNorm F ^ p)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        c * (1 + K ^ p * matrixFrobeniusNorm F ^ p) ≤
            c * ((1 + K ^ p) * (1 + matrixFrobeniusNorm F ^ p)) :=
          mul_le_mul_of_nonneg_left hfactor hc.le
        _ = c * (1 + K ^ p) * (1 + matrixFrobeniusNorm F ^ p) := by ring

/-- Translate a locally proved Frobenius growth estimate for the membrane cell envelope to
the operator-norm convention of the colleague's section. -/
lemma growthP_ZW_W0_of_localGrowth {p : ℝ} {W : M33 → ℝ≥0∞}
    (hp : 0 < p)
    (hHasGrowth : BenBelgacemBennequin.HasGrowth p
      (BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W))) :
    GrowthP p (ZW (W0 W)) := by
  have hW0 : BenBelgacemBennequin.W0 W = Det3D2D.Sec3.W0 W := by
    funext ξ
    simp only [BenBelgacemBennequin.W0, Det3D2D.Sec3.W0]
    apply iInf_congr
    intro ζ
    congr 1
    ext x i
    have hcoords : (![x 0, x 1] : Sp 2) = fun j : Fin 2 => x (Fin.castSucc j) := by
      ext j
      fin_cases j <;> simp
    simp [BenBelgacemBennequin.matJoin, Det3D2D.Sec3.aug,
      Det3D2D.Sec3.proj12, hcoords]
  have hHasGrowth' : BenBelgacemBennequin.HasGrowth p
      (BenBelgacemBennequin.ZW (Det3D2D.Sec3.W0 W)) := by
    simpa [hW0] using hHasGrowth
  have hZW (F : M32) : BenBelgacemBennequin.ZW (Det3D2D.Sec3.W0 W) F = ZW (W0 W) F := by
    rw [BenBelgacemBennequin.ZW_eq_Zaff]
  obtain ⟨c, hc, hbound⟩ := hHasGrowth'
  let K : ℝ := Real.sqrt (Fintype.card (Fin 3 × Fin 2) : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKbound (F : M32) : matrixFrobeniusNorm F ≤ K * ‖F‖ := by
    simpa [K] using BenBelgacemBennequin.matrixFrobeniusNorm_le_sqrt_card_mul_norm 3 2 F
  refine ⟨c * (1 + K ^ p), mul_pos hc (by positivity), fun F => ?_⟩
  have hFrob_nonneg : 0 ≤ matrixFrobeniusNorm F := by
    unfold matrixFrobeniusNorm
    positivity
  have hnorm : matrixFrobeniusNorm F ^ p ≤ K ^ p * ‖F‖ ^ p := by
    calc
      matrixFrobeniusNorm F ^ p ≤ (K * ‖F‖) ^ p :=
        Real.rpow_le_rpow hFrob_nonneg (hKbound F) (by linarith)
      _ = K ^ p * ‖F‖ ^ p := Real.mul_rpow hK.le (norm_nonneg _)
  have hbase : 0 ≤ ‖F‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
  have hfactor : 1 + K ^ p * ‖F‖ ^ p ≤ (1 + K ^ p) * (1 + ‖F‖ ^ p) := by
    nlinarith [Real.rpow_nonneg hK.le p]
  have hB := hbound F
  calc
    ZW (W0 W) F = BenBelgacemBennequin.ZW (Det3D2D.Sec3.W0 W) F := (hZW F).symm
    _ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm F ^ p)) := hbound F
    _ ≤ ENNReal.ofReal (c * ((1 + K ^ p) * (1 + ‖F‖ ^ p))) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        c * (1 + matrixFrobeniusNorm F ^ p) ≤ c *
            (1 + K ^ p * ‖F‖ ^ p) := by gcongr
        _ ≤ c * ((1 + K ^ p) * (1 + ‖F‖ ^ p)) := by
          gcongr
    _ = ENNReal.ofReal ((c * (1 + K ^ p)) * (1 + ‖F‖ ^ p)) := by congr 1 <;> ring

/-- Chapter 2 proves the growth estimate under the absolute-determinant `Hyp1` assumption. -/
lemma growthP_ZW_W0_of_growthDetNe {p : ℝ} (hp : 1 < p) {W : M33 → ℝ≥0∞}
    (hgrowth : GrowthDetNe p W) : GrowthP p (ZW (W0 W)) := by
  have hHyp1 : BenBelgacemBennequin.Hyp1 p W :=
    growthDetNe_to_Hyp1 (by linarith) hgrowth
  have hHasGrowth : BenBelgacemBennequin.HasGrowth p
      (BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W)) :=
    BenBelgacemBennequin.thExample_mNplus1_membrane_proof
      (p := p) (W := W) hp hHyp1
  exact growthP_ZW_W0_of_localGrowth (by linarith) hHasGrowth

/-- Chapter 2's positive-determinant variant supplies exactly the growth required by ThMemb2. -/
lemma growthP_ZW_W0_of_growthDetPos {p : ℝ} (hp : 1 < p) {W : M33 → ℝ≥0∞}
    (hgrowth : GrowthDetPos p W) : GrowthP p (ZW (W0 W)) := by
  have hHyp3 : BenBelgacemBennequin.Hyp3 p W :=
    growthDetPos_to_Hyp3 (by linarith) hgrowth
  have hHasGrowth : BenBelgacemBennequin.HasGrowth p
      (BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W)) :=
    BenBelgacemBennequin.thExample_mNplus1_membrane_of_Hyp3
      (p := p) (W := W) hp hHyp3
  exact growthP_ZW_W0_of_localGrowth (by linarith) hHasGrowth

/-- **`Ī = ∫_Σ 𝒵W₀(∇·)`** (Théorème 2.1 et preuve du cas membrane de `ThExample:m=N+1`,
avec le pont faible/`Lᵖ`). -/
theorem Ibar_eq_integral_ZW {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q]
    (hTh21 : CitedGeneralThRelax 2 3 p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hcoer : IsCoercive3 p W) (hgrowth : GrowthDetPos p W)
    (hZWGrowth : GrowthP p (ZW (W0 W)))
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (hGood : BenBelgacemBennequin.GoodDomain S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) :
    Ibar W u = ∫⁻ x in S, ZW (W0 W) (u.grad x) := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le (p := q) (q := ENNReal.ofReal p)⟩
  have hq := holderConjugate_ne_top hp (q := q)
  have hmeas : Measurable (W0 W) := (continuous_W0 hp0 hW hcoer).measurable
  obtain ⟨c, hc, hcoer0⟩ := W0_coercive hp0 hcoer
  have hcoer0' : CoerciveP p (W0 W) := ⟨c, hc, hcoer0⟩
  rw [← IbarWeak_eq_Ibar hp0 hq hcoer hSo hSb hSL u]
  exact hTh21 hp q inferInstance (W0 W) S hmeas hGood hSL hcoer0' hZWGrowth u

/-- **`Ī_diff* = ∫_Σ 𝒵W₀(∇·)`** : égalité (37) et représentation intégrale de `Ī`. -/
theorem IdiffStar_eq_integral_ZW {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {q : ℝ≥0∞} [ENNReal.HolderConjugate (ENNReal.ofReal p) q]
    (hBBB : CitedBenBelgacemBennequin (ENNReal.ofReal p))
    (hTh43 : CitedTh43 (ENNReal.ofReal p)) (hTh21 : CitedGeneralThRelax 2 3 p)
    {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive3 p W) (hgrowth : GrowthDetPos p W) (hSo : IsOpen S)
    (hZWGrowth : GrowthP p (ZW (W0 W)))
    (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (hGood : BenBelgacemBennequin.GoodDomain S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) :
    IdiffStar W u = ∫⁻ x in S, ZW (W0 W) (u.grad x) := by
  rw [← Ibar_eq_IdiffStar hp.le hBBB hTh43 hW hcoer hgrowth hSo hSb hSL u]
  exact Ibar_eq_integral_ZW hp (q := q) hTh21 hW hcoer hgrowth hZWGrowth
    hSo hSb hSL hGood u

end Sec3

end Det3D2D
