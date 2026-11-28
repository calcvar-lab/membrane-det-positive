import MembraneDetPos.Proof
import MembraneDetPos.Lipschitz
import BenBelgacemBennequin.IntroMembraneDacorogna
import BenBelgacemBennequin.IntroChapter2
import BenBelgacemBennequin.IntroQuasiconvexification
import BenBelgacemBennequin.IntroRankOne

/-!
# Statements of the article that combine several declarations

Most numbered statements of the article are single declarations of the libraries
`BenBelgacemBennequin`, `Det3D2D` and `Homogenization` (see `lean/REGISTRY.md`). The theorems
below state, in the notation of the article, the results whose formal counterparts are split into
several declarations or use other norms.
-/

open MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace MembraneDetPos.Article

open BenBelgacemBennequin

/-- The two definitions of `W₀` coincide: the one of the statement (`matJoin`) and the one of
`Det3D2D` (`aug`). -/
theorem W0_eq_sec3 (W : Mat 3 3 → ℝ≥0∞) :
    BenBelgacemBennequin.W0 W = Det3D2D.Sec3.W0 W := by
  funext ξ
  simp only [BenBelgacemBennequin.W0, Det3D2D.Sec3.W0]
  apply iInf_congr
  intro ζ
  congr 1
  ext x i
  have hcoords : (![x 0, x 1] : Sp 2) = fun j : Fin 2 => x (Fin.castSucc j) := by
    ext j
    fin_cases j <;> simp
  simp [BenBelgacemBennequin.matJoin, Det3D2D.Sec3.aug, Det3D2D.Sec3.proj12, hcoords]

/-- **Lemma `lem:W0`.** Under `(H1)`, `(H2)`, `(H3)` and continuity: (i) `W₀` is `p`-coercive;
(ii) `W₀` is continuous; (iii) `W₀(ξ) = ∞ ⇔ ξ₁ ∧ ξ₂ = 0`; (iv) growth on `{|ξ₁ ∧ ξ₂| ≥ α}`. -/
theorem lem_W0 {p : ℝ} (hp : 1 < p) {W : Mat 3 3 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive p W) (hdet : Cst1 W) (hgrowth : Hyp3 p W) :
    (∃ c : ℝ, 0 < c ∧ ∀ ξ : Mat 3 2,
        ENNReal.ofReal (c * matrixFrobeniusNorm ξ ^ p) ≤ BenBelgacemBennequin.W0 W ξ) ∧
      Continuous (BenBelgacemBennequin.W0 W) ∧
      (∀ ξ : Mat 3 2, BenBelgacemBennequin.W0 W ξ = ⊤ ↔ Det3D2D.Sec3.wedge ξ = 0) ∧
      (∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ ξ : Mat 3 2,
        α ≤ ‖cross (membranePlaneColumn 0 ξ) (membranePlaneColumn 1 ξ)‖ →
          BenBelgacemBennequin.W0 W ξ ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm ξ ^ p))) := by
  have hp0 : 0 < p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, hCW⟩ := hcoer
    obtain ⟨D, hD, hDξ⟩ := exists_matJoin_frobenius_bound
    refine ⟨C / D ^ p, div_pos hC (Real.rpow_pos_of_pos hD p), fun ξ => ?_⟩
    simp only [BenBelgacemBennequin.W0]
    refine le_iInf fun ζ => le_trans ?_ (hCW (matJoin ξ ζ))
    apply ENNReal.ofReal_le_ofReal
    have hξ0 : 0 ≤ matrixFrobeniusNorm ξ := by
      unfold matrixFrobeniusNorm; positivity
    have hpow : matrixFrobeniusNorm ξ ^ p ≤ D ^ p * matrixFrobeniusNorm (matJoin ξ ζ) ^ p := by
      rw [← Real.mul_rpow hD.le (by unfold matrixFrobeniusNorm; positivity)]
      exact Real.rpow_le_rpow hξ0 (hDξ ξ ζ) hp0.le
    have hDp : 0 < D ^ p := Real.rpow_pos_of_pos hD p
    calc C / D ^ p * matrixFrobeniusNorm ξ ^ p
        ≤ C / D ^ p * (D ^ p * matrixFrobeniusNorm (matJoin ξ ζ) ^ p) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg hC.le hDp.le)
      _ = C * matrixFrobeniusNorm (matJoin ξ ζ) ^ p := by field_simp
  · rw [W0_eq_sec3]
    exact Det3D2D.Sec3.continuous_W0 hp0 hW (isCoercive3_of_membraneCoercive hp0 hcoer)
  · intro ξ
    rw [W0_eq_sec3]
    exact Det3D2D.Sec3.W0_eq_top_iff (detPos_of_membraneCst1 hdet) ξ
  · intro α hα
    exact W0_has_growth_of_cross_lower_bound_of_positive_det hp.le hα hgrowth

/-- **Proposition `prop:Z`.** If `𝒵f` is finite, it is continuous, quasiconvex and rank-one
convex, and `𝒬f = 𝒵f`. -/
theorem prop_Z {f : Mat 3 2 → ℝ≥0∞} (hfin : ∀ F, ZW f F ≠ ⊤) :
    Continuous (ZW f) ∧ IsQuasiconvex (ZW f) ∧ IsRankOneConvex (ZW f) ∧ QW f = ZW f := by
  have hc := continuous_ZW_of_finite_values hfin
  have hq := isQuasiconvex_ZW_of_finite_ZW aff0GradientCompactApproximation_proof hfin
  exact ⟨hc, hq, quasiconvex_finite_imp_rankOneConvex_proof 3 2 _ hc.measurable hfin hq,
    QW_eq_ZW_of_ZW_finite aff0GradientCompactApproximation_proof hfin⟩

/-- **Corollary `cor:ZW0`.** Under `(H3)`, `𝒵W₀` is finite, continuous, quasiconvex and rank-one
convex, and `𝒬W₀ = 𝒵W₀`. -/
theorem cor_ZW0 {p : ℝ} (hp : 1 < p) {W : Mat 3 3 → ℝ≥0∞} (hgrowth : Hyp3 p W) :
    (∀ F, ZW (BenBelgacemBennequin.W0 W) F ≠ ⊤) ∧ Continuous (ZW (BenBelgacemBennequin.W0 W)) ∧
      IsQuasiconvex (ZW (BenBelgacemBennequin.W0 W)) ∧
      IsRankOneConvex (ZW (BenBelgacemBennequin.W0 W)) ∧
      QW (BenBelgacemBennequin.W0 W) = ZW (BenBelgacemBennequin.W0 W) := by
  obtain ⟨c, hc, hb⟩ := thExample_mNplus1_membrane_of_Hyp3 hp hgrowth
  have hfin : ∀ F, ZW (BenBelgacemBennequin.W0 W) F ≠ ⊤ := fun F =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb F)
  exact ⟨hfin, prop_Z hfin⟩

/-- **Theorem `th:reduced`.** The reduced functionals `𝓘_ε` Γ-converge, for the topology of `Lᵖ`,
to `∫_S 𝒵W₀(∇·)`, under the hypotheses of Theorem 1. -/
theorem th_reduced {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {S : Set (Sp 2)}
    (hS : GoodDomain S) {W : Mat 3 3 → ℝ≥0∞} (hW : Continuous W) (hcoer : IsCoercive p W)
    (hdet : Cst1 W) (hgrowth : Hyp3 p W) :
    Det3D2D.Sec3.Theorem32Statement (ENNReal.ofReal p) S W :=
  theorem32_of_thMemb2_hypotheses hp hS (hasLipschitzBoundary_of_isLipschitzDomainN hS.2.2.2)
    hW hcoer hdet hgrowth

end MembraneDetPos.Article
