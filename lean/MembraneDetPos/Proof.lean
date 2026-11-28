import Det3D2D.Bridge.Relaxation
import Det3D2D.Bridge.Approximation
import Det3D2D.Bridge.BBBMesh
import Det3D2D.Bridge.GammaPi
import Det3D2D.Section3.Theorem32
import MembraneDetPos.GammaPiArticle

/-!
# Assembly of the 3D-2D theorem under the constraint `det > 0`

The declarations below are copied from `Det3D2D/Final.lean` of the source project (only those
used for `ThMemb2`), with namespace `MembraneDetPos`.
-/

open MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace MembraneDetPos

open Det3D2D

/-- Discharge the corrected `GeneralThRelax` input for the membrane dimensions. -/
theorem citedGeneralThRelax_3x2 {p : ℝ} : Sec2.CitedGeneralThRelax 2 3 p := by
  intro hp q hq W S hN hW hGood hSL hCoer hGrowth u
  exact Bridge.citedGeneralThRelax_3x2_proof p hp q hq W S hW hGood hSL hCoer hGrowth u


/-- Convert the Frobenius-norm coercivity used by the membrane statement to
the operator-norm coercivity required in the thin-domain argument. -/
theorem isCoercive3_of_membraneCoercive {p : ℝ} (hp : 0 < p)
    {W : Sec3.M33 → ℝ≥0∞}
    (hcoer : BenBelgacemBennequin.IsCoercive p W) : Sec3.IsCoercive3 p W := by
  obtain ⟨C, hC, hbound⟩ := hcoer
  obtain ⟨K, hK, hKF⟩ := BenBelgacemBennequin.DacorognaRelax.norm_le_frob
    (m := 3) (N := 3)
  refine ⟨C / K ^ p, div_pos hC (by positivity), fun F => ?_⟩
  have hFrob : 0 ≤ matrixFrobeniusNorm F := by
    unfold matrixFrobeniusNorm
    positivity
  have hnorm : ‖F‖ ^ p ≤ K ^ p *
      matrixFrobeniusNorm F ^ p := by
    calc
      ‖F‖ ^ p ≤ (K * matrixFrobeniusNorm F) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hKF F) hp.le
      _ = K ^ p * matrixFrobeniusNorm F ^ p :=
        Real.mul_rpow hK.le hFrob
  have hreal : C / K ^ p * ‖F‖ ^ p ≤
      C * matrixFrobeniusNorm F ^ p := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < K ^ p)).2
    calc
      C * ‖F‖ ^ p ≤ C *
          (K ^ p * matrixFrobeniusNorm F ^ p) :=
        mul_le_mul_of_nonneg_left hnorm hC.le
      _ = K ^ p * (C * matrixFrobeniusNorm F ^ p) := by ring
      _ = C * matrixFrobeniusNorm F ^ p * K ^ p := by ring
  exact (ENNReal.ofReal_le_ofReal hreal).trans (hbound F)

/-- The paper's finite-energy constraint is the same positive-determinant
constraint used by the Section 3 statements. -/
theorem detPos_of_membraneCst1 {W : Sec3.M33 → ℝ≥0∞}
    (hdet : BenBelgacemBennequin.Cst1 W) : Sec3.DetPos W := by
  intro F
  simpa [Sec3.det33, BenBelgacemBennequin.matDet] using hdet F

/-- Translate the positive-determinant growth hypothesis from Frobenius norm
to the matrix norm used in Section 3. -/
theorem growthDetPos_of_membraneHyp3 {p : ℝ} (hp : 0 < p)
    {W : Sec3.M33 → ℝ≥0∞}
    (hgrowth : BenBelgacemBennequin.Hyp3 p W) : Sec3.GrowthDetPos p W := by
  obtain ⟨K, hK, hKbound⟩ := BenBelgacemBennequin.DacorognaRelax.frob_le_norm
    (m := 3) (N := 3)
  intro δ hδ
  obtain ⟨c, hc, hbound⟩ := hgrowth δ hδ
  refine ⟨c * (1 + K ^ p), mul_pos hc (by positivity), fun F hF => ?_⟩
  have hdet : δ ≤ BenBelgacemBennequin.matDet F := by
    simpa [Sec3.det33, BenBelgacemBennequin.matDet] using hF
  have hFrob : 0 ≤ matrixFrobeniusNorm F := by
    unfold matrixFrobeniusNorm
    positivity
  have hnorm : matrixFrobeniusNorm F ^ p ≤ K ^ p * ‖F‖ ^ p := by
    calc
      matrixFrobeniusNorm F ^ p ≤ (K * ‖F‖) ^ p :=
        Real.rpow_le_rpow hFrob (hKbound F) hp.le
      _ = K ^ p * ‖F‖ ^ p := Real.mul_rpow hK.le (norm_nonneg _)
  have hfac : 1 + K ^ p * ‖F‖ ^ p ≤ (1 + K ^ p) * (1 + ‖F‖ ^ p) := by
    nlinarith [Real.rpow_nonneg hK.le p, Real.rpow_nonneg (norm_nonneg F) p]
  calc
    W F ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm F ^ p)) := hbound F hdet
    _ ≤ ENNReal.ofReal (c * (1 + K ^ p * ‖F‖ ^ p)) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
    _ ≤ ENNReal.ofReal (c * ((1 + K ^ p) * (1 + ‖F‖ ^ p))) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hfac hc.le
    _ = ENNReal.ofReal (c * (1 + K ^ p) * (1 + ‖F‖ ^ p)) := by
      congr 1 <;> ring


/-- `ThMemb2` after discharging `GeneralThRelax` and `CitedTh43`.
Only the Ben Belgacem–Bennequin approximation input remains explicit. -/
theorem theorem32_after_approximation {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hBBB : Sec3.CitedBenBelgacemBennequin (ENNReal.ofReal p))
    {S : Set (Sp 2)}
    (hGood : BenBelgacemBennequin.GoodDomain S) (hSL : HasLipschitzBoundary S)
    {W : Sec3.M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : Sec3.IsCoercive3 p W) (hdetW : Sec3.DetPos W)
    (hgrowth : Sec3.GrowthDetPos p W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S) :
    Sec3.Theorem32Statement (ENNReal.ofReal p) S W := by
  have hP1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (le_of_lt hp)
  have hPtop : ENNReal.ofReal p < ⊤ := lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  exact Sec3.theorem32 hp hBBB (Bridge.citedTh43_of_local_proof hP1 hPtop)
    citedGeneralThRelax_3x2 hW hcoer hdetW hgrowth
    hSo hSb hSL hGood

/-- `ThMemb2` with both approximation inputs discharged by the local mesh
construction and the proved density theorem. -/
theorem theorem32_unconditional {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {S : Set (Sp 2)}
    (hGood : BenBelgacemBennequin.GoodDomain S) (hSL : HasLipschitzBoundary S)
    {W : Sec3.M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : Sec3.IsCoercive3 p W) (hdetW : Sec3.DetPos W)
    (hgrowth : Sec3.GrowthDetPos p W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S) :
    Sec3.Theorem32Statement (ENNReal.ofReal p) S W := by
  exact theorem32_after_approximation hp Bridge.citedBenBelgacemBennequin_proof
    hGood hSL hW hcoer hdetW hgrowth hSo hSb

/-- The membrane hypotheses for `ThMemb2` yield the Section 3.2 theorem
statement after translating the coercivity, determinant, and growth conventions. -/
theorem theorem32_of_thMemb2_hypotheses {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {S : Set (Sp 2)}
    (hGood : BenBelgacemBennequin.GoodDomain S)
    (hLip : BenBelgacemBennequin.IsLipschitzDomain S)
    {W : Sec3.M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : BenBelgacemBennequin.IsCoercive p W)
    (hdet : BenBelgacemBennequin.Cst1 W)
    (hgrowth : BenBelgacemBennequin.Hyp3 p W) :
    Sec3.Theorem32Statement (ENNReal.ofReal p) S W := by
  have hp0 : 0 < p := by linarith
  exact theorem32_unconditional hp hGood hLip hW
    (isCoercive3_of_membraneCoercive hp0 hcoer)
    (detPos_of_membraneCst1 hdet)
    (growthDetPos_of_membraneHyp3 hp0 hgrowth)
    hGood.1 hGood.2.1

/-- Under `Hyp3`, the membrane cell envelope `ZW(W₀W)` has `p`-growth and is
finite everywhere; the finite-cell quasiconvexification formula then gives
`QW(W₀W) = ZW(W₀W)`. -/
theorem membraneQW_eq_ZW_of_Hyp3 {p : ℝ} (hp : 1 < p)
    {W : Sec3.M33 → ℝ≥0∞}
    (hgrowth : BenBelgacemBennequin.Hyp3 p W) :
    BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) =
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W) := by
  have hp0 : 0 < p := by linarith
  have hgrowthDet : Sec3.GrowthDetPos p W := growthDetPos_of_membraneHyp3 hp0 hgrowth
  have hGrowthSec : Sec2.GrowthP p (Homogenization.Zaff (Sec3.W0 W)) :=
    Sec3.growthP_ZW_W0_of_growthDetPos hp hgrowthDet
  have hGrowthVendor := Bridge.hasGrowth_of_growthP_3x2 hp0 hGrowthSec
  have hW0 : BenBelgacemBennequin.W0 W = Sec3.W0 W := by
    funext ξ
    simp only [BenBelgacemBennequin.W0, Sec3.W0]
    apply iInf_congr
    intro ζ
    congr 1
    ext x i
    have hcoords : (![x 0, x 1] : Sp 2) =
        fun j : Fin 2 => x (Fin.castSucc j) := by
      ext j
      fin_cases j <;> simp
    simp [BenBelgacemBennequin.matJoin, Sec3.aug, Sec3.proj12, hcoords]
  have hZW : BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W) =
      fun F => Homogenization.Zaff (Sec3.W0 W) F := by
    funext F
    rw [hW0, BenBelgacemBennequin.ZW_eq_Zaff]
  have hGrowth : BenBelgacemBennequin.HasGrowth p
      (BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W)) := by
    simpa only [hZW] using hGrowthVendor
  have hZfinite : ∀ F,
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W) F ≠ ⊤ := by
    obtain ⟨c, hc, hbound⟩ := hGrowth
    intro F
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound F)
  exact BenBelgacemBennequin.QW_eq_ZW_of_ZW_finite
    BenBelgacemBennequin.aff0GradientCompactApproximation_proof hZfinite


/-- `ThMemb2`: Theorem 3.2 gives `GammaPiConverges`; the membrane cell
formula is identified by finiteness of its affine-cell envelope. -/
theorem thMemb2_proof : BenBelgacemBennequin.thMemb2 := by
  intro p S W hGood hLip hp hW hcoer hdet hgrowth
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (le_of_lt hp)⟩
  let q : ℝ≥0∞ := (1 - (ENNReal.ofReal p)⁻¹)⁻¹
  have hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q := by
    dsimp [q]
    rw [ENNReal.holderConjugate_iff]
    rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.2 Fact.out)]
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) q := hq
  letI : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le (p := q)
    (q := ENNReal.ofReal p)⟩
  have hqtop : q ≠ ∞ := Sec3.holderConjugate_ne_top hp (q := q)
  have hp0 : 0 < p := by linarith
  have hcoer3 : Sec3.IsCoercive3 p W := isCoercive3_of_membraneCoercive hp0 hcoer
  have h32 : Sec3.Theorem32Statement (ENNReal.ofReal p) S W :=
    theorem32_of_thMemb2_hypotheses hp hGood hLip hW hcoer hdet hgrowth
  have hQ := membraneQW_eq_ZW_of_Hyp3 hp hgrowth
  -- Proposition 6: `I_mem = Ī`, used in the proof of Proposition 13.
  have hgrowthDet : Sec3.GrowthDetPos p W := growthDetPos_of_membraneHyp3 hp0 hgrowth
  have hIbar : ∀ u : W1p 2 3 (ENNReal.ofReal p) S, Sec3.memEnergy W u = Sec3.Ibar W u :=
    fun u => Sec3.memEnergy_eq_Ibar hp citedGeneralThRelax_3x2 hW hcoer3 hgrowthDet
      hGood.1 hGood.2.1 hLip (Sec3.growthP_ZW_W0_of_growthDetPos hp hgrowthDet) hGood u
  have hGamma := gammaPiConverges (p := p) (q := q) hqtop hp hGood.1 hGood.2.1 hLip hW
    hcoer3 h32 hIbar hQ
  exact ⟨hGamma, hQ⟩

end MembraneDetPos
