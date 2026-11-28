/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Théorème `ThMemb2`** (Théorème 3.2) : si `W` est continue, coercive, vérifie `Cst1` et
`Hyp3Example:m=N`, alors `I_mem = Γ(π)-lim_{ε→0} I_ε` avec `W_mem = 𝒵W₀`.

Assemblage (§3.1.2–3.1.3) :
* Γ-liminf : Proposition `det>0Prop1` (`Ibar_le_GammaLiminf`) ;
* Γ-limsup : Proposition `det>0Prop3` (`gammaLimsup_energyRed_le_IdiffStar`) et l'égalité (37)
  `Ī = Ī_diff*` (`Ibar_eq_IdiffStar`) ;
* représentation intégrale `Ī = ∫_Σ 𝒵W₀(∇·)` (`Ibar_eq_integral_ZW`).

Résultats admis (formalisés par un collègue), en hypothèses : Th. 2.1, Th. `ThExample:m=N+1`,
Th. 4.3 et Th. 4.4 (Ben Belgacem–Bennequin). La Γ-convergence est prise, comme dans tout le
projet, pour la topologie de `Lᵖ` sur `W^{1,p}(Σ;ℝ³)` (forme `EquivGammaPi-Gamma`).
-/
import Det3D2D.Section3.Membrane
import Det3D2D.Section3.GammaLiminf

open Set Filter Topology MeasureTheory Homogenization Det3D2D.Sec2
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {S : Set (Sp 2)}

/-- `I_mem = Ī`. -/
lemma memEnergy_eq_Ibar {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hTh21 : CitedGeneralThRelax 2 3 p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hcoer : IsCoercive3 p W) (hgrowth : GrowthDetPos p W)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (hZWGrowth : GrowthP p (ZW (W0 W)))
    (hGood : BenBelgacemBennequin.GoodDomain S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) : memEnergy W u = Ibar W u := by
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (1 - (ENNReal.ofReal p)⁻¹)⁻¹ :=
    ENNReal.holderConjugate_iff.2 (by
      rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hP1)])
  exact (Ibar_eq_integral_ZW hp (q := (1 - (ENNReal.ofReal p)⁻¹)⁻¹) hTh21 hW hcoer hgrowth
    hZWGrowth hSo hSb hSL hGood u).symm

/-- **Théorème `ThMemb2`** (Théorème 3.2). -/
theorem theorem32 {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hBBB : CitedBenBelgacemBennequin (ENNReal.ofReal p))
    (hTh43 : CitedTh43 (ENNReal.ofReal p)) (hTh21 : CitedGeneralThRelax 2 3 p)
    {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive3 p W) (hdetW : DetPos W) (hgrowth : GrowthDetPos p W)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (hGood : BenBelgacemBennequin.GoodDomain S) :
    Theorem32Statement (ENNReal.ofReal p) S W := by
  intro u
  have hZWGrowth : GrowthP p (ZW (W0 W)) := growthP_ZW_W0_of_growthDetPos hp hgrowth
  rw [memEnergy_eq_Ibar hp hTh21 hW hcoer hgrowth hSo hSb hSL
    hZWGrowth hGood u]
  refine ⟨Ibar_le_GammaLiminf hp.le hW hcoer hSo hSb u, ?_⟩
  rw [Ibar_eq_IdiffStar hp.le hBBB hTh43 hW hcoer hgrowth hSo hSb hSL u]
  exact gammaLimsup_energyRed_le_IdiffStar (by linarith) hW hdetW hgrowth hSo hSb u

end Sec3

end Det3D2D
