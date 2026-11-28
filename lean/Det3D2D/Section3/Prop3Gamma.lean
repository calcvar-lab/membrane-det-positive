/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.1.2 et §3.3.2 — Proposition `det>0Prop3` sous sa forme Γ :
`Γ-limsup_{ε→0} 𝓘_ε ≤ Ī_diff*`.

* `I0 W ψ = ∫_Σ W₀(∇ψ)` : la fonctionnelle `𝓘` du §3.1.1 ;
* `Cstar` : les éléments de `W^{1,p}(Σ;ℝ³)` donnés par une immersion `ψ ∈ C¹` (lipschitzienne sur
  `ℝ²`, `∂₁ψ ∧ ∂₂ψ ≠ 0` sur `Σ̄`) : c'est `C¹_*(Σ̄;ℝ³)` ;
* `IdiffStar W ψ = inf { liminf 𝓘(ψ_n) : C¹_* ∋ ψ_n → ψ }` : la fonctionnelle `Ī_diff*`.

Preuve (celle de l'article) : la Γ-limsup est séquentiellement s.c.i. (`GammaLimsup_le_liminf`
de `Homogenization`) et, pour `ψ ∈ C¹_*`, `Γ-limsup 𝓘_ε(ψ) ≤ limsup 𝓘_ε(ψ) ≤ 𝓘(ψ)`
(`limsup_energyRed_le_W0`).
-/
import Det3D2D.Section3.Prop3

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {P : ℝ≥0∞} {S : Set (Sp 2)}

/-- `𝓘(ψ) = ∫_Σ W₀(∇ψ)`. -/
noncomputable def I0 (W : M33 → ℝ≥0∞) (ψ : W1p 2 3 P S) : ℝ≥0∞ :=
  ∫⁻ x in S, W0 W (ψ.grad x)

/-- `C¹_*(Σ̄;ℝ³)` vu dans `W^{1,p}(Σ;ℝ³)` : fonction et gradient donnés par une immersion `C¹`
lipschitzienne de `ℝ²` dans `ℝ³`. -/
def Cstar (P : ℝ≥0∞) (S : Set (Sp 2)) : Set (W1p 2 3 P S) :=
  {u | ∃ ψ : Sp 2 → Tgt 3, ContDiff ℝ 1 ψ ∧ (∃ K : ℝ≥0, LipschitzWith K ψ) ∧
    (∀ x ∈ closure S, wedge (fderiv ℝ ψ x) ≠ 0) ∧ u.toFun = ψ ∧ u.grad = fderiv ℝ ψ}

/-- `Ī_diff*(ψ) = inf { liminf 𝓘(ψ_n) : C¹_* ∋ ψ_n → ψ }`. -/
noncomputable def IdiffStar [Fact (1 ≤ P)] (W : M33 → ℝ≥0∞) (u : W1p 2 3 P S) : ℝ≥0∞ :=
  ⨅ (s : ℕ → W1p 2 3 P S) (_ : ∀ n, s n ∈ Cstar P S) (_ : Tendsto s atTop (𝓝 u)),
    liminf (fun n => I0 W (s n)) atTop

/-- `𝓘_ε(ψ)` ne dépend que de la fonction `ψ` (pas du gradient faible choisi). -/
lemma energyRed_congr {W : M33 → ℝ≥0∞} {ε : ℝ} {ψ₁ ψ₂ : W1p 2 3 P S}
    (h : ψ₁.toFun = ψ₂.toFun) : energyRed W ε ψ₁ = energyRed W ε ψ₂ := by
  simp only [energyRed, h]

/-- Pour `ψ ∈ C¹_*`, `limsup_{ε→0} 𝓘_ε(ψ) ≤ 𝓘(ψ)`. -/
theorem limsup_energyRed_le_I0 {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hdetW : DetPos W) (hgrowth : GrowthDetPos p W) (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) {u : W1p 2 3 P S} (hu : u ∈ Cstar P S) :
    limsup (fun ε => energyRed W ε u) (𝓝[>] 0) ≤ I0 W u := by
  obtain ⟨ψ, hψ, ⟨K, hK⟩, hrank, hfun, hgrad⟩ := hu
  have h := limsup_energyRed_le_W0 (P := P) hp hW hdetW hgrowth hSo hSb hψ hK hrank
  have hc : ∀ ε, energyRed W ε u =
      energyRed W ε (W1p.ofLipschitz (P := P) hSo.measurableSet hSb hK) := fun ε =>
    energyRed_congr (by rw [hfun]; rfl)
  simp only [hc]
  refine h.trans (le_of_eq ?_)
  simp only [I0, hgrad]

/-- **Proposition `det>0Prop3`** : `Γ-limsup_{ε→0} 𝓘_ε ≤ Ī_diff*` (sur `W^{1,p}(Σ;ℝ³)` muni de la
topologie de `Lᵖ`), pour `Σ` ouvert borné et `W` continue vérifiant `Cst1` et `Hyp3Example:m=N`. -/
theorem gammaLimsup_energyRed_le_IdiffStar [Fact (1 ≤ P)] {p : ℝ} (hp : 0 ≤ p)
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hdetW : DetPos W) (hgrowth : GrowthDetPos p W)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (u : W1p 2 3 P S) :
    GammaLimsup (fun ε => energyRed (P := P) (S := S) W ε) u ≤ IdiffStar W u := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hlim => ?_
  refine (GammaLimsup_le_liminf _ hlim).trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  exact (GammaLimsup_le (F := fun ε => energyRed (P := P) (S := S) W ε)
    (tendsto_const_nhds (x := s n))).trans
    (limsup_energyRed_le_I0 hp hW hdetW hgrowth hSo hSb (hs n))

end Sec3

end Det3D2D
