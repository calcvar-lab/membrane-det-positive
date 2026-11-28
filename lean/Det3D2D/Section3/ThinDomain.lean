/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§1.4 et §3.1 — Le cadre de la plaque mince.

L'article travaille sur `Σ_ε = Σ × ]-ε/2, ε/2[` avec `I_ε(φ) = ε⁻¹ ∫_{Σ_ε} W(∇φ)`. On utilise,
comme dans la preuve de la Proposition `det>0Prop1`, la forme équivalente sur le domaine fixe
`Σ₁ = Σ × ]-1/2, 1/2[` (changement de variable `x₃ ↦ ε x₃`) :
`I_ε(φ̂) = ∫_{Σ₁} W(∂₁φ̂ | ∂₂φ̂ | ε⁻¹ ∂₃φ̂)`.

* `hor y`, `y 2` : coordonnées horizontale et verticale de `y ∈ ℝ³` ;
* `thin S` : `Σ₁` ;
* `scaleGrad ε G = G ∘ diag(1, 1, ε⁻¹)` : gradient remis à l'échelle ;
* `lintegral_thin` : `∫_{Σ₁} G(x, x₃) = ∫_Σ ∫_{-1/2}^{1/2} G(x, x₃)` (Fubini).
-/
import Det3D2D.Section3.DetPositive

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal

namespace Det3D2D

namespace Sec3

/-- Coordonnée horizontale `x = (y₁, y₂)` de `y ∈ ℝ³`. -/
def hor (y : Sp 3) : Sp 2 := fun i => y (Fin.castSucc i)

lemma continuous_hor : Continuous hor := continuous_pi fun _ => continuous_apply _

lemma measurable_hor : Measurable hor := continuous_hor.measurable

/-- `Σ₁ = Σ × ]-1/2, 1/2[ ⊂ ℝ³`. -/
def thin (S : Set (Sp 2)) : Set (Sp 3) := {y | hor y ∈ S ∧ y 2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}

/-- La mesure de `]-1/2, 1/2[` vaut `1`. -/
lemma volume_Ioo_half : volume (Ioo (-1 / 2 : ℝ) (1 / 2)) = 1 := by
  rw [Real.volume_Ioo]; norm_num

/-- Le découpage `ℝ³ ≃ ℝ × ℝ²`, `y ↦ (y₃, (y₁, y₂))`, qui préserve la mesure. -/
noncomputable def splitE : Sp 3 ≃ᵐ ℝ × Sp 2 :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)

lemma splitE_apply (y : Sp 3) : splitE y = (y 2, hor y) := by
  simp only [splitE, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_last]
  rfl

lemma measurePreserving_splitE : MeasurePreserving splitE volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)

lemma thin_eq_preimage (S : Set (Sp 2)) :
    thin S = splitE ⁻¹' (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ S) := by
  ext y
  simp only [thin, mem_ofPred_eq, mem_preimage, splitE_apply, mem_prod]
  exact and_comm

lemma measurableSet_thin {S : Set (Sp 2)} (hS : MeasurableSet S) : MeasurableSet (thin S) := by
  rw [thin_eq_preimage]
  exact splitE.measurable (measurableSet_Ioo.prod hS)

/-- **Fubini sur la plaque** : `∫_{Σ₁} G(x, x₃) = ∫_Σ ∫_{-1/2}^{1/2} G(x, x₃)`. -/
lemma lintegral_thin {S : Set (Sp 2)} (hS : MeasurableSet S) (G : Sp 2 → ℝ → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ y in thin S, G (hor y) (y 2) =
      ∫⁻ x in S, ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2), G x t := by
  set T : Set (ℝ × Sp 2) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ S
  have hT : MeasurableSet T := measurableSet_Ioo.prod hS
  have hH : Measurable fun z : ℝ × Sp 2 => G z.2 z.1 := hG.comp measurable_swap
  calc ∫⁻ y in thin S, G (hor y) (y 2)
      = ∫⁻ y in splitE ⁻¹' T, (fun z : ℝ × Sp 2 => G z.2 z.1) (splitE y) := by
        rw [← thin_eq_preimage]
        refine setLIntegral_congr_fun (measurableSet_thin hS) fun y _ => ?_
        simp [splitE_apply]
    _ = ∫⁻ z in T, G z.2 z.1 :=
        measurePreserving_splitE.setLIntegral_comp_preimage hT hH
    _ = ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2), ∫⁻ x in S, G x t := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable]
    _ = ∫⁻ x in S, ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2), G x t :=
        lintegral_lintegral_swap (hG.comp measurable_swap).aemeasurable

/-- Cas particulier : intégrande indépendant de `x₃`. -/
lemma lintegral_thin_hor {S : Set (Sp 2)} (hS : MeasurableSet S) (g : Sp 2 → ℝ≥0∞)
    (hg : Measurable g) : ∫⁻ y in thin S, g (hor y) = ∫⁻ x in S, g x := by
  have := lintegral_thin hS (fun x _ => g x) (hg.comp measurable_fst)
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    volume_Ioo_half, mul_one] at this
  exact this

/-! ### Gradient remis à l'échelle -/

/-- `diag(1, 1, ε⁻¹)`. -/
noncomputable def diagScale (ε : ℝ) : Sp 3 →L[ℝ] Sp 3 :=
  ContinuousLinearMap.pi fun i : Fin 3 =>
    (if i = 2 then ε⁻¹ else 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

/-- `∇_ε φ̂ = (∂₁φ̂ | ∂₂φ̂ | ε⁻¹ ∂₃φ̂)`. -/
noncomputable def scaleGrad (ε : ℝ) (G : M33) : M33 := G.comp (diagScale ε)

end Sec3

end Det3D2D
