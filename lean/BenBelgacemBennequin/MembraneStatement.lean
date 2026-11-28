import BenBelgacemBennequin.IntroStatement

/-!
# §3 of the article: 3D-2D passage with determinant type constraints (target statements)

Main goal of the formalization: **Theorem ThMemb1** (constraint `det ≠ 0`) and
**Theorem ThMemb2** (constraint `det > 0`). Both say that the thin-film energies
`I_ε` `Γ(π)`-converge to the membrane energy with `W_mem = 𝒬W₀ = 𝒵W₀`.

Only statements live here; proofs go in `Memb*.lean`. Classical results quoted by
the article may first be explicit hypotheses (never axioms), then proved.
The section `S` is a bounded Lipschitz open set of `ℝ²`, `W` is coercive.
-/

namespace BenBelgacemBennequin

open MeasureTheory Filter Topology Homogenization
open scoped ENNReal NNReal

noncomputable section

/-- (Cst1) `W(F) = +∞ ⇔ det F ≤ 0`. -/
def Cst1 (W : Mat 3 3 → ℝ≥0∞) : Prop := ∀ F, W F = ⊤ ↔ matDet F ≤ 0

/-- (Cst1prime) `W(F) = +∞ ⇔ det F = 0`. -/
def Cst1prime (W : Mat 3 3 → ℝ≥0∞) : Prop := ∀ F, W F = ⊤ ↔ matDet F = 0

/-- (Hyp1Example:m=N) for every `δ > 0`, `|det F| ≥ δ ⇒ W(F) ≤ c_δ(1 + |F|ᵖ)`. -/
def Hyp1 (p : ℝ) (W : Mat 3 3 → ℝ≥0∞) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ F, δ ≤ |matDet F| →
    W F ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm F ^ p))

/-- (Hyp3Example:m=N) for every `δ > 0`, `det F ≥ δ ⇒ W(F) ≤ c_δ(1 + |F|ᵖ)`. -/
def Hyp3 (p : ℝ) (W : Mat 3 3 → ℝ≥0∞) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ F, δ ≤ matDet F →
    W F ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm F ^ p))

/-- (AdditionalCond) `W(ξ | ζ) = W(ξ | -ζ)`. -/
def AdditionalCond (W : Mat 3 3 → ℝ≥0∞) : Prop :=
  ∀ (ξ : Mat 3 2) (ζ : Tgt 3), W (matJoin ξ ζ) = W (matJoin ξ (-ζ))

/-- Dacorogna's theorem restricted to `m = 3, N = 2`: the only case used for ThMemb1/ThMemb2
(it is applied on the section `S ⊂ ℝ²`). Special case of `dacorognaTheorem`. -/
def dacorognaTheorem2 : Prop :=
  ∀ (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞),
    GoodDomain Ω → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) → HasGrowth p W →
    IsCoercive p W →
    QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v = ∫⁻ x in Ω, QW W (v.grad x)

/-- Acerbi–Fusco's theorem restricted to `m = 3, N = 2` (the case used for ThMemb1/ThMemb2). -/
def acerbiFuscoTheorem2 : Prop :=
  ∀ (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞),
    GoodDomain Ω → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) → IsQuasiconvex W →
    HasGrowth p W → IsSWLSC (ENNReal.ofReal p) Ω W

/-- **Theorem ThMemb1** (constraint `det ≠ 0`). -/
def thMemb1 : Prop :=
  ∀ (p : ℝ) (S : Set (Sp 2)) (W : Mat 3 3 → ℝ≥0∞),
    GoodDomain S → IsLipschitzDomain S → 1 < p → Continuous W → IsCoercive p W →
    Cst1prime W → Hyp1 p W → AdditionalCond W →
    GammaPiConverges (ENNReal.ofReal p) S W (QW (W0 W)) ∧ QW (W0 W) = ZW (W0 W)

/-- **Theorem ThMemb2** (constraint `det > 0`). -/
def thMemb2 : Prop :=
  ∀ (p : ℝ) (S : Set (Sp 2)) (W : Mat 3 3 → ℝ≥0∞),
    GoodDomain S → IsLipschitzDomain S → 1 < p → Continuous W → IsCoercive p W →
    Cst1 W → Hyp3 p W →
    GammaPiConverges (ENNReal.ofReal p) S W (QW (W0 W)) ∧ QW (W0 W) = ZW (W0 W)

end

end BenBelgacemBennequin
