/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§2 — Résultats de relaxation, **admis** (formalisés par ailleurs).

* `ZW W = Zaff W` : `𝒵W(F) = inf { ∫_Y W(F + ∇φ) : φ ∈ Aff₀(Y;ℝᵐ) }` (`DefOfZW`), avec `Aff0` et
  `Zaff` de la bibliothèque `Homogenization` ;
* `IWeakRelax q W u = inf { liminf ∫_Ω W(∇uₙ) : uₙ ⇀ u faiblement dans W^{1,p}(Ω;ℝᵐ) }`
  (`DefFunctRelax`) ;
* `CitedGeneralThRelax` : **Théorème 2.1** (`GeneralThRelax`) — si `𝒵W` est à croissance
  d'ordre `p`, alors `Ī(φ) = ∫_Ω 𝒵W(∇φ)` (la partie `𝒬W = 𝒵W` n'est pas utilisée) ;
* `CitedThExampleNp1` : **Théorème `ThExample:m=N+1`** — sous (`HypExample:m=N+1`), `𝒵W` est à
  croissance d'ordre `p`.
-/
import Det3D2D.Weak.Bridge
import BenBelgacemBennequin.IntroStatement

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec2

open Weak Sec3 Function

variable {N m : ℕ}

/-- **`𝒵W`** (`DefOfZW`) : celui de la bibliothèque `Homogenization`,
`Zaff W F = inf { ∫_Y W(F + ∇φ) : φ ∈ Aff₀(Y;ℝᵐ) }` avec `Y = ]-1/2,1/2[ᴺ` (`cube 1 0`).
L'article prend `Y = ]0,1[ᴺ` ; `𝒵W` ne dépend pas du cube (Prop. `FonsecaProperties`(a)). -/
noncomputable abbrev ZW (W : Mat m N → ℝ≥0∞) : Mat m N → ℝ≥0∞ := Zaff W

/-- `Ī` (`DefFunctRelax`) : relaxée de `∫_Ω W(∇·)` pour la convergence faible de `W^{1,p}`. -/
noncomputable def IWeakRelax {P : ℝ≥0∞} (q : ℝ≥0∞) {Ω : Set (Sp N)} (W : Mat m N → ℝ≥0∞)
    (u : W1p N m P Ω) : ℝ≥0∞ :=
  ⨅ (s : ℕ → W1p N m P Ω) (_ : W1pWeakTendsto q s u),
    liminf (fun n => ∫⁻ x in Ω, W ((s n).grad x)) atTop

/-- Croissance d'ordre `p` (`Cond-CroissZW`). -/
def GrowthP (p : ℝ) (f : Mat m N → ℝ≥0∞) : Prop :=
  ∃ c > 0, ∀ F, f F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p))

/-- Coercivity of order `p`, expressed using the operator norm used by this library. -/
def CoerciveP (p : ℝ) (f : Mat m N → ℝ≥0∞) : Prop :=
  ∃ c > 0, ∀ F, ENNReal.ofReal (c * ‖F‖ ^ p) ≤ f F

/-- **Théorème 2.1 (`GeneralThRelax`), énoncé avec ses hypothèses correctes.** Pour `1 < p`,
`q` l'exposant conjugué, un domaine `Ω` satisfaisant `GoodDomain` (ouvert, borné et lipschitzien)
et `W` coercive d'ordre `p` : si `𝒵W` est à croissance d'ordre `p`, alors
`Ī(φ) = ∫_Ω 𝒵W(∇φ)` pour tout `φ ∈ W^{1,p}(Ω;ℝᵐ)`. -/
def CitedGeneralThRelax (N m : ℕ) (p : ℝ) : Prop :=
  1 < p → ∀ q : ℝ≥0∞, ENNReal.HolderConjugate (ENNReal.ofReal p) q →
    ∀ (W : Mat m N → ℝ≥0∞) (Ω : Set (Sp N)) [NeZero N], Measurable W →
      BenBelgacemBennequin.GoodDomain Ω →
      HasLipschitzBoundary Ω → CoerciveP p W → GrowthP p (ZW W) →
        ∀ u : W1p N m (ENNReal.ofReal p) Ω,
          IWeakRelax q W u = ∫⁻ x in Ω, ZW W (u.grad x)

/-- (`HypExample:m=N+1`) : il existe `α, β > 0` tels que `|F₁ ∧ F₂| ≥ α ⇒ W(F) ≤ β(1+|F|ᵖ)`. -/
def HypExampleNp1 (p : ℝ) (W : M32 → ℝ≥0∞) : Prop :=
  ∃ α > 0, ∃ β > 0, ∀ F : M32, α ≤ ‖wedge F‖ → W F ≤ ENNReal.ofReal (β * (1 + ‖F‖ ^ p))

/-- **Théorème `ThExample:m=N+1`, admis.** Sous (`HypExample:m=N+1`), `𝒵W` est à croissance
d'ordre `p`. -/
def CitedThExampleNp1 (p : ℝ) : Prop :=
  ∀ W : M32 → ℝ≥0∞, Measurable W → HypExampleNp1 p W → GrowthP p (ZW W)

end Sec2

end Det3D2D
