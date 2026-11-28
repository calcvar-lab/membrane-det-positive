/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§5.1 — Ensembles normalement décomposables (Théorème 5.1, Remarque 5.3).
-/
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

open Set MeasureTheory

namespace Det3D2D

variable {X Y : Type*} [TopologicalSpace X]

section Defs

variable [AddCommGroup Y] [Module ℝ Y]

/-- **Ensemble normalement décomposable** (hypothèse du Théorème 5.1).
Pour tous `φ, φ̂ ∈ H`, tout compact `K` et tout ouvert `V ⊇ K`, il existe `θ : X → [0,1]`
continue, nulle hors de `V`, égale à `1` sur `K`, telle que `θ φ + (1-θ) φ̂ ∈ H`. -/
def IsNormallyDecomposable (H : Set (X → Y)) : Prop :=
  ∀ φ ∈ H, ∀ ψ ∈ H, ∀ K V : Set X, IsCompact K → IsOpen V → K ⊆ V →
    ∃ θ : X → ℝ, Continuous θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ EqOn θ 0 Vᶜ ∧ EqOn θ 1 K ∧
      (fun x => θ x • φ x + (1 - θ x) • ψ x) ∈ H

end Defs

section Selections

variable [TopologicalSpace Y]

/-- `C(X; Γ)` **au sens de l'article** : fonctions continues `φ : X → Y` avec
`φ x ∈ Γ x` pour `μ`-presque tout `x`. -/
def contSelAE [MeasurableSpace X] (μ : Measure X) (Γ : X → Set Y) : Set (X → Y) :=
  {φ | Continuous φ ∧ ∀ᵐ x ∂μ, φ x ∈ Γ x}

/-- Sélections continues au sens strict (partout). C'est ce que fournit le théorème de Michael. -/
def contSel (Γ : X → Set Y) : Set (X → Y) :=
  {φ | Continuous φ ∧ ∀ x, φ x ∈ Γ x}

lemma contSel_subset_contSelAE [MeasurableSpace X] (μ : Measure X) (Γ : X → Set Y) :
    contSel Γ ⊆ contSelAE μ Γ := fun _ hφ => ⟨hφ.1, Filter.Eventually.of_forall hφ.2⟩

lemma contSelAE_mono [MeasurableSpace X] (μ : Measure X) {Γ Λ : X → Set Y}
    (h : ∀ x, Γ x ⊆ Λ x) : contSelAE μ Γ ⊆ contSelAE μ Λ := fun _ hφ =>
  ⟨hφ.1, hφ.2.mono fun x hx => h x hx⟩

end Selections

section Remark53

variable [RegularSpace X] [LocallyCompactSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]

/-- Lemme d'Urysohn sous la forme utilisée dans la définition de « normalement décomposable ». -/
lemma exists_cutoff {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ θ : X → ℝ, Continuous θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ EqOn θ 0 Vᶜ ∧ EqOn θ 1 K := by
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isCompact' hK hV.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.mpr hKV)
  exact ⟨f, f.continuous, hf, hf0, hf1⟩

omit [RegularSpace X] [LocallyCompactSpace X] in
lemma continuous_combo {θ : X → ℝ} {φ ψ : X → Y} (hθ : Continuous θ) (hφ : Continuous φ)
    (hψ : Continuous ψ) : Continuous (fun x => θ x • φ x + (1 - θ x) • ψ x) :=
  (hθ.smul hφ).add ((continuous_const.sub hθ).smul hψ)

/-- **Remarque 5.3** (cas continu, contrainte presque partout) : si `Γ` est à valeurs convexes,
l'ensemble `C(X; Γ)` des sélections continues p.p. de `Γ` est normalement décomposable. -/
theorem isNormallyDecomposable_contSelAE [MeasurableSpace X] (μ : Measure X)
    {Γ : X → Set Y} (hΓ : ∀ x, Convex ℝ (Γ x)) : IsNormallyDecomposable (contSelAE μ Γ) := by
  intro φ hφ ψ hψ K V hK hV hKV
  obtain ⟨θ, hθc, hθ, hθ0, hθ1⟩ := exists_cutoff hK hV hKV
  refine ⟨θ, hθc, hθ, hθ0, hθ1, continuous_combo hθc hφ.1 hψ.1, ?_⟩
  filter_upwards [hφ.2, hψ.2] with x hx hy
  exact hΓ x hx hy (hθ x).1 (sub_nonneg.2 (hθ x).2) (by ring)

/-- **Remarque 5.3** (cas continu, contrainte partout). -/
theorem isNormallyDecomposable_contSel {Γ : X → Set Y} (hΓ : ∀ x, Convex ℝ (Γ x)) :
    IsNormallyDecomposable (contSel Γ) := by
  intro φ hφ ψ hψ K V hK hV hKV
  obtain ⟨θ, hθc, hθ, hθ0, hθ1⟩ := exists_cutoff hK hV hKV
  exact ⟨θ, hθc, hθ, hθ0, hθ1, continuous_combo hθc hφ.1 hψ.1, fun x =>
    hΓ x (hφ.2 x) (hψ.2 x) (hθ x).1 (sub_nonneg.2 (hθ x).2) (by ring)⟩

/-- **Remarque 5.3** : `C(X; Y)` est normalement décomposable. -/
theorem isNormallyDecomposable_continuous :
    IsNormallyDecomposable {φ : X → Y | Continuous φ} := by
  have := isNormallyDecomposable_contSel (X := X) (Γ := fun _ => (univ : Set Y))
    (fun _ => convex_univ)
  simpa [contSel] using this

end Remark53

end Det3D2D
