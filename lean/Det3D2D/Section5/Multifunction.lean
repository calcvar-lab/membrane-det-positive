/-
Copyright (c) 2026. All rights reserved.
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§5 — Multifonctions : semi-continuité inférieure (Définition 5.7) et mesurabilité.
-/
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Filter Topology Set MeasureTheory

namespace Det3D2D

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Définition 5.7 -/

/-- **Définition 5.7** (forme séquentielle de l'article).
`Λ : X ⇉ Y` est s.c.i. si pour tout fermé `F ⊆ Y`, tout `x` et toute suite `xₙ → x`
telle que `Λ (xₙ) ⊆ F` pour tout `n`, on a `Λ x ⊆ F`.

(L'article écrit « `F ⊂ X` » : c'est une coquille, `F` est une partie de l'espace d'arrivée `Y`.) -/
def IsLscMultifunction (Λ : X → Set Y) : Prop :=
  ∀ F : Set Y, IsClosed F → ∀ (x : X) (u : ℕ → X),
    Tendsto u atTop (𝓝 x) → (∀ n, Λ (u n) ⊆ F) → Λ x ⊆ F

/-- Semi-continuité inférieure « topologique » usuelle (au sens d'Aubin–Frankowska / Michael) :
pour tout ouvert `V`, l'ensemble `{x | Λ x ∩ V ≠ ∅}` est ouvert. -/
def IsLowerHemicontinuous (Λ : X → Set Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsOpen {x | (Λ x ∩ V).Nonempty}

/-- Reformulation : `Λ` est s.c.i. au sens 5.7 ssi `{x | Λ x ⊆ F}` est séquentiellement fermé
pour tout fermé `F`. -/
theorem isLscMultifunction_iff_isSeqClosed (Λ : X → Set Y) :
    IsLscMultifunction Λ ↔ ∀ F : Set Y, IsClosed F → IsSeqClosed {x | Λ x ⊆ F} := by
  constructor
  · intro h F hF u x hu hux
    exact h F hF x u hux hu
  · intro h F hF x u hux hu
    exact h F hF hu hux

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Le complémentaire de `{x | Λ x ⊆ F}` est `{x | Λ x ∩ Fᶜ ≠ ∅}`. -/
lemma compl_setOf_subset (Λ : X → Set Y) (F : Set Y) :
    {x | Λ x ⊆ F}ᶜ = {x | (Λ x ∩ Fᶜ).Nonempty} := by
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, not_subset]

/-- **Équivalence des deux notions** de semi-continuité inférieure lorsque l'espace de départ est
séquentiel (par exemple métrisable, comme `Σ̄ ⊂ ℝᴺ` dans l'article). -/
theorem isLscMultifunction_iff_isLowerHemicontinuous [SequentialSpace X] (Λ : X → Set Y) :
    IsLscMultifunction Λ ↔ IsLowerHemicontinuous Λ := by
  rw [isLscMultifunction_iff_isSeqClosed]
  constructor
  · intro h V hV
    have hcl : IsClosed {x | Λ x ⊆ Vᶜ} := (h Vᶜ hV.isClosed_compl).isClosed
    have := hcl.isOpen_compl
    rwa [compl_setOf_subset, compl_compl] at this
  · intro h F hF
    have hop : IsOpen {x | (Λ x ∩ Fᶜ).Nonempty} := h Fᶜ hF.isOpen_compl
    rw [← compl_setOf_subset] at hop
    exact (isOpen_compl_iff.mp hop).isSeqClosed

/-! ### Multifonctions mesurables -/

/-- Multifonction mesurable (au sens d'Effros) : pour tout ouvert `U`, `{x | Λ x ∩ U ≠ ∅}` est
mesurable. C'est la notion utilisée implicitement dans l'article (Hiai–Umegaki, Castaing). -/
def IsMeasurableMultifunction [MeasurableSpace X] (Λ : X → Set Y) : Prop :=
  ∀ U : Set Y, IsOpen U → MeasurableSet {x | (Λ x ∩ U).Nonempty}

/-- Une multifonction s.c.i. (Définition 5.7) sur un espace séquentiel muni d'une tribu contenant
les ouverts est mesurable. -/
theorem IsLscMultifunction.isMeasurableMultifunction [SequentialSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Λ : X → Set Y} (h : IsLscMultifunction Λ) :
    IsMeasurableMultifunction Λ := fun U hU =>
  ((isLscMultifunction_iff_isLowerHemicontinuous Λ).mp h U hU).measurableSet

end Det3D2D
