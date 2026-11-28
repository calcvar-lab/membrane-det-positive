/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§5 — Échange de l'infimum et de l'intégrale.

Contenu :
* `IsCaratheodory`, `IsEssSup` (supremum `μ`-essentiel d'un ensemble de fonctions) ;
* Théorème 5.9 (sélection continue de Michael) : **démontré** (`Section5/Michael.lean`,
  `X` compact métrique) ;
* lemme clé `exists_countable_dense_contSel` (suite dense de sélections continues) : **démontré** ;
  on en déduit `contSelAE_minimal` et `measurable_iInf_mem` ;
* lemme de recollement `exists_combine` : **démontré** ;
* Théorème 5.8 (version continue) : **démontré** directement (sans le Théorème 5.1) ;
* Remarque 5.10 (extension aux réunions croissantes) : **démontrée**.

Les Théorèmes 5.1 et 5.6 (cités dans l'article) ne sont pas formalisés : la preuve directe du
Théorème 5.8 n'en a pas besoin, et le §3 n'utilise que le Théorème 5.8.

Restriction par rapport à l'article : les intégrandes sont à valeurs dans `[0, +∞]`
(seul le cas positif sert au §3).
-/
import Det3D2D.Section5.Multifunction
import Det3D2D.Section5.Decomposable
import Det3D2D.Section5.Michael
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.Regular

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace Det3D2D

variable {X Y : Type*}

/-! ### Définitions -/

/-- Intégrande de Carathéodory : mesurable en `x`, continue en `ζ`. -/
structure IsCaratheodory [MeasurableSpace X] [TopologicalSpace Y] (f : X → Y → ℝ≥0∞) : Prop where
  measurable : ∀ ζ, Measurable fun x => f x ζ
  continuous : ∀ x, Continuous (f x)

/-- `Γ` est le **supremum `μ`-essentiel** de `H` : c'est (à un ensemble négligeable près) la plus
petite multifonction mesurable à valeurs fermées `Λ` telle que `φ x ∈ Λ x` p.p. pour tout `φ ∈ H`.
-/
structure IsEssSup [MeasurableSpace X] [TopologicalSpace Y] (μ : Measure X) (H : Set (X → Y))
    (Γ : X → Set Y) : Prop where
  measurable : IsMeasurableMultifunction Γ
  isClosed : ∀ x, IsClosed (Γ x)
  mem : ∀ φ ∈ H, ∀ᵐ x ∂μ, φ x ∈ Γ x
  minimal : ∀ Λ : X → Set Y, IsMeasurableMultifunction Λ → (∀ x, IsClosed (Λ x)) →
    (∀ φ ∈ H, ∀ᵐ x ∂μ, φ x ∈ Λ x) → ∀ᵐ x ∂μ, Γ x ⊆ Λ x

/-! ### L'inégalité facile -/

/-- Inégalité « facile » commune à tous les théorèmes d'échange : si chaque `φ ∈ H` est p.p. une
sélection de `Γ`, alors `∫ inf_{Γ(x)} f(x,·) ≤ inf_{φ ∈ H} ∫ f(x, φ(x))`. -/
theorem lintegral_iInf_le_iInf_lintegral [MeasurableSpace X] (μ : Measure X)
    (f : X → Y → ℝ≥0∞) (H : Set (X → Y)) (Γ : X → Set Y) (hH : ∀ φ ∈ H, ∀ᵐ x ∂μ, φ x ∈ Γ x) :
    ∫⁻ x, ⨅ ζ ∈ Γ x, f x ζ ∂μ ≤ ⨅ φ ∈ H, ∫⁻ x, f x (φ x) ∂μ :=
  le_iInf₂ fun φ hφ => lintegral_mono_ae ((hH φ hφ).mono fun _ hx => iInf₂_le _ hx)


/-- **Théorème 5.9** (sélection continue de Michael), démontré dans `Section5/Michael.lean`
pour `X` compact métrique (le cas utile dans l'article, `X = Σ̄`).
Si `Λ` est s.c.i. à valeurs convexes fermées non vides dans un Banach, alors
`Λ x = {φ x | φ ∈ C(X; Λ)}` pour tout `x`. -/
theorem michael_selection [MetricSpace X] [CompactSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {Λ : X → Set Y} (hlsc : IsLscMultifunction Λ)
    (hne : ∀ x, (Λ x).Nonempty) (hcl : ∀ x, IsClosed (Λ x)) (hconv : ∀ x, Convex ℝ (Λ x)) :
    ∀ x, ∀ y ∈ Λ x, ∃ φ ∈ contSel Λ, φ x = y := by
  intro x y hy
  obtain ⟨g, hg, hgx⟩ := Michael.exists_selection_through
    ((isLscMultifunction_iff_isLowerHemicontinuous Λ).1 hlsc) hne hcl hconv x hy
  exact ⟨g, ⟨g.continuous, hg⟩, hgx⟩

/-- Conséquence de Michael : `C(X; Λ) ≠ ∅`. -/
theorem contSel_nonempty [MetricSpace X] [CompactSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {Λ : X → Set Y} (hlsc : IsLscMultifunction Λ)
    (hne : ∀ x, (Λ x).Nonempty) (hcl : ∀ x, IsClosed (Λ x)) (hconv : ∀ x, Convex ℝ (Λ x)) :
    (contSel Λ).Nonempty := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun x => isEmptyElim x, continuous_of_discreteTopology, fun x => isEmptyElim x⟩
  · obtain ⟨y₀, hy₀⟩ := hne x₀
    obtain ⟨φ, hφ, -⟩ := michael_selection hlsc hne hcl hconv x₀ y₀ hy₀
    exact ⟨φ, hφ⟩

/-! ### Théorème 5.8 : version continue -/

section Theorem58

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
/-- **Lemme clé : suite dense de sélections continues.**
Si `Γ` est s.c.i. à valeurs convexes fermées non vides, il existe une famille dénombrable `D` de
sélections continues (partout) de `Γ` telle que `Γ x ⊆ adh {g x | g ∈ D}` pour **tout** `x`.

Preuve : `C(X; Y)` est séparable (`X` compact métrique, `Y` de dimension finie), donc l'ensemble
`S` des sélections continues l'est aussi ; on en prend une partie dénombrable dense `D`. Pour
`y ∈ Γ x`, Michael donne `φ ∈ S` avec `φ x = y`, et `φ ∈ adh D` ; on conclut par continuité de
l'évaluation `g ↦ g x`. -/
theorem exists_countable_dense_contSel {Γ : X → Set Y} (hlsc : IsLscMultifunction Γ)
    (hne : ∀ x, (Γ x).Nonempty) (hcl : ∀ x, IsClosed (Γ x)) (hconv : ∀ x, Convex ℝ (Γ x)) :
    ∃ D : Set C(X, Y), D.Countable ∧ (∀ g ∈ D, ∀ x, g x ∈ Γ x) ∧
      ∀ x, Γ x ⊆ closure ((fun g : C(X, Y) => g x) '' D) := by
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  set S : Set C(X, Y) := {g | ∀ x, g x ∈ Γ x} with hS
  obtain ⟨D, hDS, hDc, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  refine ⟨D, hDc, fun g hg => hDS hg, fun x y hy => ?_⟩
  obtain ⟨φ, ⟨hφc, hφΓ⟩, rfl⟩ := michael_selection hlsc hne hcl hconv x y hy
  have hg : (⟨φ, hφc⟩ : C(X, Y)) ∈ closure D := hSD hφΓ
  exact map_mem_closure (f := fun g : C(X, Y) => g x) (continuous_eval_const x) hg
    (mapsTo_image _ _)

omit [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
/-- **Étape `ContinuousHUTheorEMEquatION`** de la preuve du Théorème 5.8 dans l'article : une multifonction fermée `Λ`
qui contient p.p. toutes les sélections continues p.p. de `Γ` contient `Γ` p.p.
(La mesurabilité de `Λ` n'est pas utilisée.) -/
theorem contSelAE_minimal (μ : Measure X) {Γ : X → Set Y} (hlsc : IsLscMultifunction Γ)
    (hne : ∀ x, (Γ x).Nonempty) (hcl : ∀ x, IsClosed (Γ x)) (hconv : ∀ x, Convex ℝ (Γ x))
    (Λ : X → Set Y) (_hΛm : IsMeasurableMultifunction Λ) (hΛc : ∀ x, IsClosed (Λ x))
    (hΛ : ∀ φ ∈ contSelAE μ Γ, ∀ᵐ x ∂μ, φ x ∈ Λ x) : ∀ᵐ x ∂μ, Γ x ⊆ Λ x := by
  obtain ⟨D, hDc, hDΓ, hdense⟩ := exists_countable_dense_contSel hlsc hne hcl hconv
  have hae : ∀ᵐ x ∂μ, ∀ g ∈ D, g x ∈ Λ x :=
    (ae_ball_iff hDc).2 fun g hg => hΛ g ⟨g.continuous, Eventually.of_forall (hDΓ g hg)⟩
  filter_upwards [hae] with x hx
  refine (hdense x).trans (closure_minimal ?_ (hΛc x))
  rintro _ ⟨g, hg, rfl⟩
  exact hx g hg

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Dans la situation du Théorème 5.8, `Γ` est le supremum essentiel de `C(Σ̄; Γ)`.
(Dans la preuve de l'article c'est l'égalité `Γ = Γ̂` p.p.) -/
theorem isEssSup_contSelAE (μ : Measure X) {Γ : X → Set Y} (hlsc : IsLscMultifunction Γ)
    (hne : ∀ x, (Γ x).Nonempty) (hcl : ∀ x, IsClosed (Γ x)) (hconv : ∀ x, Convex ℝ (Γ x)) :
    IsEssSup μ (contSelAE μ Γ) Γ where
  measurable := hlsc.isMeasurableMultifunction
  isClosed := hcl
  mem := fun _ hφ => hφ.2
  minimal := contSelAE_minimal μ hlsc hne hcl hconv

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
/-- Pour `v` fixé, `α • v + (1 - α) • v = v`. -/
lemma smul_add_one_sub_smul_self (α : ℝ) (v : Y) : α • v + (1 - α) • v = v := by
  rw [← add_smul, add_sub_cancel, one_smul]

omit [CompactSpace X] in
/-- Composée d'un intégrande de Carathéodory et d'une fonction continue : mesurable. -/
theorem IsCaratheodory.measurable_comp {f : X → Y → ℝ≥0∞} (hf : IsCaratheodory f)
    {φ : X → Y} (hφ : Continuous φ) : Measurable fun x => f x (φ x) := by
  have hu : Measurable (Function.uncurry fun (ζ : Y) (x : X) => f x ζ) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => hf.continuous x) hf.measurable
  exact hu.comp (hφ.measurable.prodMk measurable_id)

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma min_add_le_min_add (u c e : ℝ≥0∞) : min (u + e) c ≤ min u c + e := by
  rcases le_total u c with h | h
  · rw [min_eq_left h]; exact min_le_left _ _
  · rw [min_eq_right h]; exact (min_le_right _ _).trans le_self_add

/-- **Lemme de recollement.** Pour deux sélections continues `φ, g` de `Γ` et `ε > 0`, il existe
une sélection continue `ψ` et une erreur `e` d'intégrale `< ε` telles que
`f(x, ψ(x)) ≤ min (f(x, φ(x)), f(x, g(x))) + e(x)` pour tout `x`.

Preuve : `A = {f(·,g) < f(·,φ)}` ; par régularité, des fermés `K ⊆ A`, `L ⊆ Aᶜ` presque pleins ;
Urysohn donne `θ = 1` sur `K`, `0` sur `L` ; `ψ = θ g + (1-θ) φ` (sélection par convexité) vaut
`g` sur `K`, `φ` sur `L`, et sur le reste (de petite mesure) on majore `f(x,ψ(x))` par
`sup_α f(x, α g + (1-α) φ)`, intégrable par `ContInterHyp3`. -/
theorem exists_combine (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y → ℝ≥0∞}
    (hf : IsCaratheodory f) {Γ : X → Set Y} (hconv : ∀ x, Convex ℝ (Γ x))
    (hint : ∀ φ ∈ contSelAE μ Γ, ∀ ψ ∈ contSelAE μ Γ,
      ∫⁻ x, ⨆ α ∈ Icc (0 : ℝ) 1, f x (α • φ x + (1 - α) • ψ x) ∂μ < ∞)
    {φ g : X → Y} (hφ : φ ∈ contSelAE μ Γ) (hg : g ∈ contSelAE μ Γ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ ∈ contSelAE μ Γ, ∃ e : X → ℝ≥0∞, ∫⁻ x, e x ∂μ < ε ∧
      ∀ x, f x (ψ x) ≤ min (f x (φ x)) (f x (g x)) + e x := by
  set M : X → ℝ≥0∞ := fun x => ⨆ α ∈ Icc (0 : ℝ) 1, f x (α • g x + (1 - α) • φ x) with hM
  obtain ⟨δ, hδ, hδM⟩ := exists_pos_setLIntegral_lt_of_measure_lt (hint g hg φ hφ).ne hε
  set A : Set X := {x | f x (g x) < f x (φ x)} with hA
  have hAm : MeasurableSet A := measurableSet_lt (hf.measurable_comp hg.1) (hf.measurable_comp hφ.1)
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ.ne').ne'
  obtain ⟨K, hKA, hKc, hK⟩ := hAm.exists_isClosed_sdiff_lt (measure_ne_top μ A) hδ2
  obtain ⟨L, hLA, hLc, hL⟩ := hAm.compl.exists_isClosed_sdiff_lt (measure_ne_top μ Aᶜ) hδ2
  have hKL : Disjoint L K := Set.disjoint_of_subset hLA hKA disjoint_compl_left
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_continuous_zero_one_of_isClosed hLc hKc hKL
  set E : Set X := (A \ K) ∪ (Aᶜ \ L) with hE
  have hEm : MeasurableSet E :=
    (hAm.diff hKc.measurableSet).union (hAm.compl.diff hLc.measurableSet)
  have hμE : μ E < δ := by
    calc μ E ≤ μ (A \ K) + μ (Aᶜ \ L) := measure_union_le _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hK hL
      _ = δ := ENNReal.add_halves δ
  refine ⟨fun x => θ x • g x + (1 - θ x) • φ x, ⟨continuous_combo θ.continuous hg.1 hφ.1, ?_⟩,
    E.indicator M, ?_, fun x => ?_⟩
  · filter_upwards [hφ.2, hg.2] with x hx hy
    exact hconv x hy hx (hθ x).1 (sub_nonneg.2 (hθ x).2) (by ring)
  · rw [lintegral_indicator hEm]
    exact hδM E hμE
  · by_cases hxK : x ∈ K
    · have h1 : θ x = 1 := hθ1 hxK
      have hlt : f x (g x) < f x (φ x) := hKA hxK
      simp only [h1, one_smul, sub_self, zero_smul, add_zero]
      rw [min_eq_right hlt.le]
      exact le_self_add
    · by_cases hxL : x ∈ L
      · have h0 : θ x = 0 := hθ0 hxL
        have hle : f x (φ x) ≤ f x (g x) := not_lt.1 (hLA hxL)
        simp only [h0, zero_smul, sub_zero, one_smul, zero_add]
        rw [min_eq_left hle]
        exact le_self_add
      · have hxE : x ∈ E := by
          by_cases hxA : x ∈ A
          · exact Or.inl ⟨hxA, hxK⟩
          · exact Or.inr ⟨hxA, hxL⟩
        rw [indicator_of_mem hxE]
        refine le_trans ?_ le_add_self
        exact le_iSup₂_of_le (θ x) (hθ x) le_rfl

/-- **Théorème 5.8** (version continue de Hiai–Umegaki).
Soient `Σ̄` compact métrique (dans l'article : l'adhérence d'un ouvert borné de `ℝᴺ`), `μ` une
mesure finie, `f` un intégrande de Carathéodory positif et `Γ` une multifonction s.c.i. à valeurs
convexes fermées non vides vérifiant l'hypothèse d'intégrabilité `ContInterHyp3`. Alors
`inf_{φ ∈ C(Σ̄;Γ)} ∫ f(x, φ(x)) dμ = ∫ inf_{ζ ∈ Γ(x)} f(x, ζ) dμ`.

Preuve directe (sans le Théorème 5.1) : on prend une suite `(gₖ)` de sélections continues dense
dans `Γ(x)` pour tout `x` (lemme clé) ; par récurrence et recollements (`exists_combine`), on
approche `∫ min_{k<N} f(x, gₖ(x))`, puis on conclut par convergence monotone. -/
theorem iInf_lintegral_contSelAE_eq (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → Y → ℝ≥0∞) (hf : IsCaratheodory f)
    {Γ : X → Set Y} (hlsc : IsLscMultifunction Γ) (hne : ∀ x, (Γ x).Nonempty)
    (hcl : ∀ x, IsClosed (Γ x)) (hconv : ∀ x, Convex ℝ (Γ x))
    (hint : ∀ φ ∈ contSelAE μ Γ, ∀ ψ ∈ contSelAE μ Γ,
      ∫⁻ x, ⨆ α ∈ Icc (0 : ℝ) 1, f x (α • φ x + (1 - α) • ψ x) ∂μ < ∞) :
    ⨅ φ ∈ contSelAE μ Γ, ∫⁻ x, f x (φ x) ∂μ = ∫⁻ x, ⨅ ζ ∈ Γ x, f x ζ ∂μ := by
  refine le_antisymm ?_ (lintegral_iInf_le_iInf_lintegral μ f _ Γ fun _ hφ => hφ.2)
  set J := ⨅ φ ∈ contSelAE μ Γ, ∫⁻ x, f x (φ x) ∂μ with hJ
  have hJle : ∀ φ ∈ contSelAE μ Γ, J ≤ ∫⁻ x, f x (φ x) ∂μ := fun φ hφ => iInf₂_le φ hφ
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
    obtain ⟨φ₀, hφ₀⟩ := contSel_nonempty hlsc hne hcl hconv
    refine (hJle φ₀ (contSel_subset_contSelAE μ Γ hφ₀)).trans ?_
    rw [lintegral_of_isEmpty]
    exact bot_le
  -- La suite dense de sélections continues.
  obtain ⟨D, hDc, hDΓ, hdense⟩ := exists_countable_dense_contSel hlsc hne hcl hconv
  have hDne : D.Nonempty := by
    obtain ⟨y, hy⟩ := hne x₀
    have hy' := hdense x₀ hy
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hy'
  obtain ⟨g, rfl⟩ := hDc.exists_eq_range hDne
  have hgsel : ∀ k, (g k : X → Y) ∈ contSelAE μ Γ := fun k =>
    ⟨(g k).continuous, Eventually.of_forall (hDΓ (g k) (mem_range_self k))⟩
  -- `F n x = min_{k < n} f(x, gₖ(x))`.
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → X → ℝ≥0∞, (∀ x, F 0 x = ⊤) ∧
      ∀ n x, F (n + 1) x = min (F n x) (f x (g n x)) :=
    ⟨fun n => Nat.rec (fun _ => ⊤) (fun k Fk x => min (Fk x) (f x (g k x))) n,
      fun _ => rfl, fun _ _ => rfl⟩
  have hFm : ∀ n, Measurable (F n) := by
    intro n
    induction n with
    | zero =>
      have : F 0 = fun _ => ⊤ := funext hF0
      rw [this]; exact measurable_const
    | succ n ih =>
      have : F (n + 1) = fun x => min (F n x) (f x (g n x)) := funext (hFs n)
      rw [this]
      exact ih.min (hf.measurable_comp (g n).continuous)
  -- Étape de récurrence.
  have P : ∀ n, ∀ φ ∈ contSelAE μ Γ, ∀ ε : ℝ≥0∞, ε ≠ 0 →
      J ≤ ∫⁻ x, min (f x (φ x)) (F n x) ∂μ + ε := by
    intro n
    induction n with
    | zero =>
      intro φ hφ ε _
      simp only [hF0, min_top_right]
      exact (hJle φ hφ).trans le_self_add
    | succ n ih =>
      intro φ hφ ε hε
      have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
      obtain ⟨ψ, hψ, e, he, hψe⟩ := exists_combine μ hf hconv hint hφ (hgsel n) hε2
      have h1 := ih ψ hψ (ε / 2) hε2
      have hpt : ∀ x, min (f x (ψ x)) (F n x) ≤ min (f x (φ x)) (F (n + 1) x) + e x := by
        intro x
        calc min (f x (ψ x)) (F n x)
            ≤ min (min (f x (φ x)) (f x (g n x)) + e x) (F n x) :=
              min_le_min_right _ (hψe x)
          _ ≤ min (min (f x (φ x)) (f x (g n x))) (F n x) + e x := min_add_le_min_add _ _ _
          _ = min (f x (φ x)) (F (n + 1) x) + e x := by
              rw [hFs, min_assoc, min_comm (f x (g n x)) (F n x)]
      have hmeas : Measurable fun x => min (f x (φ x)) (F (n + 1) x) :=
        (hf.measurable_comp hφ.1).min (hFm (n + 1))
      calc J ≤ ∫⁻ x, min (f x (ψ x)) (F n x) ∂μ + ε / 2 := h1
        _ ≤ (∫⁻ x, min (f x (φ x)) (F (n + 1) x) ∂μ + ∫⁻ x, e x ∂μ) + ε / 2 := by
            gcongr
            calc ∫⁻ x, min (f x (ψ x)) (F n x) ∂μ
                ≤ ∫⁻ x, (min (f x (φ x)) (F (n + 1) x) + e x) ∂μ := lintegral_mono hpt
              _ = _ := lintegral_add_left hmeas _
        _ ≤ (∫⁻ x, min (f x (φ x)) (F (n + 1) x) ∂μ + ε / 2) + ε / 2 := by
            gcongr
        _ = ∫⁻ x, min (f x (φ x)) (F (n + 1) x) ∂μ + ε := by
            rw [add_assoc, ENNReal.add_halves]
  -- `J ≤ ∫ F (n+1)` pour tout `n`.
  have hanti : Antitone F := antitone_nat_of_succ_le fun n x => by
    rw [hFs]; exact min_le_left _ _
  have hF1 : ∀ x, F (0 + 1) x = f x (g 0 x) := fun x => by rw [hFs, hF0, min_top_left]
  have hJF : ∀ n, J ≤ ∫⁻ x, F (n + 1) x ∂μ := by
    intro n
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h := P (n + 1) (g 0) (hgsel 0) ε (by exact_mod_cast hε.ne')
    have heq : (fun x => min (f x (g 0 x)) (F (n + 1) x)) = F (n + 1) := by
      funext x
      rw [min_eq_right]
      rw [← hF1]
      exact hanti (Nat.le_add_left 1 n) x
    rwa [heq] at h
  -- Convergence monotone.
  have hfin : ∫⁻ x, F (0 + 1) x ∂μ ≠ ∞ := by
    simp only [hF1]
    refine ne_top_of_le_ne_top (hint _ (hgsel 0) _ (hgsel 0)).ne (lintegral_mono fun x => ?_)
    exact le_iSup₂_of_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩ (by rw [smul_add_one_sub_smul_self])
  have hlim : ∫⁻ x, ⨅ n, F (n + 1) x ∂μ = ⨅ n, ∫⁻ x, F (n + 1) x ∂μ :=
    lintegral_iInf (fun n => hFm (n + 1)) (fun a b hab => hanti (Nat.succ_le_succ hab)) hfin
  have hpt : ∀ x, ⨅ n, F (n + 1) x = ⨅ ζ ∈ Γ x, f x ζ := by
    intro x
    apply le_antisymm
    · refine le_iInf₂ fun ζ hζ => ?_
      have hclo : IsClosed {y | (⨅ n, F (n + 1) x) ≤ f x y} :=
        isClosed_le continuous_const (hf.continuous x)
      refine closure_minimal ?_ hclo (hdense x hζ)
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      show (⨅ n, F (n + 1) x) ≤ f x (g k x)
      refine iInf_le_of_le k ?_
      rw [hFs]
      exact min_le_right _ _
    · refine le_iInf fun n => ?_
      induction n with
      | zero =>
        rw [hF1]
        exact iInf₂_le _ (hDΓ (g 0) (mem_range_self 0) x)
      | succ n ih =>
        rw [hFs]
        exact le_min ih (iInf₂_le _ (hDΓ (g (n + 1)) (mem_range_self _) x))
  calc J ≤ ⨅ n, ∫⁻ x, F (n + 1) x ∂μ := le_iInf hJF
    _ = ∫⁻ x, ⨅ n, F (n + 1) x ∂μ := hlim.symm
    _ = ∫⁻ x, ⨅ ζ ∈ Γ x, f x ζ ∂μ := by simp_rw [hpt]

end Theorem58

/-! ### Remarque 5.10 : réunions croissantes -/

section Remark510

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Mesurabilité de `x ↦ inf_{ζ ∈ Γ(x)} f(x, ζ)` : par le lemme clé,
l'infimum vaut `inf_{g ∈ D} f(x, g(x))` avec `D` dénombrable (continuité de `f x`), et chaque
`x ↦ f(x, g(x))` est mesurable (composée d'un intégrande de Carathéodory). -/
theorem measurable_iInf_mem (f : X → Y → ℝ≥0∞) (hf : IsCaratheodory f)
    {Γ : X → Set Y} (hlsc : IsLscMultifunction Γ) (hne : ∀ x, (Γ x).Nonempty)
    (hcl : ∀ x, IsClosed (Γ x)) (hconv : ∀ x, Convex ℝ (Γ x)) :
    Measurable fun x => ⨅ ζ ∈ Γ x, f x ζ := by
  obtain ⟨D, hDc, hDΓ, hdense⟩ := exists_countable_dense_contSel hlsc hne hcl hconv
  have key : (fun x => ⨅ ζ ∈ Γ x, f x ζ) = fun x => ⨅ g ∈ D, f x (g x) := by
    funext x
    apply le_antisymm
    · exact le_iInf₂ fun g hg => iInf₂_le (f := fun ζ (_ : ζ ∈ Γ x) => f x ζ) _ (hDΓ g hg x)
    · refine le_iInf₂ fun ζ hζ => ?_
      have hclo : IsClosed {y | (⨅ g ∈ D, f x (g x)) ≤ f x y} :=
        isClosed_le continuous_const (hf.continuous x)
      refine closure_minimal ?_ hclo (hdense x hζ)
      rintro _ ⟨g, hg, rfl⟩
      show (⨅ g' ∈ D, f x (g' x)) ≤ f x (g x)
      exact iInf₂_le g hg
  rw [key]
  have hu : Measurable (Function.uncurry fun (ζ : Y) (x : X) => f x ζ) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => hf.continuous x) hf.measurable
  exact Measurable.biInf D hDc fun g _ =>
    hu.comp (g.continuous.measurable.prodMk measurable_id)

/-- **Remarque 5.10** : extension du Théorème 5.8 à `Λ = ⋃ₙ Γₙ` avec `(Γₙ)` croissante de
multifonctions s.c.i. à valeurs convexes fermées non vides, chacune vérifiant `ContInterHyp3`. -/
theorem iInf_lintegral_contSelAE_eq_iUnion (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → Y → ℝ≥0∞) (hf : IsCaratheodory f)
    (Γ : ℕ → X → Set Y) (hmono : ∀ n x, Γ n x ⊆ Γ (n + 1) x)
    (hlsc : ∀ n, IsLscMultifunction (Γ n)) (hne : ∀ n x, (Γ n x).Nonempty)
    (hcl : ∀ n x, IsClosed (Γ n x)) (hconv : ∀ n x, Convex ℝ (Γ n x))
    (hint : ∀ n, ∀ φ ∈ contSelAE μ (Γ n), ∀ ψ ∈ contSelAE μ (Γ n),
      ∫⁻ x, ⨆ α ∈ Icc (0 : ℝ) 1, f x (α • φ x + (1 - α) • ψ x) ∂μ < ∞) :
    ⨅ φ ∈ contSelAE μ (fun x => ⋃ n, Γ n x), ∫⁻ x, f x (φ x) ∂μ =
      ∫⁻ x, ⨅ ζ ∈ ⋃ n, Γ n x, f x ζ ∂μ := by
  apply le_antisymm
  · -- `≤` : on passe par chaque `Γₙ` puis on applique la convergence monotone décroissante.
    set g : ℕ → X → ℝ≥0∞ := fun n x => ⨅ ζ ∈ Γ n x, f x ζ with hg
    have hanti : Antitone g := by
      refine antitone_nat_of_succ_le fun n x => ?_
      exact iInf₂_mono' fun ζ hζ => ⟨ζ, hmono n x hζ, le_rfl⟩
    have hfin : ∫⁻ x, g 0 x ∂μ ≠ ∞ := by
      rw [← iInf_lintegral_contSelAE_eq μ f hf (hlsc 0) (hne 0) (hcl 0) (hconv 0) (hint 0)]
      have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
      obtain ⟨φ₀, hφ₀⟩ := contSel_nonempty (hlsc 0) (hne 0) (hcl 0) (hconv 0)
      have hφ₀' := contSel_subset_contSelAE μ _ hφ₀
      refine ne_top_of_le_ne_top (hint 0 φ₀ hφ₀' φ₀ hφ₀').ne ?_
      refine iInf₂_le_of_le φ₀ hφ₀' (lintegral_mono fun x => ?_)
      exact le_iSup₂_of_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩ (by rw [smul_add_one_sub_smul_self])
    have hlim : ∫⁻ x, ⨅ ζ ∈ ⋃ n, Γ n x, f x ζ ∂μ = ⨅ n, ∫⁻ x, g n x ∂μ := by
      simp_rw [iInf_iUnion]
      exact lintegral_iInf (fun n => measurable_iInf_mem f hf (hlsc n) (hne n) (hcl n) (hconv n))
        hanti hfin
    rw [hlim]
    refine le_iInf fun n => ?_
    rw [← iInf_lintegral_contSelAE_eq μ f hf (hlsc n) (hne n) (hcl n) (hconv n) (hint n)]
    exact biInf_mono fun φ hφ =>
      contSelAE_mono μ (fun x => subset_iUnion (fun k => Γ k x) n) hφ
  · exact lintegral_iInf_le_iInf_lintegral μ f _ _ fun _ hφ => hφ.2

end Remark510

end Det3D2D
