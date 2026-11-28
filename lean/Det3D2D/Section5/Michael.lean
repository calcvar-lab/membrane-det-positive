/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§5 — Théorème 5.9 : théorème de sélection continue de Michael.

Énoncé démontré ici : `X` espace métrique **compact**, `Y` espace de Banach réel, `Φ : X ⇉ Y`
s.c.i. à valeurs convexes fermées non vides. Alors pour tout `x₀` et tout `y₀ ∈ Φ x₀`, il existe
une sélection continue `g` de `Φ` avec `g x₀ = y₀`.
(Michael démontre le résultat pour `X` paracompact ; le cas compact suffit pour l'article, où
`X = Σ̄`.)

Preuve classique en trois étapes :
1. sélection approchée à `ε` près, par partition de l'unité
   (`exists_continuous_forall_mem_convex_of_local_const` de Mathlib) ;
2. itération : on remplace `Φ x` par `Φ x ∩ B(gₙ x, 2⁻ⁿ)`, toujours s.c.i. ; la suite `(gₙ)` est
   de Cauchy pour la norme uniforme et sa limite est une sélection (valeurs fermées) ;
3. passage par un point : on remplace `Φ x₀` par `{y₀}`, ce qui préserve la s.c.i.
-/
import Det3D2D.Section5.Multifunction
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.EMetricSpace.Paracompact

open Set Metric Filter Topology

namespace Det3D2D

namespace Michael

variable {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Étape 1 : sélection approchée.** Si `Φ` est s.c.i. à valeurs convexes non vides, il existe,
pour tout `ε > 0`, une fonction continue `g` avec `dist (g x) (Φ x) < ε` pour tout `x`. -/
theorem exists_approx_selection {Φ : X → Set Y} (hlsc : IsLowerHemicontinuous Φ)
    (hne : ∀ x, (Φ x).Nonempty) (hconv : ∀ x, Convex ℝ (Φ x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, Y), ∀ x, g x ∈ thickening ε (Φ x) := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (fun x => (hconv x).thickening ε) fun x => ?_
  obtain ⟨y, hy⟩ := hne x
  refine ⟨y, ?_⟩
  have hU : IsOpen {x' | (Φ x' ∩ ball y ε).Nonempty} := hlsc _ isOpen_ball
  have hx : x ∈ {x' | (Φ x' ∩ ball y ε).Nonempty} := ⟨y, hy, mem_ball_self hε⟩
  filter_upwards [hU.mem_nhds hx] with x' hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  exact mem_thickening_iff.2 ⟨z, hz, (dist_comm y z).trans_lt hzy⟩

omit [NormedSpace ℝ Y] in
/-- Si `Φ` est s.c.i. et `g` continue, alors `x ↦ Φ x ∩ B(g x, r)` est s.c.i. -/
theorem isLowerHemicontinuous_inter_ball {Φ : X → Set Y} (hlsc : IsLowerHemicontinuous Φ)
    {g : X → Y} (hg : Continuous g) (r : ℝ) :
    IsLowerHemicontinuous fun x => Φ x ∩ ball (g x) r := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z, ⟨hzΦ, hzb⟩, hzV⟩
  have hr : dist z (g x) < r := hzb
  obtain ⟨δ₁, hδ₁, hδV⟩ := Metric.isOpen_iff.1 hV z hzV
  set δ := min δ₁ ((r - dist z (g x)) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (by linarith)
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ (r - dist z (g x)) / 2 := min_le_right _ _
  have h1 : {x' | (Φ x' ∩ ball z δ).Nonempty} ∈ 𝓝 x :=
    (hlsc _ isOpen_ball).mem_nhds ⟨z, hzΦ, mem_ball_self hδ⟩
  have h2 : g ⁻¹' ball (g x) δ ∈ 𝓝 x := hg.continuousAt (ball_mem_nhds (g x) hδ)
  filter_upwards [h1, h2] with x' hx'1 hx'2
  obtain ⟨w, hwΦ, hwz⟩ := hx'1
  have hwz' : dist w z < δ := hwz
  have hgx : dist (g x') (g x) < δ := hx'2
  refine ⟨w, ⟨hwΦ, ?_⟩, hδV (mem_ball.2 (lt_of_lt_of_le hwz' hδ1))⟩
  rw [mem_ball]
  have htri := dist_triangle4 w z (g x) (g x')
  rw [dist_comm (g x) (g x')] at htri
  linarith

/-- **Étape 2 (pas de l'itération).** Si `g` est une sélection à `r` près, il existe une sélection
`g'` à `r/2` près avec `‖g' - g‖ < 3r/2`. -/
theorem exists_next {Φ : X → Set Y} (hlsc : IsLowerHemicontinuous Φ)
    (hconv : ∀ x, Convex ℝ (Φ x)) {g : C(X, Y)} {r : ℝ} (hr : 0 < r)
    (hg : ∀ x, g x ∈ thickening r (Φ x)) :
    ∃ g' : C(X, Y), (∀ x, g' x ∈ thickening (r / 2) (Φ x)) ∧
      ∀ x, dist (g' x) (g x) < 3 / 2 * r := by
  have hne' : ∀ x, (Φ x ∩ ball (g x) r).Nonempty := fun x => by
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (hg x)
    exact ⟨z, hz, by rw [mem_ball, dist_comm]; exact hd⟩
  obtain ⟨g', hg'⟩ := exists_approx_selection
    (isLowerHemicontinuous_inter_ball hlsc g.continuous r) hne'
    (fun x => (hconv x).inter (convex_ball _ _)) (half_pos hr)
  refine ⟨g', fun x => thickening_subset_of_subset _ inter_subset_left (hg' x), fun x => ?_⟩
  obtain ⟨z, ⟨_, hz⟩, hd⟩ := mem_thickening_iff.1 (hg' x)
  rw [mem_ball] at hz
  calc dist (g' x) (g x) ≤ dist (g' x) z + dist z (g x) := dist_triangle _ _ _
    _ < r / 2 + r := add_lt_add hd hz
    _ = 3 / 2 * r := by ring

variable [CompactSpace X] [CompleteSpace Y]

/-- **Théorème de Michael (existence d'une sélection continue)**, `X` compact métrique. -/
theorem exists_selection {Φ : X → Set Y} (hlsc : IsLowerHemicontinuous Φ)
    (hne : ∀ x, (Φ x).Nonempty) (hcl : ∀ x, IsClosed (Φ x)) (hconv : ∀ x, Convex ℝ (Φ x)) :
    ∃ g : C(X, Y), ∀ x, g x ∈ Φ x := by
  obtain ⟨g₀, hg₀⟩ := exists_approx_selection hlsc hne hconv one_pos
  have step : ∀ n : ℕ, ∀ g : C(X, Y), (∀ x, g x ∈ thickening ((1 / 2 : ℝ) ^ n) (Φ x)) →
      ∃ g' : C(X, Y), (∀ x, g' x ∈ thickening ((1 / 2 : ℝ) ^ (n + 1)) (Φ x)) ∧
        dist g' g ≤ 3 / 2 * (1 / 2 : ℝ) ^ n := by
    intro n g hg
    obtain ⟨g', h1, h2⟩ := exists_next hlsc hconv (pow_pos (by norm_num) n) hg
    have he : (1 / 2 : ℝ) ^ n / 2 = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    rw [he] at h1
    exact ⟨g', h1, (ContinuousMap.dist_le (by positivity)).2 fun x => (h2 x).le⟩
  choose F hF hFd using step
  -- La suite des sélections approchées, construite par récurrence.
  let s : (n : ℕ) → {g : C(X, Y) // ∀ x, g x ∈ thickening ((1 / 2 : ℝ) ^ n) (Φ x)} :=
    fun n => Nat.rec (motive := fun n =>
        {g : C(X, Y) // ∀ x, g x ∈ thickening ((1 / 2 : ℝ) ^ n) (Φ x)})
      ⟨g₀, by simpa using hg₀⟩ (fun n p => ⟨F n p.1 p.2, hF n p.1 p.2⟩) n
  have hs : ∀ n, dist (s n).1 (s (n + 1)).1 ≤ 3 / 2 * (1 / 2 : ℝ) ^ n := fun n => by
    rw [dist_comm]
    exact hFd n (s n).1 (s n).2
  have hcs : CauchySeq fun n => (s n).1 := cauchySeq_of_le_geometric (1 / 2) (3 / 2)
    (by norm_num) hs
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨G, fun x => ?_⟩
  have hGx : Tendsto (fun n => (s n).1 x) atTop (𝓝 (G x)) :=
    ((continuous_eval_const x).tendsto G).comp hG
  have hlim : Tendsto (fun n => infDist ((s n).1 x) (Φ x)) atTop (𝓝 (infDist (G x) (Φ x))) :=
    (continuous_infDist_pt (Φ x)).continuousAt.tendsto.comp hGx
  have hle : ∀ n, infDist ((s n).1 x) (Φ x) ≤ (1 / 2 : ℝ) ^ n := fun n =>
    ((mem_thickening_iff_infDist_lt (hne x)).1 ((s n).2 x)).le
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzero : infDist (G x) (Φ x) ≤ 0 := le_of_tendsto_of_tendsto' hlim h0 hle
  exact ((hcl x).mem_iff_infDist_zero (hne x)).2 (le_antisymm hzero infDist_nonneg)

/-- **Théorème 5.9 (Michael)**, forme de l'article : pour tout `x₀` et tout `y₀ ∈ Φ x₀`, il existe
une sélection continue `g` de `Φ` avec `g x₀ = y₀`, i.e. `Φ x = {φ x | φ ∈ C(X; Φ)}`. -/
theorem exists_selection_through {Φ : X → Set Y} (hlsc : IsLowerHemicontinuous Φ)
    (hne : ∀ x, (Φ x).Nonempty) (hcl : ∀ x, IsClosed (Φ x)) (hconv : ∀ x, Convex ℝ (Φ x))
    (x₀ : X) {y₀ : Y} (hy₀ : y₀ ∈ Φ x₀) :
    ∃ g : C(X, Y), (∀ x, g x ∈ Φ x) ∧ g x₀ = y₀ := by
  classical
  let Ψ : X → Set Y := Function.update Φ x₀ {y₀}
  have hΨ0 : Ψ x₀ = {y₀} := Function.update_self _ _ _
  have hΨ1 : ∀ x, x ≠ x₀ → Ψ x = Φ x := fun x hx => Function.update_of_ne hx _ _
  have hΨ : IsLowerHemicontinuous Ψ := by
    intro V hV
    by_cases hy : y₀ ∈ V
    · have : {x | (Ψ x ∩ V).Nonempty} = {x | (Φ x ∩ V).Nonempty} := by
        ext x
        by_cases hx : x = x₀
        · subst hx
          change (Ψ x ∩ V).Nonempty ↔ (Φ x ∩ V).Nonempty
          rw [hΨ0, singleton_inter_nonempty]
          exact ⟨fun _ => ⟨y₀, hy₀, hy⟩, fun _ => hy⟩
        · change (Ψ x ∩ V).Nonempty ↔ (Φ x ∩ V).Nonempty
          rw [hΨ1 x hx]
      rw [this]
      exact hlsc V hV
    · have : {x | (Ψ x ∩ V).Nonempty} = {x | (Φ x ∩ V).Nonempty} \ {x₀} := by
        ext x
        by_cases hx : x = x₀
        · subst hx
          change (Ψ x ∩ V).Nonempty ↔ x ∈ {x | (Φ x ∩ V).Nonempty} \ {x}
          rw [hΨ0, singleton_inter_nonempty]
          exact ⟨fun h => absurd h hy, fun h => absurd rfl h.2⟩
        · change (Ψ x ∩ V).Nonempty ↔ x ∈ {x | (Φ x ∩ V).Nonempty} \ {x₀}
          rw [hΨ1 x hx]
          exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      rw [this]
      exact (hlsc V hV).sdiff isClosed_singleton
  have hcases : ∀ (P : Set Y → Prop), P {y₀} → (∀ x, P (Φ x)) → ∀ x, P (Ψ x) := by
    intro P h0 h1 x
    by_cases hx : x = x₀
    · rw [hx, hΨ0]; exact h0
    · rw [hΨ1 x hx]; exact h1 x
  obtain ⟨g, hg⟩ := exists_selection hΨ
    (hcases _ (singleton_nonempty _) hne) (hcases _ isClosed_singleton hcl)
    (hcases _ (convex_singleton _) hconv)
  have hg₀ : g x₀ = y₀ := by have := hg x₀; rwa [hΨ0, mem_singleton_iff] at this
  refine ⟨g, fun x => ?_, hg₀⟩
  by_cases hx : x = x₀
  · rw [hx, hg₀]; exact hy₀
  · have := hg x; rwa [hΨ1 x hx] at this

end Michael

end Det3D2D
