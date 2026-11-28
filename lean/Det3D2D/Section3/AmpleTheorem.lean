/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Remarque `ample-integrand`, première partie** : Définition `DimensionReductionAmpleDefinition`
(intégrande `p`-ample) et Théorème `DimensionReductionAmpleTheorem`.

La `Γ(π)`-convergence est prise sous la forme `EquivGammaPi-Gamma` : `Γ(π)-lim I_ε = I₀` signifie
que les fonctionnelles réduites `𝓘_ε(ψ) = inf {I_ε(φ) | π_ε(φ) = ψ}` Γ-convergent vers `I₀` dans
`Lᵖ(Σ;ℝᵐ)`. L'égalité `π_ε(φ) = ψ` est l'égalité dans `W^{1,p}(Σ;ℝᵐ)` (classes d'équivalence),
c.-à-d. `edist (π_ε φ) ψ = 0`.

La première égalité de la preuve de l'article, `Γ(π)-lim I_ε = Γ(π)-lim Ī_ε` (`Ī_ε` : enveloppe
s.c.i. pour la convergence faible de `W^{1,p}(Σ_ε;ℝᵐ)`), demande une compatibilité de `π_ε` avec
cette convergence, implicite dans l'article : nous supposons que `π_ε` envoie les suites
faiblement convergentes de gradients bornés sur des suites convergentes dans `Lᵖ(Σ;ℝᵐ)`
(`PiWeakCompat`). C'est le cas de la moyenne en `x₃` (fichier `AvgMap`).

* `RedFun` : la fonctionnelle réduite ;
* `gamma_red_weak_eq` : les Γ-limites réduites de `I_ε` et de `Ī_ε` coïncident ;
* `dimensionReductionAmpleTheorem` : le théorème, à partir du Théorème 2.1 (admis).
-/
import Det3D2D.Weak.BridgeGen
import Det3D2D.Section3.Membrane
import Det3D2D.Weak.Bridge

open Set Filter Topology MeasureTheory Homogenization Det3D2D.Sec2
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Définition `DimensionReductionAmpleDefinition` -/

/-- **Définition `DimensionReductionAmpleDefinition`** : `W` est `p`-ample si
`𝒵W(F) ≤ c(1+|F|ᵖ)`. -/
def IsPAmple {N m : ℕ} (p : ℝ) (W : Mat m N → ℝ≥0∞) : Prop := GrowthP p (ZW W)

/-! ### Partie abstraite -/

section Abstract

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Fonctionnelle réduite `𝓘(ψ) = inf {I(φ) | π(φ) = ψ}` (égalité dans l'espace quotient). -/
noncomputable def RedFun (π : X → Y) (F : X → ℝ≥0∞) (ψ : Y) : ℝ≥0∞ :=
  ⨅ (u : X) (_ : edist (π u) ψ = 0), F u

omit [PseudoEMetricSpace X] in
lemma RedFun_le {π : X → Y} {F : X → ℝ≥0∞} {ψ : Y} {u : X} (hu : edist (π u) ψ = 0) :
    RedFun π F ψ ≤ F u := iInf₂_le u hu

omit [PseudoEMetricSpace X] in
lemma RedFun_mono {π : X → Y} {F G : X → ℝ≥0∞} (h : ∀ u, F u ≤ G u) (ψ : Y) :
    RedFun π F ψ ≤ RedFun π G ψ := iInf₂_mono fun u _ => h u

end Abstract

section GammaAbstract

variable {Y : Type*} [PseudoEMetricSpace Y]

lemma liminf_add_ofReal_le (a : ℝ → ℝ≥0∞) :
    liminf (fun ε => a ε + ENNReal.ofReal ε) (𝓝[>] 0) ≤ liminf a (𝓝[>] 0) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη' : (0 : ℝ≥0∞) < η := by exact_mod_cast hη
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a ε + ENNReal.ofReal ε ≤ a ε + η :=
    (tendsto_ofReal_nhdsGT_zero.eventually_lt_const hη').mono fun ε h => add_le_add_right h.le _
  calc liminf (fun ε => a ε + ENNReal.ofReal ε) (𝓝[>] 0)
      ≤ liminf (fun ε => a ε + η) (𝓝[>] 0) := liminf_le_liminf hev
    _ = liminf a (𝓝[>] 0) + η := liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)

/-- Si, pour `ε > 0`, `H_ε ≤ G_ε` et `G_ε(ψ')` est presque majorée par `H_ε(ψ)` pour un `ψ'`
proche de `ψ`, alors `G` et `H` ont mêmes Γ-limites inférieure et supérieure. -/
lemma gamma_eq_of_approx {G H : ℝ → Y → ℝ≥0∞} (hle : ∀ ε > 0, ∀ ψ, H ε ψ ≤ G ε ψ)
    (happ : ∀ ε > 0, ∀ ψ, ∀ δ : ℝ≥0∞, 0 < δ → ∃ ψ', edist ψ' ψ < δ ∧ G ε ψ' ≤ H ε ψ + δ)
    (u : Y) : GammaLiminf G u = GammaLiminf H u ∧ GammaLimsup G u = GammaLimsup H u := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ψ, H ε ψ ≤ G ε ψ :=
    eventually_nhdsWithin_of_forall fun ε hε => hle ε hε
  -- la modification diagonale d'une famille `v`
  have key : ∀ v : ℝ → Y, ∃ v' : ℝ → Y, (∀ ε > 0, edist (v' ε) (v ε) < ENNReal.ofReal ε ∧
      G ε (v' ε) ≤ H ε (v ε) + ENNReal.ofReal ε) := by
    intro v
    have : ∀ ε, ∃ y : Y, 0 < ε → edist y (v ε) < ENNReal.ofReal ε ∧
        G ε y ≤ H ε (v ε) + ENNReal.ofReal ε := by
      intro ε
      by_cases hε : 0 < ε
      · obtain ⟨y, hy⟩ := happ ε hε (v ε) _ (ENNReal.ofReal_pos.2 hε)
        exact ⟨y, fun _ => hy⟩
      · exact ⟨v ε, fun h => absurd h hε⟩
    choose v' hv' using this
    exact ⟨v', fun ε hε => hv' ε hε⟩
  have hconv : ∀ (v v' : ℝ → Y), (∀ ε > 0, edist (v' ε) (v ε) < ENNReal.ofReal ε) →
      Tendsto v (𝓝[>] 0) (𝓝 u) → Tendsto v' (𝓝[>] 0) (𝓝 u) := fun v v' h hv =>
    tendsto_of_edist_le hv tendsto_ofReal_nhdsGT_zero
      (eventually_nhdsWithin_of_forall fun ε hε => (h ε hε).le)
  have hevG : ∀ v v' : ℝ → Y, (∀ ε > 0, G ε (v' ε) ≤ H ε (v ε) + ENNReal.ofReal ε) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), G ε (v' ε) ≤ H ε (v ε) + ENNReal.ofReal ε := fun v v' h =>
    eventually_nhdsWithin_of_forall fun ε hε => h ε hε
  refine ⟨le_antisymm ?_ (GammaLiminf_mono hev u), le_antisymm ?_ (GammaLimsup_mono hev u)⟩
  · refine le_iInf₂ fun v hv => ?_
    obtain ⟨v', hv'⟩ := key v
    calc GammaLiminf G u ≤ liminf (fun ε => G ε (v' ε)) (𝓝[>] 0) :=
          iInf₂_le v' (hconv v v' (fun ε hε => (hv' ε hε).1) hv)
      _ ≤ liminf (fun ε => H ε (v ε) + ENNReal.ofReal ε) (𝓝[>] 0) :=
          liminf_le_liminf (hevG v v' fun ε hε => (hv' ε hε).2)
      _ ≤ liminf (fun ε => H ε (v ε)) (𝓝[>] 0) := liminf_add_ofReal_le _
  · refine le_iInf₂ fun v hv => ?_
    obtain ⟨v', hv'⟩ := key v
    calc GammaLimsup G u ≤ limsup (fun ε => G ε (v' ε)) (𝓝[>] 0) :=
          iInf₂_le v' (hconv v v' (fun ε hε => (hv' ε hε).1) hv)
      _ ≤ limsup (fun ε => H ε (v ε) + ENNReal.ofReal ε) (𝓝[>] 0) :=
          limsup_le_limsup (hevG v v' fun ε hε => (hv' ε hε).2)
      _ ≤ limsup (fun ε => H ε (v ε)) (𝓝[>] 0) := limsup_add_ofReal_le _

end GammaAbstract

/-! ### Théorème `DimensionReductionAmpleTheorem` -/

section AmpleTheorem

variable {N m k : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}

/-- Compatibilité de `π` avec la convergence faible : l'image d'une suite faiblement convergente
de `W^{1,p}(Ω;ℝᵐ)`, de gradients bornés dans `Lᵖ`, converge dans `Lᵖ(Σ;ℝᵐ)`. -/
def PiWeakCompat (q : ℝ≥0∞) {Ω : Set (Sp N)} {S : Set (Sp k)}
    (π : W1p N m (ENNReal.ofReal p) Ω → W1p k m (ENNReal.ofReal p) S) : Prop :=
  ∀ (s : ℕ → W1p N m (ENNReal.ofReal p) Ω) (u : W1p N m (ENNReal.ofReal p) Ω),
    Weak.W1pWeakTendsto q s u →
      (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, eLpNorm (s n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B) →
      Tendsto (fun n => π (s n)) atTop (𝓝 (π u))

omit [Fact (1 ≤ ENNReal.ofReal p)] in
lemma IWeakRelax_le_JInt {Ω : Set (Sp N)} (f : Mat m N → ℝ≥0∞)
    (u : W1p N m (ENNReal.ofReal p) Ω) : IWeakRelax q f u ≤ Weak.JInt f u := by
  refine (iInf₂_le (fun _ => u) ⟨fun φ _ => tendsto_const_nhds,
    fun i j φ _ => tendsto_const_nhds⟩).trans ?_
  simp [Weak.JInt]

/-- Approximation : `𝓘(ψ')` est presque majorée par `𝓘̄(ψ)` (enveloppe faible) pour un `ψ'`
proche de `ψ`. -/
lemma exists_near_RedFun_le_weak (hp0 : 0 < p) {Ω : Set (Sp N)} {S : Set (Sp k)}
    {π : W1p N m (ENNReal.ofReal p) Ω → W1p k m (ENNReal.ofReal p) S} (hπ : PiWeakCompat q π)
    {f : Mat m N → ℝ≥0∞} (hcoer : Weak.IsCoerciveP p f) (ψ : W1p k m (ENNReal.ofReal p) S)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ', edist ψ' ψ < δ ∧ RedFun π (Weak.JInt f) ψ' ≤ RedFun π (IWeakRelax q f) ψ + δ := by
  by_cases htop : RedFun π (IWeakRelax q f) ψ = ⊤
  · exact ⟨ψ, by simpa using hδ, by simp [htop]⟩
  by_cases hδt : δ = ⊤
  · exact ⟨ψ, by simpa using hδ, by simp [hδt]⟩
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  set R := RedFun π (IWeakRelax q f) ψ
  have hlt : R < R + δ / 2 := ENNReal.lt_add_right htop hδ2.ne'
  obtain ⟨u, hu, hFu⟩ : ∃ u, edist (π u) ψ = 0 ∧ IWeakRelax q f u < R + δ / 2 := by
    simpa [R, RedFun, iInf_lt_iff] using hlt
  obtain ⟨s, hs, hsL⟩ : ∃ s : ℕ → W1p N m (ENNReal.ofReal p) Ω, Weak.W1pWeakTendsto q s u ∧
      liminf (fun n => Weak.JInt f (s n)) atTop < R + δ / 2 := by
    simpa [IWeakRelax, iInf_lt_iff, Weak.JInt] using hFu
  have hfreq : ∃ᶠ n in atTop, Weak.JInt f (s n) < R + δ / 2 :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hsL
  obtain ⟨φ, hφ, hφL⟩ := extraction_of_frequently_atTop hfreq
  set t := fun k => s (φ k)
  have ht : Weak.W1pWeakTendsto q t u :=
    ⟨fun g hg => (hs.1 g hg).comp hφ.tendsto_atTop,
      fun i j g hg => (hs.2 i j g hg).comp hφ.tendsto_atTop⟩
  have hLt : R + δ / 2 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨htop, (ENNReal.div_lt_top hδt two_ne_zero).ne⟩
  obtain ⟨C, hC, hgrad⟩ := Weak.eLpNorm_grad_le_of_JInt (Ω := Ω) hp0 hcoer
  have hB : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, eLpNorm (t n).grad (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ B :=
    ⟨_, ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.div_ne_top hLt (by simpa using hC)), fun n => hgrad _ _ (hφL n).le⟩
  have hlim := hπ t u ht hB
  have hev : ∀ᶠ n in atTop, edist (π (t n)) (π u) < δ :=
    (EMetric.tendsto_nhds.1 hlim) δ hδ
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨π (t n), ?_, ?_⟩
  · calc edist (π (t n)) ψ ≤ edist (π (t n)) (π u) + edist (π u) ψ := edist_triangle _ _ _
      _ < δ := by rw [hu, add_zero]; exact hn
  · calc RedFun π (Weak.JInt f) (π (t n)) ≤ Weak.JInt f (t n) := RedFun_le (edist_self _)
      _ ≤ R + δ / 2 := (hφL n).le
      _ ≤ R + δ := by gcongr; exact ENNReal.half_le_self

/-- **`Γ(π)-lim I_ε = Γ(π)-lim Ī_ε`** : les Γ-limites des fonctionnelles réduites de `I_ε` et
de leurs enveloppes faibles `Ī_ε` coïncident (pour des `W_ε` coercives et des `π_ε`
compatibles avec la convergence faible). -/
theorem gamma_red_weak_eq (hp0 : 0 < p) {Ωε : ℝ → Set (Sp N)} {S : Set (Sp k)}
    (π : ∀ ε, W1p N m (ENNReal.ofReal p) (Ωε ε) → W1p k m (ENNReal.ofReal p) S)
    (hπ : ∀ ε > 0, PiWeakCompat q (π ε)) (W : ℝ → Mat m N → ℝ≥0∞)
    (hcoer : ∀ ε > 0, Weak.IsCoerciveP p (W ε)) (u : W1p k m (ENNReal.ofReal p) S) :
    GammaLiminf (fun ε => RedFun (π ε) (Weak.JInt (W ε))) u =
        GammaLiminf (fun ε => RedFun (π ε) (IWeakRelax q (W ε))) u ∧
      GammaLimsup (fun ε => RedFun (π ε) (Weak.JInt (W ε))) u =
        GammaLimsup (fun ε => RedFun (π ε) (IWeakRelax q (W ε))) u :=
  gamma_eq_of_approx (fun ε _ ψ => RedFun_mono (IWeakRelax_le_JInt (W ε)) ψ)
    (fun ε hε ψ _ hδ => exists_near_RedFun_le_weak hp0 (hπ ε hε) (hcoer ε hε) ψ hδ) u

/-- **Théorème `DimensionReductionAmpleTheorem`.** Soient `Σ_ε ⊂ ℝᴺ` des ouverts bornés,
`Σ ⊂ ℝᵏ`, `π_ε : W^{1,p}(Σ_ε;ℝᵐ) → W^{1,p}(Σ;ℝᵐ)` compatibles avec la convergence faible, et
`W_ε` boréliennes, coercives et `p`-amples. Si `I₀ = Γ(π)-lim 𝒵I_ε`, alors
`I₀ = Γ(π)-lim I_ε`. -/
theorem dimensionReductionAmpleTheorem [NeZero N] (hp : 1 < p)
    (hTh21 : CitedGeneralThRelax N m p)
    [hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q]
    {Ωε : ℝ → Set (Sp N)} {S : Set (Sp k)}
    (π : ∀ ε, W1p N m (ENNReal.ofReal p) (Ωε ε) → W1p k m (ENNReal.ofReal p) S)
    (hπ : ∀ ε > 0, PiWeakCompat q (π ε)) (W : ℝ → Mat m N → ℝ≥0∞)
    (hWm : ∀ ε > 0, Measurable (W ε)) (hcoer : ∀ ε > 0, Weak.IsCoerciveP p (W ε))
    (hample : ∀ ε > 0, IsPAmple p (W ε))
    (hΩgood : ∀ ε > 0, BenBelgacemBennequin.GoodDomain (Ωε ε))
    (hΩlip : ∀ ε > 0, HasLipschitzBoundary (Ωε ε))
    (I₀ : W1p k m (ENNReal.ofReal p) S → ℝ≥0∞)
    (hZ : GammaConverges (fun ε => RedFun (π ε) (Weak.JInt (ZW (W ε)))) I₀) :
    GammaConverges (fun ε => RedFun (π ε) (Weak.JInt (W ε))) I₀ := by
  intro u
  obtain ⟨h1, h2⟩ := gamma_red_weak_eq (by linarith) π hπ W hcoer u
  have hrel : ∀ ε > 0, IWeakRelax q (W ε) = Weak.JInt (ZW (W ε)) := fun ε hε => by
    have hcoer' : CoerciveP p (W ε) := by
      simpa [CoerciveP, Weak.IsCoerciveP] using hcoer ε hε
    funext v
    exact hTh21 hp q hq (W ε) (Ωε ε) (hWm ε hε) (hΩgood ε hε)
      (hΩlip ε hε) hcoer' (hample ε hε) v
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ψ, RedFun (π ε) (IWeakRelax q (W ε)) ψ =
      RedFun (π ε) (Weak.JInt (ZW (W ε))) ψ :=
    eventually_nhdsWithin_of_forall fun ε hε ψ => by rw [hrel ε hε]
  have e1 : GammaLiminf (fun ε => RedFun (π ε) (IWeakRelax q (W ε))) u =
      GammaLiminf (fun ε => RedFun (π ε) (Weak.JInt (ZW (W ε)))) u :=
    le_antisymm (GammaLiminf_mono (hev.mono fun ε h ψ => (h ψ).le) u)
      (GammaLiminf_mono (hev.mono fun ε h ψ => (h ψ).ge) u)
  have e2 : GammaLimsup (fun ε => RedFun (π ε) (IWeakRelax q (W ε))) u =
      GammaLimsup (fun ε => RedFun (π ε) (Weak.JInt (ZW (W ε)))) u :=
    le_antisymm (GammaLimsup_mono (hev.mono fun ε h ψ => (h ψ).le) u)
      (GammaLimsup_mono (hev.mono fun ε h ψ => (h ψ).ge) u)
  rw [h1, h2, e1, e2]
  exact hZ u

end AmpleTheorem

end Sec3

end Det3D2D
