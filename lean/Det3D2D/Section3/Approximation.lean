/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§4 — Les résultats d'approximation, **admis** (formalisés par ailleurs).

Ils sont énoncés comme des propositions `CitedGromovEliashberg P` et `CitedBenBelgacemBennequin P`,
que les théorèmes qui les utilisent prennent en **hypothèse explicite** : aucun axiome n'est
ajouté, et `#print axioms` le fait apparaître.

* `IsRegularMesh` : maillage régulier (§4.1.4) — famille finie de triangles non dégénérés,
  d'intérieurs deux à deux disjoints, deux triangles fermés se coupant suivant l'enveloppe convexe
  de leurs sommets communs (vide, un sommet commun ou une arête commune) ;
* `IsAffRegC` : `Aff^reg_c(ℝ²;ℝ³)` — continue, affine sur chaque triangle, nulle hors du maillage ;
* `AffLiReg P S` : `Aff^reg_li(Σ;ℝ³)` vu dans `W^{1,p}(Σ;ℝ³)` (localement injective sur `Σ̄`) ;
* `W1pStrongTendsto` : convergence forte dans `W^{1,p}` (fonctions et gradients dans `Lᵖ`) ;
* `CitedGromovEliashberg` : Théorème 4.1-bis ;
* `CitedBenBelgacemBennequin` : Théorème 4.4 ;
* `CitedProp42` : Proposition 4.2 (`ElementsFinisProp`) ;
* `CitedTh43` : Théorème 4.3 (`GEdensityTheo`).

Toute la section 4 est formalisée par ailleurs ; ses quatre résultats sont admis ici.

Choix : `C¹(Σ̄;ℝ³)` est représenté par les fonctions `C¹` à support compact sur `ℝ²` (prolongement
puis troncature), et `C¹_*(Σ̄;ℝ³)` par `Cstar` (immersions `C¹` lipschitziennes sur `ℝ²`). Dans
le Théorème 4.4, les `ψ_n` de l'article sont `C¹` au voisinage de `Σ̄` ; après multiplication par
une fonction plateau égale à `1` près de `Σ̄`, ils sont `C¹` et lipschitziens sur `ℝ²`.
-/
import Det3D2D.Section3.Prop3Gamma

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Maillages réguliers et fonctions affines par morceaux -/

/-- Triangle fermé de sommets `v 0, v 1, v 2`. -/
def closedTri (v : Fin 3 → Sp 2) : Set (Sp 2) := convexHull ℝ (range v)

/-- **Maillage régulier** (§4.1.4) donné par `n` triangles `vert i`. -/
structure IsRegularMesh {n : ℕ} (vert : Fin n → Fin 3 → Sp 2) : Prop where
  nondeg : ∀ i, AffineIndependent ℝ (vert i)
  disjoint : Pairwise fun i j => Disjoint (interior (closedTri (vert i)))
    (interior (closedTri (vert j)))
  face : ∀ i j, i ≠ j →
    closedTri (vert i) ∩ closedTri (vert j) = convexHull ℝ (range (vert i) ∩ range (vert j))

/-- **`Aff^reg_c(ℝ²;ℝ³)`** : `ψ` continue, affine sur chaque triangle d'un maillage régulier et
nulle hors de la réunion des triangles. -/
def IsAffRegC (ψ : Sp 2 → Tgt 3) : Prop :=
  Continuous ψ ∧ ∃ (n : ℕ) (vert : Fin n → Fin 3 → Sp 2), IsRegularMesh vert ∧
    (∀ i, ∃ (a : Tgt 3) (L : Mat 3 2), ∀ x ∈ interior (closedTri (vert i)), ψ x = a + L x) ∧
    ∀ x ∉ ⋃ i, closedTri (vert i), ψ x = 0

/-- `ψ` est localement injective en chaque point de `E`. -/
def LocInjOn (ψ : Sp 2 → Tgt 3) (E : Set (Sp 2)) : Prop :=
  ∀ x ∈ E, ∃ ρ > 0, InjOn ψ (Metric.ball x ρ)

/-- **`Aff^reg_li(Σ;ℝ³)`** vu dans `W^{1,p}(Σ;ℝ³)`. -/
def AffLiReg (P : ℝ≥0∞) (S : Set (Sp 2)) : Set (W1p 2 3 P S) :=
  {u | ∃ ψ : Sp 2 → Tgt 3, IsAffRegC ψ ∧ LocInjOn ψ (closure S) ∧ u.toFun = ψ ∧
    u.grad =ᵐ[volume.restrict S] fderiv ℝ ψ}

/-- Convergence **forte** dans `W^{1,p}(Ω;ℝᵐ)` : fonctions et gradients dans `Lᵖ(Ω)`. -/
def W1pStrongTendsto {N m : ℕ} {P : ℝ≥0∞} {Ω : Set (Sp N)} (s : ℕ → W1p N m P Ω)
    (u : W1p N m P Ω) : Prop :=
  Tendsto (fun n => eLpNorm ((s n).toFun - u.toFun) P (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm ((s n).grad - u.grad) P (volume.restrict Ω)) atTop (𝓝 0)

/-- La convergence forte entraîne la convergence pour la topologie (de `Lᵖ`) de `W1p`. -/
lemma W1pStrongTendsto.tendsto {N m : ℕ} {P : ℝ≥0∞} [Fact (1 ≤ P)] {Ω : Set (Sp N)}
    {s : ℕ → W1p N m P Ω} {u : W1p N m P Ω} (h : W1pStrongTendsto s u) :
    Tendsto s atTop (𝓝 u) := by
  rw [tendsto_iff_edist_tendsto_0]
  simpa only [W1p.edist_def] using h.1

/-! ### Les deux théorèmes admis -/

/-- **Théorème 4.1-bis (Gromov–Eliashberg), admis.** Pour `Σ` ouvert borné à bord lipschitzien,
tout `ψ ∈ C¹(Σ̄;ℝ³)` est limite forte dans `W^{1,p}(Σ;ℝ³)` d'immersions `ψ_n ∈ C¹_*(Σ̄;ℝ³)`. -/
def CitedGromovEliashberg (P : ℝ≥0∞) : Prop :=
  ∀ (S : Set (Sp 2)), IsOpen S → Bornology.IsBounded S → HasLipschitzBoundary S →
    ∀ (u : W1p 2 3 P S) (ψ : Sp 2 → Tgt 3), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      u.toFun = ψ → u.grad =ᵐ[volume.restrict S] fderiv ℝ ψ →
      ∃ s : ℕ → W1p 2 3 P S, (∀ n, s n ∈ Cstar P S) ∧ W1pStrongTendsto s u

/-- **Théorème 4.4 (Ben Belgacem–Bennequin), admis.** Pour `1 ≤ p < ∞` et `Σ` ouvert borné, tout
`ψ ∈ Aff^reg_li(Σ;ℝ³)` est limite forte dans `W^{1,p}(Σ;ℝ³)` de `ψ_n ∈ C¹` (lipschitziennes sur
`ℝ²`) avec `|∂₁ψ_n ∧ ∂₂ψ_n| ≥ δ > 0` sur `Σ̄`, `δ` indépendant de `n`. -/
def CitedBenBelgacemBennequin (P : ℝ≥0∞) : Prop :=
  1 ≤ P → P < ⊤ →
  ∀ (S : Set (Sp 2)), IsOpen S → Bornology.IsBounded S →
    ∀ u ∈ AffLiReg P S, ∃ (s : ℕ → W1p 2 3 P S) (ψs : ℕ → Sp 2 → Tgt 3) (δ : ℝ), 0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψs n) ∧ (∃ K : ℝ≥0, LipschitzWith K (ψs n)) ∧
        (s n).toFun = ψs n ∧ (s n).grad = fderiv ℝ (ψs n) ∧
        ∀ x ∈ closure S, δ ≤ ‖wedge (fderiv ℝ (ψs n) x)‖) ∧
      W1pStrongTendsto s u

/-- Apply the corrected Ben Belgacem–Bennequin approximation statement at a finite real exponent. -/
lemma CitedBenBelgacemBennequin.apply_ofReal {p : ℝ}
    (h : CitedBenBelgacemBennequin (ENNReal.ofReal p)) (hp : 1 ≤ p)
    {S : Set (Sp 2)} (hS : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) (hu : u ∈ AffLiReg (ENNReal.ofReal p) S) :
    ∃ (s : ℕ → W1p 2 3 (ENNReal.ofReal p) S) (ψs : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψs n) ∧ (∃ K : ℝ≥0, LipschitzWith K (ψs n)) ∧
        (s n).toFun = ψs n ∧ (s n).grad = fderiv ℝ (ψs n) ∧
        ∀ x ∈ closure S, δ ≤ ‖wedge (fderiv ℝ (ψs n) x)‖) ∧
      W1pStrongTendsto s u := by
  apply h
  · simpa using ENNReal.ofReal_le_ofReal hp
  · exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  · exact hS
  · exact hSb
  · exact hu

/-- Les approximants de Ben Belgacem–Bennequin sont dans `C¹_*`. -/
lemma CitedBenBelgacemBennequin.mem_Cstar {P : ℝ≥0∞} {S : Set (Sp 2)} {s : ℕ → W1p 2 3 P S}
    {ψs : ℕ → Sp 2 → Tgt 3} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ n, ContDiff ℝ 1 (ψs n) ∧ (∃ K : ℝ≥0, LipschitzWith K (ψs n)) ∧
        (s n).toFun = ψs n ∧ (s n).grad = fderiv ℝ (ψs n) ∧
        ∀ x ∈ closure S, δ ≤ ‖wedge (fderiv ℝ (ψs n) x)‖) (n : ℕ) :
    s n ∈ Cstar P S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs n
  refine ⟨ψs n, h1, h2, fun x hx => ?_, h3, h4⟩
  intro h0
  have := h5 x hx
  rw [h0, norm_zero] at this
  linarith

/-- **Proposition 4.2 (`ElementsFinisProp`), admise.** Pour `Σ` ouvert borné, tout
`ψ ∈ C¹_*(Σ̄;ℝ³)` est limite dans `W^{1,∞}(Σ;ℝ³)` (fonctions et gradients dans `L^∞`) de
`ψ_n ∈ Aff^reg_li(Σ;ℝ³)`. -/
def CitedProp42 (P : ℝ≥0∞) : Prop :=
  ∀ (S : Set (Sp 2)), IsOpen S → Bornology.IsBounded S →
    ∀ u ∈ Cstar P S, ∃ s : ℕ → W1p 2 3 P S, (∀ n, s n ∈ AffLiReg P S) ∧
      Tendsto (fun n => eLpNorm ((s n).toFun - u.toFun) ∞ (volume.restrict S)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((s n).grad - u.grad) ∞ (volume.restrict S)) atTop (𝓝 0)

/-- **Théorème 4.3 (`GEdensityTheo`), admis.** Pour `Σ` ouvert borné à bord lipschitzien,
`Aff^reg_li(Σ;ℝ³)` est fortement dense dans `W^{1,p}(Σ;ℝ³)`. -/
def CitedTh43 (P : ℝ≥0∞) : Prop :=
  1 ≤ P → P < ⊤ →
  ∀ (S : Set (Sp 2)), IsOpen S → Bornology.IsBounded S → HasLipschitzBoundary S →
    ∀ u : W1p 2 3 P S, ∃ s : ℕ → W1p 2 3 P S, (∀ n, s n ∈ AffLiReg P S) ∧ W1pStrongTendsto s u

/-- Apply the corrected density theorem at a real exponent `p ≥ 1`. -/
lemma CitedTh43.apply_ofReal {p : ℝ} (h : CitedTh43 (ENNReal.ofReal p)) (hp : 1 ≤ p)
    {S : Set (Sp 2)} (hS : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) (u : W1p 2 3 (ENNReal.ofReal p) S) :
    ∃ s : ℕ → W1p 2 3 (ENNReal.ofReal p) S,
      (∀ n, s n ∈ AffLiReg (ENNReal.ofReal p) S) ∧ W1pStrongTendsto s u := by
  apply h
  · simpa using ENNReal.ofReal_le_ofReal hp
  · exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  · exact hS
  · exact hSb
  · exact hSL

end Sec3

end Det3D2D
