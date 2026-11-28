import BenBelgacemBennequin.BBBStatement

/-!
# Section 4.1 of the article: the Gromov–Eliashberg theorem — statements

This file only fixes definitions and target propositions; it contains no proof.

* `RegularPlaneMesh`, `AffRegC`, `LocallyInjectiveOn`: the classes
  `Aff^reg_c(ℝ²;ℝ³)` and `Aff^reg_li` of §4.1.4.
* `IsTypical`, `WhitneyTypicalDensity`: Lemma `ThomBordman` (Whitney's density of
  typical maps), used as an **explicit hypothesis**, never as an axiom.
  `IsTypical` is Whitney's notion of an excellent map: the derivative never
  vanishes, the Jacobian `J = det ∇h` has nonzero differential on the singular set
  `S = {J = 0}` (so `S` is a smooth curve), and the cusp points (where
  `Ker ∇h ⊆ Ker dJ = T S`) are isolated. At the other points of `S`,
  `Ker ∇h + T S = ℝ²` (fold points). This is the form in which Whitney (1955)
  proved density, and it implies Definition `DefTypicAlMaPs`.
* `IsLipschitzDomain`, `SegmentProperty`: `Σ` is a bounded open Lipschitz set;
  the segment property is the intermediate tool. Without boundary regularity the density of `C^∞(Σ̄)` in `W^{1,p}(Σ)` it uses is false
  in that generality (slit disc). Lipschitz domains have the segment property.
* Target propositions: `gromovEliashbergBis` (Theorem GEapproxTheo-bis),
  `elementsFinisProp` (Proposition ElementsFinisProp), `ekelandTemamDensity`
  (Theorem Ekeland-TemamDensityTheorem for `1 ≤ p < ∞`; the case `p = ∞` is false
  in general and is only used for `C¹` maps, see `elementsFinisProp`),
  `gromovEliashbergDensity` (Theorem GEdensityTheo).
-/

namespace BenBelgacemBennequin

open MeasureTheory Filter Topology Homogenization Set
open scoped ENNReal NNReal

noncomputable section

/-! ### Regular meshes and continuous piecewise affine maps (§4.1.4) -/

/-- A regular mesh of the plane: finitely many closed triangles with nonempty
interiors whose pairwise intersections are empty, a common vertex or a common
edge. (The article's open disjoint simplices are their interiors.) -/
structure RegularPlaneMesh (n m : ℕ) where
  position : Fin m → E2
  position_injective : Function.Injective position
  cells : Fin n → Finset (Fin m)
  cells_card : ∀ i, (cells i).card = 3
  triangle : Fin n → Set E2
  triangle_eq_hull : ∀ i,
    triangle i = convexHull ℝ (position '' (↑(cells i) : Set (Fin m)))
  triangle_contains_ball : ∀ i, ∃ z r, 0 < r ∧ Metric.ball z r ⊆ triangle i
  conforming : ∀ i j, i ≠ j →
    triangle i ∩ triangle j = ∅ ∨
    (∃ v, v ∈ cells i ∧ v ∈ cells j ∧
      triangle i ∩ triangle j = {position v}) ∨
    (∃ v w, v ≠ w ∧ v ∈ cells i ∧ w ∈ cells i ∧
      v ∈ cells j ∧ w ∈ cells j ∧
      triangle i ∩ triangle j = segment ℝ (position v) (position w))

/-- `Aff^reg_c(ℝ²;ℝ³)`: continuous, affine on every triangle of a regular mesh,
and zero outside the mesh. -/
def AffRegC (ψ : E2 → E3) : Prop :=
  Continuous ψ ∧ ∃ (n m : ℕ) (T : RegularPlaneMesh n m) (A : Fin n → E2 →L[ℝ] E3)
    (b : Fin n → E3), (∀ i x, x ∈ T.triangle i → ψ x = A i x + b i) ∧
    ∀ x, x ∉ ⋃ i, T.triangle i → ψ x = 0

/-- Local injectivity at every point of `E`. -/
def LocallyInjectiveOn {X Y : Type*} [PseudoMetricSpace X] (ψ : X → Y) (E : Set X) : Prop :=
  ∀ x ∈ E, ∃ ρ : ℝ, 0 < ρ ∧ InjOn ψ (Metric.ball x ρ)

/-! ### Typical maps and Whitney's density theorem (Lemma ThomBordman) -/

/-- The Jacobian determinant of a map of the plane. -/
def planeJac (h : E2 → E2) (x : E2) : ℝ :=
  LinearMap.det (fderiv ℝ h x : E2 →ₗ[ℝ] E2)

/-- Cusp points: singular points where the kernel is tangent to `S = {J = 0}`. -/
def IsCuspPoint (h : E2 → E2) (x : E2) : Prop :=
  planeJac h x = 0 ∧ ∃ v : E2, v ≠ 0 ∧ fderiv ℝ h x v = 0 ∧ fderiv ℝ (planeJac h) x v = 0

/-- Whitney's typical (excellent) maps `ℝ² → ℝ²`. -/
def IsTypical (h : E2 → E2) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) h ∧
  (∀ x, fderiv ℝ h x ≠ 0) ∧
  (∀ x, planeJac h x = 0 → fderiv ℝ (planeJac h) x ≠ 0) ∧
  ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, IsCuspPoint h y → y = x

/-- **Whitney's density theorem** (Lemma ThomBordman), in the `C¹`-on-compacts
form used by the article. Proved in `GEWhitneyFinal` (`whitneyTypicalDensity_proof`). -/
def WhitneyTypicalDensity : Prop :=
  ∀ h : E2 → E2, ContDiff ℝ (⊤ : ℕ∞) h → ∀ K : Set E2, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ h' : E2 → E2, IsTypical h' ∧
      ∀ x ∈ K, ‖h' x - h x‖ ≤ ε ∧ ‖fderiv ℝ h' x - fderiv ℝ h x‖ ≤ ε

/-! ### Boundary regularity -/

/-- The segment property (Adams, Def. 3.21): near each boundary point, a fixed
translation direction pushes the closure into the domain. -/
def SegmentProperty {N : ℕ} (Ω : Set (Sp N)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U ∈ 𝓝 x, ∃ y : Sp N,
    ∀ z ∈ closure Ω ∩ U, ∀ t : ℝ, 0 < t → t < 1 → z + t • y ∈ Ω

/-- Bounded open Lipschitz domains of the plane, using the standard local
subgraph chart convention from `Homogenization.HasLipschitzBoundary`. -/
def IsLipschitzDomain (Ω : Set (Sp 2)) : Prop := Homogenization.HasLipschitzBoundary Ω

/-! ### Target statements -/

/-- **Theorem GEapproxTheo-bis.** Every `C¹` map is a `W^{1,p}(Σ)` limit of `C¹`
immersions of `Σ̄`. -/
def gromovEliashbergBis : Prop :=
  ∀ (Ω : Set (Sp 2)) (p : ℝ≥0∞) (ψ : Sp 2 → Tgt 3),
    IsOpen Ω → Bornology.IsBounded Ω → 1 ≤ p → p < ⊤ → ContDiff ℝ 1 ψ →
    ∃ ψₙ : ℕ → Sp 2 → Tgt 3,
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - ψ) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ ψ x)
        p (volume.restrict Ω)) atTop (𝓝 0)

/-- **Proposition ElementsFinisProp.** A `C¹` map which is an immersion of `Σ̄` is
a `W^{1,∞}(Σ)` limit of maps of `Aff^reg_c` locally injective on `Σ̄`. -/
def elementsFinisProp : Prop :=
  ∀ (Ω : Set (Sp 2)) (ψ : Sp 2 → Tgt 3),
    IsOpen Ω → Bornology.IsBounded Ω → ContDiff ℝ 1 ψ →
    (∀ x ∈ closure Ω, 0 < modelJacobian ψ x) →
    ∃ ψₙ : ℕ → E2 → E3,
      (∀ n, AffRegC (ψₙ n)) ∧
      (∀ n, LocallyInjectiveOn (ψₙ n) (toSp2.symm '' closure Ω)) ∧
      (∀ n, ∃ K : ℝ≥0, LipschitzWith K (toModel (ψₙ n))) ∧
      Tendsto (fun n => eLpNorm (toModel (ψₙ n) - ψ) ⊤ (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (toModel (ψₙ n)) x - fderiv ℝ ψ x)
        ⊤ (volume.restrict Ω)) atTop (𝓝 0)

/-- **Theorem Ekeland-TemamDensityTheorem** (`1 ≤ p < ∞`, `Σ` bounded open Lipschitz). -/
def ekelandTemamDensity : Prop :=
  ∀ (Ω : Set (Sp 2)) (p : ℝ≥0∞) (u : W1p 2 3 p Ω),
    IsOpen Ω → Bornology.IsBounded Ω → IsLipschitzDomain Ω → 1 ≤ p → p < ⊤ →
    ∃ ψₙ : ℕ → E2 → E3,
      (∀ n, AffRegC (ψₙ n)) ∧
      Tendsto (fun n => eLpNorm (toModel (ψₙ n) - u.toFun) p (volume.restrict Ω))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (toModel (ψₙ n)) x - u.grad x)
        p (volume.restrict Ω)) atTop (𝓝 0)

/-- **Theorem GEdensityTheo.** `Aff^reg_li(Σ;ℝ³)` is strongly dense in
`W^{1,p}(Σ;ℝ³)`. -/
def gromovEliashbergDensity : Prop :=
  ∀ (Ω : Set (Sp 2)) (p : ℝ≥0∞) (u : W1p 2 3 p Ω),
    IsOpen Ω → Bornology.IsBounded Ω → IsLipschitzDomain Ω → 1 ≤ p → p < ⊤ →
    ∃ ψₙ : ℕ → E2 → E3,
      (∀ n, AffRegC (ψₙ n)) ∧
      (∀ n, LocallyInjectiveOn (ψₙ n) (toSp2.symm '' closure Ω)) ∧
      Tendsto (fun n => eLpNorm (toModel (ψₙ n) - u.toFun) p (volume.restrict Ω))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (toModel (ψₙ n)) x - u.grad x)
        p (volume.restrict Ω)) atTop (𝓝 0)

end

end BenBelgacemBennequin
