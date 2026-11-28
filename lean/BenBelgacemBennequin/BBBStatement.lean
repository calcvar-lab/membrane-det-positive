import BenBelgacemBennequin.MeshPWAffineBridge
import BenBelgacemBennequin.ArticleConformingMesh

/-!
# The Ben Belgacem–Bennequin approximation statement

This file records the target theorem as a proposition only. It deliberately
contains no proof and introduces no replacement Sobolev notions: functions and
gradients are measured in Homogenization's `Lᵖ` framework.
-/

namespace BenBelgacemBennequin

open MeasureTheory Filter Topology Homogenization
open scoped ENNReal NNReal

noncomputable section

/-- The Euclidean two-dimensional Jacobian of a map represented in the
`Sp 2 → Tgt 3` coordinates used by Homogenization. -/
def modelJacobian (F : Sp 2 → Tgt 3) (x : Sp 2) : ℝ :=
  jacobian2 (fun y : E2 => toTgt3.symm (F (toSp2 y))) (toSp2.symm x)

/-- The full Ben Belgacem–Bennequin approximation theorem, stated in the
`W1p`/`IsPWAffine` framework of Homogenization. The input has a continuous
affine extension on closed triangles covering a neighborhood of the domain
closure, with local injectivity and rank two on every cell. The approximants
are `C¹`, immerse the domain closure, have a uniform positive Jacobian on the domain, and converge with
their gradients strongly in `Lᵖ`.

This is a proposition defining the goal, not a proved theorem. -/
def benBelgacemBennequinApproximation : Prop :=
  ∀ (Ω : Set (Sp 2)) (p : ℝ≥0∞) (n : ℕ)
    (M : RegularArticleMesh n Ω) (u : W1p 2 3 p Ω),
    IsOpen Ω → Bornology.IsBounded Ω →
    1 ≤ p → p < ⊤ →
    (∀ x ∈ Ω, u.toFun x = toModel M.affineMesh.map x) →
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0)

/-- Corrected article-level target. The input is a finite conforming mesh
without injectivity patches. Local injectivity is assumed only at points of
the domain closure; refinement must produce the adapted patches used by the
existing analytic construction. This proposition remains the target theorem. -/
def benBelgacemBennequinApproximationArticle : Prop :=
  ∀ (Ω : Set (Sp 2)) (p : ℝ≥0∞) (n m : ℕ)
    (M : ArticleConformingMesh n m Ω) (u : W1p 2 3 p Ω),
    IsOpen Ω → Bornology.IsBounded Ω →
    1 ≤ p → p < ⊤ →
    (∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      Set.InjOn M.φ (Metric.ball (toSp2.symm x) r)) →
    (∀ x ∈ Ω, u.toFun x = toModel M.φ x) →
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0)

end

end BenBelgacemBennequin
