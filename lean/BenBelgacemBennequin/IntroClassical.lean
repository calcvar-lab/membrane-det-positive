import BenBelgacemBennequin.IntroMembraneDacorogna

/-!
# Classical inputs quoted in Chapter 2

These are explicit propositions for the classical theorem quoted by the article. They are
not Lean axioms. The Acerbi--Fusco statement remains available as an interface for the
conditional derivations in `IntroChapter2`; its 3×2 instance is proved from the affine-cell
lower-semicontinuity theorem in `IntroAcerbiFusco`, which also constructs
`IntroClassicalInputs`. No relaxation formula from Chapter 2 is included as an assumption.
-/

namespace BenBelgacemBennequin

open MeasureTheory Set Topology Homogenization
open scoped ENNReal NNReal

noncomputable section

/-- **Acerbi--Fusco lower-semicontinuity theorem**, specialized only in the target dimensions
used here.  Reference: E. Acerbi and N. Fusco, *Semicontinuity problems in the calculus of
variations*, Arch. Rational Mech. Anal. 86 (1984), Theorem 3.1 (continuous quasiconvex
integrands with (p)-growth). -/
def CitedAcerbiFusco3x2 : Prop := acerbiFuscoTheorem2

/-- The four statements of Fonseca's cell-envelope proposition, in the notation of the
article. Reference: I. Fonseca, *The lower quasiconvex envelope of the stored energy function
for an elastic crystal*, J. Math. Pures Appl. (9) 67 (1988), Proposition 2.1. This proposition
is retained as a named target statement, but is proved from the affine-cell development in
Homogenization; it is not a field of `IntroClassicalInputs`. -/
def CitedFonsecaProperties (m N : ℕ) (W : Mat m N → ℝ≥0∞) : Prop :=
  ∀ D : Set (Sp N), IsOpen D → Bornology.IsBounded D → D.Nonempty →
    volume (frontier D) = 0 →
    (∀ F : Mat m N,
      ZW W F = ⨅ φ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
        (volume D)⁻¹ * ∫⁻ x in D, W (F + fderiv ℝ φ x)) ∧
    (∀ F : Mat m N, ∀ φ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
      ZW W F ≤ (volume D)⁻¹ *
        ∫⁻ x in D, W (F + fderiv ℝ φ x)) ∧
    ((∀ F : Mat m N, ZW W F ≠ ⊤) → IsRankOneConvex (ZW W)) ∧
    ((∀ F : Mat m N, ZW W F ≠ ⊤) → Continuous (ZW W)) ∧
    (∀ F : Mat m N, ∀ φ ∈ (Homogenization.Aff0 D : Set (Sp N → Tgt m)),
      ZW W F ≤ (volume D)⁻¹ *
        ∫⁻ x in D, ZW W (F + fderiv ℝ φ x))

/-- The separate-convexity continuity conclusion used in the lamination corollary: a finite
rank-one-convex function on an open lamination-convex effective domain is continuous there.
Reference: B. Dacorogna, *Direct Methods in the Calculus of Variations*, 2nd ed., Theorem 2.31.
The conclusion is proved here from Homogenization's coordinate-convex local-Lipschitz theorem. -/
def CitedLaminationContinuity (m N : ℕ) : Prop :=
  ∀ (U : Set (Mat m N)) (f : Mat m N → ℝ≥0∞), IsOpen U →
    (∀ F ∈ U, f F ≠ ⊤) →
    (∀ F G, F ∈ U → G ∈ U → (∃ a b, G - F = rankOne a b) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • F + (1 - t) • G ∈ U) →
    Homogenization.RankOneConvexOn U f → ContinuousOn f U

/-- The external classical inputs permitted for the reusable Chapter 2 relaxation theorem.
Fonseca's cell-envelope statements and the lamination-continuity consequence are established
from the read-only Homogenization development, so Acerbi--Fusco is the only remaining input. -/
structure IntroClassicalInputs : Prop where
  acerbiFusco : CitedAcerbiFusco3x2

end

end BenBelgacemBennequin
