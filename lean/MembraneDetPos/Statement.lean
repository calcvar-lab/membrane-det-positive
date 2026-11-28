import BenBelgacemBennequin.MembraneStatement

/-!
# Statement of the main theorem

All objects are those of the source project (`BenBelgacemBennequin.IntroStatement` and
`BenBelgacemBennequin.MembraneStatement`); see the article, Section 2, for the correspondence:

* `Sp N = Fin N → ℝ`, `Mat m N = Sp N →L[ℝ] Tgt m` (`𝕄^{m×N}`), `matrixFrobeniusNorm` (`|F|`);
* `W1p N m p Ω`: pairs `(u, ∇u)` with `u, ∇u ∈ Lᵖ(Ω)` and `∇u` a weak gradient of `u` on `Ω`;
* `GoodDomain S`: `S` open, bounded, nonempty, Lipschitz (`IsLipschitzDomainN`);
* `IsCoercive p W`, `Cst1 W`, `Hyp3 p W`: hypotheses (H1)–(H3) of the article;
* `W0 W`, `QW`, `ZW`: `W₀`, the quasiconvex envelope `𝒬`, the affine cell formula `𝒵`;
* `GammaPiConverges`: `Γ(π)`-convergence along every sequence `εₙ → 0⁺` (Definition 2.6).
-/

namespace MembraneDetPos

open BenBelgacemBennequin Homogenization
open scoped ENNReal

/-- **Main theorem** (3D-2D passage under the constraint `det > 0`). -/
def MainStatement : Prop :=
  ∀ (p : ℝ) (S : Set (Sp 2)) (W : Mat 3 3 → ℝ≥0∞),
    GoodDomain S → 1 < p → Continuous W → IsCoercive p W → Cst1 W → Hyp3 p W →
    GammaPiConverges (ENNReal.ofReal p) S W (QW (W0 W)) ∧ QW (W0 W) = ZW (W0 W)

end MembraneDetPos
