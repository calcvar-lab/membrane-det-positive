import BenBelgacemBennequin.EdgeModel

/-!
# An edge seen from its other endpoint

Reversing the orientation of an edge (`t ↦ -t`, `n ↦ -n`, `x₁ ↦ ℓ - x₁`,
`x₂ ↦ -x₂`) turns the cone `edgeCone ξ a b` into `edgeCone (-ξ) (-b) (-a)`
up to the constant `ℓ ξ`, and likewise for the smoothed band with the
reflected width.
-/

namespace BenBelgacemBennequin

noncomputable section

theorem brokenLine_neg_arg (a b : E3) (s : ℝ) :
    brokenLine a b (-s) = brokenLine (-b) (-a) s := by
  simp only [brokenLine, neg_neg, smul_neg]; abel

theorem edgeProfile_neg_arg (a b : E3) (s : ℝ) :
    edgeProfile a b (-s) = edgeProfile (-b) (-a) s := by
  simp only [edgeProfile, neg_neg, smul_neg]; abel

theorem edgeCone_reversed (ξ a b : E3) (ℓ y₁ y₂ : ℝ) :
    edgeCone ξ a b (ℓ - y₁, -y₂) = ℓ • ξ + edgeCone (-ξ) (-b) (-a) (y₁, y₂) := by
  simp only [edgeCone, brokenLine_neg_arg, sub_smul, smul_neg]; abel

theorem edgeSmooth_reversed (ξ a b : E3) (f : ℝ → ℝ) (ℓ y₁ y₂ : ℝ) :
    edgeSmooth ξ a b f (ℓ - y₁, -y₂) =
      ℓ • ξ + edgeSmooth (-ξ) (-b) (-a) (fun s => f (ℓ - s)) (y₁, y₂) := by
  simp only [edgeSmooth, neg_div, edgeProfile_neg_arg, sub_smul, smul_neg]; abel

end

end BenBelgacemBennequin
