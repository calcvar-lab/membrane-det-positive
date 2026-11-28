import BenBelgacemBennequin.MeshEdgeBand
import BenBelgacemBennequin.VertexMeshConstants

/-! The variable edge width agrees with the homogeneous vertex width near an endpoint. -/
namespace BenBelgacemBennequin

/-- Near the initial endpoint, the width is exactly `c x₁`. -/
theorem edgeWidth_eq_homogeneous_near_start {c ε ℓ x₁ : ℝ}
    (hε : 0 < ε) (hxε : x₁ ≤ ε) (hmid : 2 * x₁ ≤ ℓ) :
    edgeWidth c ε ℓ x₁ = c * x₁ := by
  rw [edgeWidth_of_near_end hε (by rw [min_eq_left (by linarith)]; exact hxε)]
  rw [min_eq_left (by linarith)]

/-- Near the terminal endpoint, the width is `c (ℓ - x₁)`. -/
theorem edgeWidth_eq_homogeneous_near_end {c ε ℓ x₁ : ℝ}
    (hε : 0 < ε) (hxε : ℓ - x₁ ≤ ε) (hmid : ℓ ≤ 2 * x₁) :
    edgeWidth c ε ℓ x₁ = c * (ℓ - x₁) := by
  rw [edgeWidth_of_near_end hε (by rw [min_eq_right (by linarith)]; exact hxε)]
  rw [min_eq_right (by linarith)]

/-- The edge smoothing profile is the homogeneous vertex profile near the
initial endpoint, pointwise in edge coordinates. -/
theorem edgeSmooth_eq_homogeneous_near_start (ξ a b : E3)
    {c ε ℓ : ℝ} (hε : 0 < ε) {y : ℝ × ℝ}
    (hyε : y.1 ≤ ε) (hymid : 2 * y.1 ≤ ℓ) :
    edgeSmooth ξ a b (edgeWidth c ε ℓ) y =
      edgeSmooth ξ a b (fun s => c * s) y := by
  simp only [edgeSmooth, edgeWidth_eq_homogeneous_near_start hε hyε hymid]

end BenBelgacemBennequin
