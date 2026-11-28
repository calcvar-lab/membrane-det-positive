import BenBelgacemBennequin.MeshEdgeFold

/-! The local edge-band estimate in the physical coordinates of a mesh. -/
namespace BenBelgacemBennequin

open scoped RealInnerProductSpace

/-- The band estimate gives a positive area Jacobian in the original planar
coordinates. The quantitative hypotheses on the width are kept explicit. -/
theorem MeshEdgeGeometry.edge_band_jacobian_lower
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε)
    {ν : E3} {μ c η : ℝ}
    (hμa : μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2First e), ν⟫)
    (hμb : μ ≤ ⟪cross (M.edgeXi1 e) (M.edgeXi2Second e), ν⟫)
    (hν : ‖ν‖ = 1) (hc : 0 < c)
    (hcK : c * ((‖M.edgeXi2First e‖ + ‖M.edgeXi2Second e‖) / 4 *
      (‖M.edgeXi2First e‖ + ‖M.edgeXi2Second e‖) * ‖ν‖) ≤ μ / 2)
    (hη : 0 < η) (hηℓ : 4 * η < M.edgeLength e) {x : E2}
    (hx1 : 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1)
    (hx2 : (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 < M.edgeLength e) :
    μ / 2 ≤ jacobian2 (fun y => M.affine.map (M.incidence.position (M.endpoints e).1) +
      edgeSmooth (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
        (edgeWidth c η (M.edgeLength e))
        (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) y)) x := by
  let z := edgeChart (M.incidence.position (M.endpoints e).1)
    (M.tangent e) (M.normal e) x
  let Φ := edgeSmooth (M.edgeXi1 e) (M.edgeXi2First e)
    (M.edgeXi2Second e) (edgeWidth c η (M.edgeLength e))
  obtain ⟨hcont, d₁, d₂, hd₁, hd₂, hinner, _, _, _⟩ :=
    edgeBand_estimates hμa hμb hc hcK hη hηℓ hx1 hx2
  have hJ : jacobian2 (fun y => M.affine.map (M.incidence.position (M.endpoints e).1) +
      Φ (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) y)) x = ‖cross d₁ d₂‖ :=
    jacobian2_edgeChart (M.tangent_unit e) (M.normal_unit e)
      (M.tangent_normal_orthogonal e) (hcont.differentiableAt (by norm_num)) hd₁ hd₂
  change μ / 2 ≤ jacobian2 (fun y => M.affine.map (M.incidence.position (M.endpoints e).1) +
      Φ (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) y)) x
  rw [hJ]
  have hbound := real_inner_le_norm (cross d₁ d₂) ν
  rw [hν, mul_one] at hbound
  exact hinner.trans hbound

end BenBelgacemBennequin
