import BenBelgacemBennequin.TheoremT
import BenBelgacemBennequin.RadialLift

/-!
# The vertex smoothing lemma

Unconditional version of the vertex smoothing theorem: a homogeneous cone
`f` of degree one, C¹ and with positive Jacobian away from the vertex and
injective near it, is replaced near the vertex by the linear map
`equatorInclusion`, with a uniform positive Jacobian lower bound and a
uniform gradient bound, without changing `f` outside any prescribed ball.
The spherical regular homotopy is supplied by (T).
-/

namespace BenBelgacemBennequin

/-- **Vertex smoothing.** -/
theorem exists_vertex_smoothing {f : E2 → E3}
    (hhom : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = a • f x)
    (hC1 : ∀ x : E2, x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hJ : ∀ x : E2, x ≠ 0 → 0 < jacobian2 f x)
    {r : ℝ} (hr : 0 < r) (hinj : Set.InjOn f (Metric.ball 0 r)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ F : E2 → E3, ∃ r₀ : ℝ,
        0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 F ∧
        (∀ x, ‖x‖ < r₀ → F x = equatorInclusion x) ∧
        (∀ x, R ≤ ‖x‖ → F x = f x) ∧
        (∀ x, δ ≤ jacobian2 F x) ∧
        (∀ x, ‖fderiv ℝ F x‖ ≤ C) := by
  set L := embeddedSphericalLinkOfCone hhom hC1 hJ hr hinj
  have hglobal := homogeneous_injective_of_injOn_ball hhom hr hinj
  have hne := fun x (hx : x ≠ 0) => homogeneous_ne_zero_of_injective hhom hglobal (x := x) hx
  obtain ⟨Q, hQ0, hQ1⟩ := exists_spherical_regular_homotopy L
  exact exists_smoothing_of_spherical_regular_homotopy hhom hC1 hne Q equatorInclusion hQ0
    (fun x hx => by rw [hQ1 x hx]; rfl)

end BenBelgacemBennequin
