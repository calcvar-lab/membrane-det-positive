import BenBelgacemBennequin.SmoothingLayout

/-!
# One stage of the smoothing on a layout

For a width `η` and vertex patches `G k` agreeing with the smoothed vertex
cones outside `ball (v k) (η/4)`, the layout satisfies the hypotheses of the
abstract assembly.
-/

namespace BenBelgacemBennequin

open Set Filter Metric
open scoped RealInnerProductSpace Topology

noncomputable section

theorem contDiffAt_edgeSmooth (ξ a b : E3) {f : ℝ → ℝ} {y : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f y.1) (hpos : 0 < f y.1) :
    ContDiffAt ℝ 1 (edgeSmooth ξ a b f) y := by
  have hf1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => f z.1) y := hf.comp y contDiffAt_fst
  have hq : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.2 / f z.1) y :=
    contDiffAt_snd.div hf1 hpos.ne'
  exact (contDiffAt_fst.smul contDiffAt_const).add
    (hf1.smul ((contDiff_edgeProfile a b).contDiffAt.comp y hq))

namespace SmoothingLayout

variable {ε κ : Type*} [Fintype ε] [Fintype κ] (L : SmoothingLayout ε κ)

theorem contDiff_chart (e : ε) : ContDiff ℝ 1 (L.chart e) := by
  unfold chart edgeChart
  exact ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).prodMk
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)

theorem band_smooth {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hηℓ : ∀ e, 4 * η < L.ℓ e) (e : ε)
    {x : E2} (hx : x ∈ L.rhombus e) : ContDiffAt ℝ 1 (L.band c η e) x := by
  obtain ⟨-, -, -, hC⟩ := exists_hasDerivAt_edgeWidth hc.le hη (hηℓ e) (L.chart e x).1
  have hpos := edgeWidth_pos hc hη hx.1 hx.2.1
  exact contDiffAt_const.add ((contDiffAt_edgeSmooth _ _ _ hC hpos).comp x
    (L.contDiff_chart e).contDiffAt)

/-- **One stage of the assembly.** -/
theorem assemblyHyp {c η : ℝ} (hc : 0 < c) (hcs : c < L.slope) (hη : 0 < η)
    (hηℓ : ∀ e, 4 * η < L.ℓ e) (hηρ : η ≤ L.ρ₀)
    (hballs : ∀ k k', k ≠ k' → Disjoint (ball (L.v k) (2 * L.ρ₀)) (ball (L.v k') (2 * L.ρ₀)))
    (hφs : ∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) → ContDiffAt ℝ 1 L.φ x)
    (G : κ → E2 → E3) (hG : ∀ k, ContDiff ℝ 1 (G k))
    (hGout : ∀ k x, η / 4 ≤ ‖x - L.v k‖ →
      G k x = L.φ (L.v k) + (L.V k).smoothed c (x - L.v k)) :
    AssemblyHyp L.φ L.rhombus (L.band c η) L.v (η / 4) G L.W where
  R_open := L.isOpen_rhombus
  R_disj := fun e e' h => L.rhombus_disjoint h
  r_pos := by positivity
  balls_disj := fun k k' h => (hballs k k' h).mono (ball_subset_ball (by linarith))
    (ball_subset_ball (by linarith))
  phi_smooth := hφs
  band_vanish := fun e x hxW hx hxv => L.band_vanish hc hcs hη e hxW hx hxv
  band_smooth := fun e x hx => L.band_smooth hc hη hηℓ e hx
  vertex_smooth := hG
  annulus := fun k x h1 h2 => by
    rw [hGout k x h1, L.bandAssembly_near_vertex hc hcs hη hηℓ k (by linarith)
      (by linarith)]

end SmoothingLayout

end

end BenBelgacemBennequin
