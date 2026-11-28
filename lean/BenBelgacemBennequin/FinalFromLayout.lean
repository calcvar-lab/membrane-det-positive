import BenBelgacemBennequin.LayoutApproximation
import BenBelgacemBennequin.FinalReduction

/-!
# The final conclusion from a smoothing layout

If the piecewise affine map of the final statement admits a smoothing layout
whose region `W` contains the closure of the domain, the full conclusion of
`benBelgacemBennequinApproximation` holds.
-/

namespace BenBelgacemBennequin

open Set Filter Metric MeasureTheory Homogenization
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

theorem final_of_layout {ε κ : Type*} [Fintype ε] [Fintype κ] (L : SmoothingLayout ε κ)
    (hballs : ∀ k k', k ≠ k' → Disjoint (ball (L.v k) (2 * L.ρ₀)) (ball (L.v k') (2 * L.ρ₀)))
    (hφs : ∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) → ContDiffAt ℝ 1 L.φ x)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hφj : ∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) → δ₁ ≤ jacobian2 L.φ x)
    {Cφ : ℝ} (hCφ : 0 ≤ Cφ)
    (hφg : ∀ x ∈ L.W, ‖fderiv ℝ L.φ x‖ ≤ Cφ)
    (hnp : ∀ e, cross (L.ξ e) (L.a e) ≠ 0) (hnm : ∀ e, cross (L.ξ e) (L.b e) ≠ 0)
    (hnf : ∀ e (κ' : ℝ), 0 < κ' → cross (L.ξ e) (L.b e) ≠ -(κ' • cross (L.ξ e) (L.a e)))
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hKW : toSp2 ⁻¹' closure Ω ⊆ L.W) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p < ⊤)
    {u : W1p 2 3 p Ω} (hu : ∀ x ∈ Ω, u.toFun x = toModel L.φ x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  have hp : p ≠ ∞ := hpt.ne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by
    intro h; rw [h] at hp1; exact absurd hp1 (by norm_num)) hp
  set Ω' := toSp2 ⁻¹' Ω
  have hΩo : IsOpen Ω' := hΩ.preimage toSp2.continuous
  have hcl : closure Ω' = toSp2 ⁻¹' closure Ω := (toSp2.toHomeomorph.preimage_closure Ω).symm
  have hK : IsCompact (closure Ω') := by
    rw [hcl]
    exact toSp2.toHomeomorph.isCompact_preimage.mpr hΩb.isCompact_closure
  obtain ⟨ψ, δ, hδ, hψc, hJ, hv, hg⟩ :=
    L.exists_approximation hballs hφs hδ₁ hφj hCφ hφg hnp hnm
    hnf hΩo hK (hcl ▸ hKW) hp hp0
  exact final_of_euclidean hΩ hu ψ hδ hψc
    (fun n y hy => lt_of_lt_of_le hδ (hJ n y (hcl ▸ hy)))
    (fun n y hy => hJ n y (subset_closure hy))
    (fun n => ((hψc n).continuous.sub L.φ_cont).aestronglyMeasurable)
    (fun n => (((hψc n).continuous_fderiv one_ne_zero).aestronglyMeasurable).sub
      (measurable_fderiv ℝ L.φ).aestronglyMeasurable)
    hv hg

end

end BenBelgacemBennequin
