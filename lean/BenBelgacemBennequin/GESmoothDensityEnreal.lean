import BenBelgacemBennequin.GESmoothDensity

/-! The final smooth-density statement with the standard `ℝ≥0∞` exponent. -/

namespace BenBelgacemBennequin

open MeasureTheory Homogenization Filter Topology
open scoped ENNReal NNReal

noncomputable section

/-- For every finite exponent `1 ≤ p < ∞`, a bounded Lipschitz domain admits
compactly supported smooth approximants in `W^{1,p}`, with the pointwise
derivatives converging to the weak gradient in the same `Lᵖ` norm. This is the
`ℝ≥0∞`-exponent form used by the Section 4.1 statement. -/
theorem exists_smooth_compact_sequence_w1p_lipschitz_enreal
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hLip : IsLipschitzDomain Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p < ⊤)
    (u : W1p 2 3 p Ω) :
    ∃ φ : ℕ → Sp 2 → Tgt 3,
      (∀ n, HasCompactSupport (φ n) ∧ ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - u.grad) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  have hpTop' : p ≠ ⊤ := ne_of_lt hpTop
  have hpEq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpTop'
  have hpReal : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hpTop' hp
    simpa using h
  let u' : W1p 2 3 (ENNReal.ofReal p.toReal) Ω := {
    toFun := u.toFun
    grad := u.grad
    memLp := by simpa [hpEq] using u.memLp
    memLp_grad := by simpa [hpEq] using u.memLp_grad
    weak := u.weak }
  obtain ⟨φ, hφ, hvalue, hgrad⟩ := exists_smooth_compact_sequence_w1p_lipschitz
    hΩ hbounded hLip hpReal u'
  exact ⟨φ, hφ, by simpa [u', hpEq] using hvalue,
    by simpa [u', hpEq] using hgrad⟩

end

end BenBelgacemBennequin
