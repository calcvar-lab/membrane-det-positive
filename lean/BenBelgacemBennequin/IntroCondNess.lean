import BenBelgacemBennequin.IntroQuasiconvexification
import BenBelgacemBennequin.IntroPeriodicCell
import BenBelgacemBennequin.IntroPeriodicLayer
import BenBelgacemBennequin.ConcentrationLp

/-!
# The necessary quasiconvexity condition

This isolates the periodic oscillation construction in the form actually used by the
Ball–Murat argument. The construction must supply a weakly convergent sequence whose energy
converges to the periodic cell average; the implication from weak lower semicontinuity to the
Morrey inequality is proved here.
-/

open MeasureTheory Filter
open Topology
open scoped ENNReal NNReal
open Homogenization


namespace BenBelgacemBennequin

noncomputable section

/-- Periodic recovery-sequence input for the Ball–Murat necessary-condition argument.

The missing analytic proof is the oscillating construction on a general bounded open set and the
periodic Riemann–Lebesgue limit. This proposition is an explicit hypothesis, not a Lean axiom. -/
def BallMuratPeriodicRecovery : Prop :=
  ∀ (m N : ℕ) (p : ℝ≥0∞) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞),
    GoodDomain Ω → 1 < p → p < ⊤ → Measurable W →
    ∀ (F : Mat m N) (φ : Sp N → Tgt m),
      φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) →
      ∃ u : ℕ → W1p N m p Ω, ∃ v : W1p N m p Ω,
        WeakW1pTendsto p Ω u v ∧
        energy W v = volume Ω * W F ∧
        Tendsto (fun n => energy W (u n)) atTop
          (𝓝 (volume Ω * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)))

/-- Weak lower semicontinuity plus the periodic recovery sequences implies quasiconvexity. -/
theorem condNessDeQuasi_of_periodic_recovery
    (hrec : BallMuratPeriodicRecovery) : condNessDeQuasi := by
  intro m N p Ω W hΩ hp hptop hWm hLSC
  intro F φ hφ
  obtain ⟨u, v, hweak, hbase, henergy⟩ := hrec m N p Ω W hΩ hp hptop hWm F φ hφ
  have hsemi := hLSC u v hweak
  rw [hbase, henergy.liminf_eq] at hsemi
  have hvol : 0 < volume Ω := IsOpen.measure_pos (μ := volume) hΩ.1 hΩ.2.2.1
  have hvolTop : volume Ω ≠ ⊤ := (hΩ.2.1.measure_lt_top).ne
  apply le_of_not_gt
  intro hnot
  have hlt := ENNReal.mul_lt_mul_left hvol.ne' hvolTop hnot
  have hreverse : volume Ω *
      ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) < volume Ω * W F := by
    simpa [mul_comm] using hlt
  exact (not_lt_of_ge hsemi) hreverse

/-- The finite-grid recovery construction proves the Morrey inequality whenever the affine and
periodic-cell energies are finite. The remaining extended-valued case requires a recovery family
whose oscillations fill the domain with no boundary layer. -/
theorem morrey_inequality_of_finiteGrid_recovery
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)}
    (hΩ : GoodDomain Ω) (hr : 1 < r)
    (W : Mat m N → ℝ≥0∞) (hLSC : IsSWLSC (ENNReal.ofReal r) Ω W)
    (F : Mat m N) (φ : Sp N → Tgt m)
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)))
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M)
    (hcell : (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) ≠ ⊤)
    (hF : W F ≠ ⊤) :
    W F ≤ ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
  classical
  obtain ⟨⟨K, hK⟩, hzero⟩ := hφ
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  obtain ⟨u, _g, _hgLip, _hfun, _hgrad, _hzero, _hbound, _hlocal, _hout,
      ⟨v, hweak, hvFun, hvGrad⟩, henergy⟩ :=
    exists_finiteGrid_recovery_sequence_weakW1p_energy
      hr hΩ.1 hΩ.2.1 W F φ hK hzero M hM hM0 hcell hF
  have hbase : energy W v = volume Ω * W F := by
    rw [energy, hvGrad]
    simp [lintegral_const, Measure.restrict_apply, hΩ.1.measurableSet, mul_comm]
  have hsemi := hLSC u v hweak
  rw [hbase, henergy.liminf_eq] at hsemi
  have hvol : 0 < volume Ω := IsOpen.measure_pos (μ := volume) hΩ.1 hΩ.2.2.1
  have hvolTop : volume Ω ≠ ⊤ := hΩ.2.1.measure_lt_top.ne
  apply le_of_not_gt
  intro hnot
  have hlt := ENNReal.mul_lt_mul_left hvol.ne' hvolTop hnot
  have hreverse : volume Ω *
      (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) < volume Ω * W F := by
    simpa [mul_comm] using hlt
  exact (not_lt_of_ge hsemi) hreverse

/-- A zero-boundary Lipschitz perturbation on the unit cube is globally bounded. On the compact
closure of the cube this is boundedness of a continuous map; outside the cube the map vanishes. -/
theorem exists_uniform_bound_W1inf0_unitCube {m N : ℕ} {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖φ y‖ ≤ M := by
  rcases hφ with ⟨⟨K, hK⟩, hzero⟩
  have hbounded : Bornology.IsBounded (unitCube N) := by
    simpa [unitCube_eq_cube_one_center] using
      (Homogenization.isBounded_cube 1 (fun _ : Fin N => (1 / 2 : ℝ)))
  obtain ⟨M, hM⟩ := hbounded.isCompact_closure.exists_bound_of_continuousOn
    hK.continuous.continuousOn.norm
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro y
  by_cases hy : y ∈ unitCube N
  · have hbound := hM y (subset_closure hy)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (φ y))] using
      hbound.trans (le_max_left _ _)
  · rw [hzero y hy]
    simp

/-- Morrey's inequality in the finite-energy case, with the uniform corrector bound derived from
the `W^{1,∞}_0` hypothesis rather than supplied separately. -/
theorem morrey_inequality_of_finite_affine_energy
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)}
    (hΩ : GoodDomain Ω) (hr : 1 < r)
    (W : Mat m N → ℝ≥0∞) (hLSC : IsSWLSC (ENNReal.ofReal r) Ω W)
    (F : Mat m N) (φ : Sp N → Tgt m)
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)))
    (hcell : (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) ≠ ⊤)
    (hF : W F ≠ ⊤) :
    W F ≤ ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_bound_W1inf0_unitCube hφ
  exact morrey_inequality_of_finiteGrid_recovery hΩ hr W hLSC F φ hφ M hM hcell hF

/-- A finite-valued integrand satisfying weak lower semicontinuity is quasiconvex. This proves
the finite-valued subcase of the Ball--Murat necessary condition; the remaining extended-valued
case is isolated by `W(F)=∞` and a finite cell average. -/
theorem isQuasiconvex_of_swlsc_of_finite_valued
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)}
    (hΩ : GoodDomain Ω) (hr : 1 < r)
    (W : Mat m N → ℝ≥0∞) (hLSC : IsSWLSC (ENNReal.ofReal r) Ω W)
    (hWfinite : ∀ F, W F ≠ ⊤) : IsQuasiconvex W := by
  intro F φ hφ
  by_cases hcell : (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) = ⊤
  · rw [hcell]
    exact le_top
  · exact morrey_inequality_of_finite_affine_energy hΩ hr W hLSC F φ hφ hcell (hWfinite F)

/-- The finite-valued subcase of `condNessDeQuasi` for an arbitrary finite ENNReal exponent.
This transports the real-exponent finite-grid argument through `ENNReal.toReal`. -/
theorem condNessDeQuasi_finite_valued
    {m N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (hΩ : GoodDomain Ω) (hp : 1 < p) (hptop : p < ⊤)
    (W : Mat m N → ℝ≥0∞) (hLSC : IsSWLSC p Ω W)
    (hWfinite : ∀ F, W F ≠ ⊤) : IsQuasiconvex W := by
  let r : ℝ := p.toReal
  have hr : 1 < r := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).2 hp
  have hpEq : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hptop.ne
  apply isQuasiconvex_of_swlsc_of_finite_valued hΩ hr W ?_ hWfinite
  simpa [hpEq] using hLSC

/-- The Ball--Murat necessary condition for extended-valued integrands.  When the affine
energy is infinite, the competitors are the globally periodic perturbations: they fill all of
`Ω`, so the energy limit never charges a boundary layer with `W F`. -/
theorem condNessDeQuasi_proof : condNessDeQuasi := by
  intro m N p Ω W hΩ hp hptop hWm hLSC
  intro F φ hφ
  by_cases hcell : (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) = ⊤
  · rw [hcell]
    exact le_top
  by_cases hF : W F = ⊤
  ·
    obtain ⟨M, hM0, hM⟩ := exists_uniform_bound_W1inf0_unitCube hφ
    obtain ⟨⟨K, hK⟩, hzero⟩ := hφ
    let r : ℝ := p.toReal
    have hr : 1 < r := by
      dsimp [r]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).2 hp
    have hpeq : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hptop.ne
    obtain ⟨u, g, hgp, hfun, hgrad, hbound, ⟨v, hweak, hvfun, hvgrad⟩⟩ :=
      exists_periodicGrid_recovery_sequence_weakW1p hr hΩ.1 hΩ.2.1 F φ hK hzero M hM hM0
    let c : Sp N := fun _ => (1 / 2 : ℝ)
    let ψ : Sp N → Tgt m := fun y => φ (y + c)
    have hshift : ∀ y, y + c ∈ unitCube N ↔ y ∈ cube 1 (0 : Sp N) := by
      intro y
      rw [unitCube_eq_cube_one_center]
      simp only [Homogenization.cube, Set.mem_pi]
      constructor <;> intro h i
      · have hi := h i
        simp only [Set.mem_Ioo] at hi ⊢
        simp [c, Pi.add_apply] at hi ⊢
        constructor <;> linarith
      · have hi := h i
        simp only [Set.mem_Ioo] at hi ⊢
        simp [c, Pi.add_apply] at hi ⊢
        constructor <;> linarith
    have htr : LipschitzWith 1 (fun y : Sp N => y + c) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp [dist_add_right]
    have hψLip : LipschitzWith K ψ := by
      simpa only [Function.comp_def, ψ, mul_one] using hK.comp htr
    have hψzero : ∀ y ∉ cube 1 (0 : Sp N), ψ y = 0 := by
      intro y hy
      apply hzero
      intro hy'
      exact hy ((hshift y).1 hy')
    have hcellψ :
        (∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ ψ y)) =
          ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) :=
      lintegral_centeredCorrector_eq_unitCube W φ F
    have hcellψne : (∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ ψ y)) ≠ ⊤ := by
      rw [hcellψ]
      exact hcell
    have hperEnergy := tendsto_lintegral_periodicGridCopySum_on_open
      hΩ.1 hΩ.2.1 hΩ.2.2.1 W hWm F hψLip hψzero hcellψne
    have hseq (n : ℕ) : energy W (u n) =
        ∫⁻ x in Ω, W (F + fderiv ℝ
          (periodicGridCopySum ψ (1 / ((n : ℝ) + 1))) x) := by
      rw [energy, hgrad n, (hgp n).1]
    have henergy : Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (volume Ω * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) := by
      have hper' : Tendsto (fun n : ℕ =>
          ∫⁻ x in Ω, W (F + fderiv ℝ
            (periodicGridCopySum ψ (1 / ((n : ℝ) + 1))) x)) atTop
          (𝓝 (volume Ω * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) := by
        simpa only [hcellψ] using hperEnergy
      exact hper'.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm)
    have hbase : energy W v = ⊤ := by
      rw [energy, hvgrad]
      have hvol : 0 < volume Ω := IsOpen.measure_pos (μ := volume) hΩ.1 hΩ.2.2.1
      simp [lintegral_const, Measure.restrict_apply, hΩ.1.measurableSet, hF,
        hvol.ne']
    have hLSC' : IsSWLSC (ENNReal.ofReal r) Ω W := by simpa [hpeq] using hLSC
    have hsemi := hLSC' u v hweak
    rw [hbase, henergy.liminf_eq] at hsemi
    have hlimne : volume Ω *
        (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) ≠ ⊤ :=
      ENNReal.mul_ne_top hΩ.2.1.measure_lt_top.ne hcell
    exact False.elim (hlimne (top_le_iff.mp hsemi))
  · exact morrey_inequality_of_finite_affine_energy hΩ
      (by
        have hr' := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).2 hp
        simpa using hr')
      W (by
        have hpEq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop.ne
        simpa [hpEq] using hLSC)
      F φ hφ (by
        simpa using hcell) hF

end

end BenBelgacemBennequin
