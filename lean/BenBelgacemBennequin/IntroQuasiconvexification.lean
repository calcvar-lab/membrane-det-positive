import BenBelgacemBennequin.IntroRankOne
import Homogenization.ZenvelopefactsPaper

/-!
# Quasiconvexification by the affine cell formula

This module proves the easy envelope inequality `QW ≤ ZW` without extra assumptions and records
the precise regularity input needed for the reverse inequality. The remaining finite-cell theorem
is the approximation step from `W1inf0` tests to `Aff0` tests.
-/

open MeasureTheory
open Filter Topology
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- Finiteness of `W` makes the affine cell envelope `Zaff` continuous: it is finite everywhere,
and Homogenization's rank-one-convexity theorem supplies local Lipschitz bounds on its domain. -/
theorem continuous_Zaff_of_finite {W : Mat m N → ℝ≥0∞}
    (hWfin : ∀ F, W F ≠ ⊤) : Continuous (Homogenization.Zaff W) := by
  have hZfin : ∀ F, Homogenization.Zaff W F ≠ ⊤ := by
    intro F htop
    have hle : Homogenization.Zaff W F ≤ W F := by
      rw [← ZW_eq_Zaff F]
      exact ZW_le_of_isQuasiconvex_domain F
    exact hWfin F (top_le_iff.mp (htop ▸ hle))
  have hcontReal : Continuous fun F => (Homogenization.Zaff W F).toReal := by
    refine continuous_iff_continuousAt.2 fun ξ => ?_
    have hdom : Homogenization.dom (Homogenization.Zaff W) = Set.univ := by
      ext F
      simp [Homogenization.dom, lt_top_iff_ne_top, hZfin]
    have hξ : ξ ∈ interior (Homogenization.dom (Homogenization.Zaff W)) := by
      rw [hdom, interior_univ]
      exact Set.mem_univ _
    obtain ⟨K, s, hs, hLip⟩ := Homogenization.citedZaffLocLip W ξ hξ
    exact (hLip.continuousOn.continuousWithinAt (mem_of_mem_nhds hs)).continuousAt hs
  have hEq : Homogenization.Zaff W = fun F =>
      ENNReal.ofReal (Homogenization.Zaff W F).toReal := by
    funext F
    exact (ENNReal.ofReal_toReal (hZfin F)).symm
  rw [hEq]
  exact ENNReal.continuous_ofReal.comp hcontReal

/-- Since `ZW` agrees with the centered-cell envelope, finiteness of `W` also implies
continuity of `ZW`. -/
theorem continuous_ZW_of_finite {W : Mat m N → ℝ≥0∞}
    (hWfin : ∀ F, W F ≠ ⊤) : Continuous (ZW W) := by
  have hEq : ZW W = Homogenization.Zaff W := by
    funext F
    exact ZW_eq_Zaff F
  rw [hEq]
  exact continuous_Zaff_of_finite hWfin

/-- The centered affine-cell envelope is continuous whenever its values are finite, even if
the original integrand takes the value `∞`. This is the regularity needed for the membrane
integrand after proving a growth bound for `ZW`. -/
theorem continuous_Zaff_of_finite_values {W : Mat m N → ℝ≥0∞}
    (hZfin : ∀ F, Homogenization.Zaff W F ≠ ⊤) :
    Continuous (Homogenization.Zaff W) := by
  have hcontReal : Continuous fun F => (Homogenization.Zaff W F).toReal := by
    refine continuous_iff_continuousAt.2 fun ξ => ?_
    have hdom : Homogenization.dom (Homogenization.Zaff W) = Set.univ := by
      ext F
      simp [Homogenization.dom, lt_top_iff_ne_top, hZfin]
    have hξ : ξ ∈ interior (Homogenization.dom (Homogenization.Zaff W)) := by
      rw [hdom, interior_univ]
      exact Set.mem_univ _
    obtain ⟨K, s, hs, hLip⟩ := Homogenization.citedZaffLocLip W ξ hξ
    exact (hLip.continuousOn.continuousWithinAt (mem_of_mem_nhds hs)).continuousAt hs
  have hEq : Homogenization.Zaff W = fun F =>
      ENNReal.ofReal (Homogenization.Zaff W F).toReal := by
    funext F
    exact (ENNReal.ofReal_toReal (hZfin F)).symm
  rw [hEq]
  exact ENNReal.continuous_ofReal.comp hcontReal

/-- `ZW` has the same finite-value continuity criterion, by equality with the centered-cell
envelope. -/
theorem continuous_ZW_of_finite_values {W : Mat m N → ℝ≥0∞}
    (hZfin : ∀ F, ZW W F ≠ ⊤) : Continuous (ZW W) := by
  have hEq : ZW W = Homogenization.Zaff W := by
    funext F
    exact ZW_eq_Zaff F
  rw [hEq]
  exact continuous_Zaff_of_finite_values (by simpa [hEq] using hZfin)

/-- A continuous finite cell envelope is bounded on each compact set. -/
theorem exists_ZW_bound_on_compact {W : Mat m N → ℝ≥0∞}
    (hZfin : ∀ A, ZW W A ≠ ⊤) {K : Set (Mat m N)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A ∈ K, ZW W A ≤ ENNReal.ofReal C := by
  have hcont : Continuous (ZW W) := continuous_ZW_of_finite_values hZfin
  have hcontReal : ContinuousOn (fun A => (ZW W A).toReal) K :=
    ENNReal.continuousOn_toReal.comp hcont.continuousOn (fun A _ => hZfin A)
  have hbdd : BddAbove ((fun A => (ZW W A).toReal) '' K) :=
    hK.bddAbove_image hcontReal
  obtain ⟨B, hB⟩ := bddAbove_def.mp hbdd
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro A hA
  have hreal : (ZW W A).toReal ≤ B := hB _ ⟨A, hA, rfl⟩
  rw [← ENNReal.ofReal_toReal (hZfin A)]
  exact ENNReal.ofReal_le_ofReal (hreal.trans (le_max_left B 0))

/-- The cell envelope satisfies its defining averaged inequality for every affine-cell corrector.
This is the part of quasiconvexity supplied directly by the cell formula. -/
theorem ZW_integral_inequality_of_mem_Aff0
    (W : Mat m N → ℝ≥0∞) (F : Mat m N) {ψ : Sp N → Tgt m}
    (hψ : ψ ∈ (Homogenization.Aff0 (unitCube N) : Set (Sp N → Tgt m))) :
    ZW W F ≤ ∫⁻ y in unitCube N, ZW W (F + fderiv ℝ ψ y) := by
  have hUo : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center N]
    exact isOpen_cube 1 _
  have hUb : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (Set.mem_univ i)).1.le,
        fun i => (hy i (Set.mem_univ i)).2.le⟩
  have hne : (unitCube N).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    intro i _
    constructor <;> norm_num
  have hfront : volume (frontier (unitCube N)) = 0 := by
    rw [unitCube_eq_cube_one_center N]
    exact volume_frontier_cube 1 _
  have hvol : volume (unitCube N) = 1 := by
    rw [unitCube_eq_cube_one_center N, volume_cube]
    simp
  have hmean := Homogenization.meanZaff W hUo hUb hne hfront hψ F
  rw [hvol, inv_one, one_mul] at hmean
  have hInt : (∫⁻ y in unitCube N, Homogenization.Zaff W (F + fderiv ℝ ψ y)) =
      ∫⁻ y in unitCube N, ZW W (F + fderiv ℝ ψ y) := by
    apply lintegral_congr_ae
    filter_upwards [] with y
    exact (ZW_eq_Zaff (W := W) (F + fderiv ℝ ψ y)).symm
  rw [ZW_eq_Zaff (W := W) F]
  exact hmean.trans_eq hInt

/-- Dominated convergence for the cell-envelope energy when all gradients stay in a
fixed compact set. This is the analytic bridge needed to turn almost-everywhere gradient
approximation into convergence of the `ZW` cell energies. -/
theorem ZW_integral_tendsto_of_gradient_tendsto_of_compact_bound
    {W : Mat m N → ℝ≥0∞} (hZfin : ∀ A, ZW W A ≠ ⊤)
    {K : Set (Mat m N)} (hKbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ A ∈ K, ZW W A ≤ ENNReal.ofReal C)
    (F : Mat m N) (φ : Sp N → Tgt m) (ψ : ℕ → Sp N → Tgt m)
    (hψK : ∀ n, ∀ᵐ y ∂(volume.restrict (unitCube N)),
      F + fderiv ℝ (ψ n) y ∈ K)
    (hgrad : ∀ᵐ y ∂(volume.restrict (unitCube N)),
      Tendsto (fun n => F + fderiv ℝ (ψ n) y) atTop
        (𝓝 (F + fderiv ℝ φ y))) :
    Tendsto (fun n => ∫⁻ y in unitCube N, ZW W (F + fderiv ℝ (ψ n) y)) atTop
      (𝓝 (∫⁻ y in unitCube N, ZW W (F + fderiv ℝ φ y))) := by
  obtain ⟨C, hC0, hC⟩ := hKbound
  let μ : Measure (Sp N) := volume.restrict (unitCube N)
  have hμtop : μ Set.univ ≠ ⊤ := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    have hUb : Bornology.IsBounded (unitCube N) := by
      rw [unitCube_eq_cube_one_center N]
      exact (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
        fun _ hy => ⟨fun i => by linarith [(hy i (Set.mem_univ i)).1],
          fun i => by linarith [(hy i (Set.mem_univ i)).2]⟩
    exact hUb.measure_lt_top.ne
  have hfiniteBound : ∫⁻ y, ENNReal.ofReal C ∂μ ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμtop
  have hmeas (n : ℕ) : Measurable (fun y : Sp N => ZW W (F + fderiv ℝ (ψ n) y)) := by
    exact (continuous_ZW_of_finite_values hZfin).measurable.comp
      (measurable_const.add (measurable_fderiv ℝ (ψ n)))
  have hbound : ∀ n, ∀ᵐ y ∂μ,
      ZW W (F + fderiv ℝ (ψ n) y) ≤ ENNReal.ofReal C := by
    intro n
    filter_upwards [hψK n] with y hy
    exact hC _ hy
  have hpoint : ∀ᵐ y ∂μ, Tendsto
      (fun n => ZW W (F + fderiv ℝ (ψ n) y)) atTop
      (𝓝 (ZW W (F + fderiv ℝ φ y))) := by
    filter_upwards [hgrad] with y hy
    exact (continuous_ZW_of_finite_values hZfin).continuousAt.tendsto.comp hy
  have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
    (μ := μ) (bound := fun _ : Sp N => ENNReal.ofReal C)
    (F := fun n y => ZW W (F + fderiv ℝ (ψ n) y))
    (f := fun y => ZW W (F + fderiv ℝ φ y)) hmeas hbound hfiniteBound hpoint
  simpa [μ] using hlim

/-- Energy-convergence form of the density of `Aff0` tests among Lipschitz zero-boundary tests.
It is the precise approximation input needed to pass the cell-envelope inequality from `Aff0`
to `W1inf0`. -/
def Aff0EnergyDensityOnUnitCube : Prop :=
  ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), (∀ F, W F ≠ ⊤) →
    ∀ (F : Mat m N) (φ : Sp N → Tgt m),
      φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) →
      ∃ ψ : ℕ → Sp N → Tgt m,
        (∀ n, ψ n ∈ (Homogenization.Aff0 (unitCube N) : Set (Sp N → Tgt m))) ∧
        Tendsto (fun n => ∫⁻ y in unitCube N, ZW W (F + fderiv ℝ (ψ n) y)) atTop
          (𝓝 (∫⁻ y in unitCube N, ZW W (F + fderiv ℝ φ y)))

/-- The precise geometric/analytic input needed to produce energy-convergent `Aff0`
approximants: gradients converge almost everywhere and stay in a fixed compact set. -/
def Aff0GradientCompactApproximation : Prop :=
  ∀ (m N : ℕ) (F : Mat m N) (φ : Sp N → Tgt m),
    φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) →
    ∃ K : Set (Mat m N), IsCompact K ∧
      ∃ ψ : ℕ → Sp N → Tgt m,
        (∀ n, ψ n ∈ (Homogenization.Aff0 (unitCube N) : Set (Sp N → Tgt m))) ∧
        (∀ n, ∀ᵐ y ∂(volume.restrict (unitCube N)),
          F + fderiv ℝ (ψ n) y ∈ K) ∧
        (∀ᵐ y ∂(volume.restrict (unitCube N)),
          Tendsto (fun n => F + fderiv ℝ (ψ n) y) atTop
            (𝓝 (F + fderiv ℝ φ y)))

/-- The gradients of Kuhn interpolants of one Lipschitz map have a common compact
range after adding a fixed matrix. The bound is uniform in the mesh size. -/
theorem kuhnGradient_mem_compact_ball_of_lipschitz
    {m N : ℕ} {f : Sp N → Tgt m} {Klip : ℝ≥0}
    (hf : LipschitzWith Klip f) {F : Mat m N} {h : ℝ} (hh : 0 < h)
    (x : Sp N) :
    F + fderiv ℝ (Homogenization.pwInterp h f) x ∈
      Metric.closedBall 0 (‖F‖ + (Klip * N : ℝ)) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖F + fderiv ℝ (Homogenization.pwInterp h f) x‖ ≤
        ‖F‖ + ‖fderiv ℝ (Homogenization.pwInterp h f) x‖ := norm_add_le _ _
    _ ≤ ‖F‖ + (Klip * N : ℝ) := by
      gcongr
      exact norm_fderiv_le_of_lipschitz ℝ (Homogenization.lipschitzWith_pwInterp hf hh)

/-- Rademacher's theorem gives almost-everywhere differentiability for the globally Lipschitz
zero-boundary tests used in the quasiconvexity definition. -/
theorem ae_differentiableAt_of_mem_W1inf0 {m N : ℕ} {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) :
    ∀ᵐ x ∂(volume : Measure (Sp N)), DifferentiableAt ℝ φ x := by
  obtain ⟨K, hK⟩ := hφ.1
  exact hK.ae_differentiableAt

/-- The gradient of a Lipschitz zero-boundary test is uniformly bounded everywhere, including
the default values of `fderiv` at its exceptional nondifferentiability points. -/
theorem exists_fderiv_bound_of_mem_W1inf0_general {m N : ℕ} {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) :
    ∃ C : ℝ≥0, ∀ x, ‖fderiv ℝ φ x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hφ.1
  exact ⟨K, fun x => norm_fderiv_le_of_lipschitz ℝ hK⟩

/-- At every differentiability point of a Lipschitz map, the gradients of its Kuhn
interpolants converge to the derivative as the mesh size tends to zero. The proof uses the
Fréchet remainder at the vertices of each simplex and the explicit `kuhnGrad` formula. -/
theorem tendsto_fderiv_pwInterp_of_differentiableAt
    {m N : ℕ} (hN : 0 < N) {f : Sp N → Tgt m} {x : Sp N}
    (hf : DifferentiableAt ℝ f x) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hhlim : Tendsto h atTop (𝓝 0))
    (hgood : ∀ n, x ∉ Homogenization.kuhnBad (h n)) :
    Tendsto (fun n => fderiv ℝ (Homogenization.pwInterp (h n) f) x)
      atTop (𝓝 (fderiv ℝ f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : Sp N → Tgt m := fun y => f y - f x - fderiv ℝ f x (y - x)
  have hrem := hf.hasFDerivAt.isLittleO
  have hremε : ∀ᶠ y in 𝓝 x, ‖R y‖ ≤ (ε / (4 * N)) * ‖y - x‖ := by
    simpa [R] using hrem.def (c := ε / (4 * (N : ℝ))) (by positivity)
  obtain ⟨δ, hδ, hδrem⟩ := Metric.eventually_nhds_iff_ball.mp hremε
  have hsmall : ∀ᶠ n : ℕ in atTop, h n < δ := by
    have hδmem : Set.Iio δ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by linarith)
    exact hhlim.eventually hδmem
  filter_upwards [hsmall] with n hn
  obtain ⟨k, σ, hxP⟩ := Homogenization.exists_mem_kuhnPiece (hh n) (hgood n)
  have hfd := (Homogenization.hasFDerivAt_pwInterp_of_mem_kuhnPiece (f := f) hxP).fderiv
  rw [hfd]
  have hvBound (j : ℕ) : ‖Homogenization.kuhnVertex (h n) k σ j - x‖ ≤ h n :=
    Homogenization.norm_kuhnVertex_sub_le (hh n) hxP j
  have hRbound (j : ℕ) : ‖R (Homogenization.kuhnVertex (h n) k σ j)‖ ≤
      (ε / (4 * N)) * h n := by
    apply (hδrem _ (Metric.mem_ball.mpr (by
      rw [dist_eq_norm]
      exact (hvBound j).trans_lt hn))).trans
    exact mul_le_mul_of_nonneg_left (hvBound j) (by positivity)
  have hcoord (j : Fin N) : ‖(Homogenization.kuhnGrad (h n) f k σ -
      fderiv ℝ f x) (Pi.single (σ j) 1)‖ ≤ 2 * (ε / (4 * N)) := by
    let v₀ := Homogenization.kuhnVertex (h n) k σ (j : ℕ)
    let v₁ := Homogenization.kuhnVertex (h n) k σ ((j : ℕ) + 1)
    have hdiff : (Homogenization.kuhnGrad (h n) f k σ - fderiv ℝ f x)
        (Pi.single (σ j) 1) = (h n)⁻¹ • (R v₁ - R v₀) := by
      rw [sub_apply, Homogenization.kuhnGrad_apply_single]
      have hedge := Homogenization.kuhnVertex_succ_sub (h n) k σ j
      have hL : fderiv ℝ f x (v₁ - v₀) = (h n) • fderiv ℝ f x (Pi.single (σ j) 1) := by
        rw [hedge, map_smul]
      have hR : R v₁ - R v₀ = (f v₁ - f v₀) - fderiv ℝ f x (v₁ - v₀) := by
        dsimp [R]
        simp only [map_sub]
        abel
      rw [hR, hedge, map_smul, smul_sub, smul_sub, smul_smul,
        inv_mul_cancel₀ (ne_of_gt (hh n)), one_smul]
      module
    rw [hdiff, norm_smul]
    have hinv : |(h n)⁻¹| = (h n)⁻¹ := abs_of_pos (inv_pos.mpr (hh n))
    rw [Real.norm_eq_abs, hinv]
    calc
      (h n)⁻¹ * ‖R v₁ - R v₀‖ ≤ (h n)⁻¹ * (‖R v₁‖ + ‖R v₀‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (hh n).le)
      _ ≤ (h n)⁻¹ * (ε / (4 * N) * h n + ε / (4 * N) * h n) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hh n).le)
        exact add_le_add (hRbound _) (hRbound _)
      _ = 2 * (ε / (4 * N)) := by
        rw [show ε / (4 * N) * h n + ε / (4 * N) * h n =
          2 * (ε / (4 * N)) * h n by ring]
        calc
          (h n)⁻¹ * (2 * (ε / (4 * N)) * h n) =
              2 * (ε / (4 * N)) * ((h n)⁻¹ * h n) := by ring
          _ = 2 * (ε / (4 * N)) := by
            rw [inv_mul_cancel₀ (ne_of_gt (hh n)), mul_one]
  have hnorm : ‖Homogenization.kuhnGrad (h n) f k σ - fderiv ℝ f x‖ ≤
      (N : ℝ) * (2 * (ε / (4 * N))) := by
    calc
      _ ≤ ∑ j : Fin N, ‖(Homogenization.kuhnGrad (h n) f k σ -
          fderiv ℝ f x) (Pi.single j 1)‖ := Homogenization.opNorm_le_sum_single _
      _ = ∑ j : Fin N, ‖(Homogenization.kuhnGrad (h n) f k σ -
          fderiv ℝ f x) (Pi.single (σ j) 1)‖ := by
            rw [← Equiv.sum_comp σ]
      _ ≤ ∑ _j : Fin N, 2 * (ε / (4 * N)) :=
            Finset.sum_le_sum fun j _ => hcoord j
      _ = (N : ℝ) * (2 * (ε / (4 * N))) := by simp
  have hbound : ‖Homogenization.kuhnGrad (h n) f k σ - fderiv ℝ f x‖ < ε := by
    calc
      _ ≤ (N : ℝ) * (2 * (ε / (4 * N))) := hnorm
      _ < ε := by field_simp; linarith
  rw [dist_eq_norm]
  exact hbound

/-- Almost-everywhere convergence of Kuhn-interpolant gradients for Lipschitz data. Each
interpolation skeleton is null, and Rademacher supplies differentiability of the data almost
everywhere; the preceding pointwise lemma then applies on the countable common full-measure set. -/
theorem ae_tendsto_fderiv_pwInterp_of_lipschitz
    {m N : ℕ} (hN : 0 < N) {f : Sp N → Tgt m} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(volume : Measure (Sp N)),
      Tendsto (fun n : ℕ => fderiv ℝ
        (Homogenization.pwInterp (1 / ((n : ℝ) + 1)) f) x) atTop
        (𝓝 (fderiv ℝ f x)) := by
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh : ∀ n, 0 < h n := by
    intro n
    dsimp [h]
    positivity
  have hhlim : Tendsto h atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [h, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hbad (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Homogenization.kuhnBad (h n) :=
    measure_eq_zero_iff_ae_notMem.mp (Homogenization.volume_kuhnBad (h n))
  have hgood : ∀ᵐ x ∂(volume : Measure (Sp N)),
      ∀ n, x ∉ Homogenization.kuhnBad (h n) := ae_all_iff.mpr hbad
  filter_upwards [hf.ae_differentiableAt, hgood] with x hdiff hmesh
  exact tendsto_fderiv_pwInterp_of_differentiableAt hN hdiff hh hhlim hmesh

/-- Compactly controlled almost-everywhere gradient approximation implies convergence of the
`ZW` cell energies, by the preceding compact bound and dominated-convergence theorem. -/
theorem Aff0EnergyDensityOnUnitCube_of_gradient_compact_approximation
    (happrox : Aff0GradientCompactApproximation) : Aff0EnergyDensityOnUnitCube := by
  intro m N W hWfin F φ hφ
  obtain ⟨K, hK, ψ, hψ, hψK, hgrad⟩ := happrox m N F φ hφ
  have hZfin : ∀ A, ZW W A ≠ ⊤ := by
    intro A htop
    exact hWfin A (top_le_iff.mp (htop ▸ ZW_le_of_isQuasiconvex_domain A))
  obtain ⟨C, hC0, hC⟩ := exists_ZW_bound_on_compact hZfin hK
  refine ⟨ψ, hψ, ?_⟩
  exact ZW_integral_tendsto_of_gradient_tendsto_of_compact_bound hZfin
    ⟨C, hC0, hC⟩ F φ ψ hψK hgrad

/-- The affine-cell inequality extends to all `W1inf0` tests under the stated energy-density input. -/
theorem isQuasiconvex_ZW_of_aff0_energy_density
    (hdense : Aff0EnergyDensityOnUnitCube)
    {W : Mat m N → ℝ≥0∞} (hWfin : ∀ F, W F ≠ ⊤) : IsQuasiconvex (ZW W) := by
  intro F φ hφ
  obtain ⟨ψ, hψ, hlim⟩ := hdense m N W hWfin F φ hφ
  have hpoint (n : ℕ) := ZW_integral_inequality_of_mem_Aff0 W F (hψ n)
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds) hlim hpoint

/-- The same cell-envelope quasiconvexity conclusion applies to an extended-valued integrand
whenever its affine cell formula is finite everywhere. The proof uses compact gradient
approximation and dominated convergence for the now finite, continuous `ZW`. -/
theorem isQuasiconvex_ZW_of_finite_ZW
    (happrox : Aff0GradientCompactApproximation)
    {W : Mat m N → ℝ≥0∞} (hZfin : ∀ F, ZW W F ≠ ⊤) : IsQuasiconvex (ZW W) := by
  intro F φ hφ
  obtain ⟨K, hK, ψ, hψ, hψK, hgrad⟩ := happrox m N F φ hφ
  obtain ⟨C, hC0, hC⟩ := exists_ZW_bound_on_compact hZfin hK
  have hψEnergy := ZW_integral_tendsto_of_gradient_tendsto_of_compact_bound
    hZfin ⟨C, hC0, hC⟩ F φ ψ hψK hgrad
  have hpoint (n : ℕ) := ZW_integral_inequality_of_mem_Aff0 W F (hψ n)
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds) hψEnergy hpoint

private theorem ZW_mono {g W : Mat m N → ℝ≥0∞} (h : g ≤ W) (F : Mat m N) :
    ZW g F ≤ ZW W F := by
  apply le_iInf₂
  intro φ hφ
  exact (iInf₂_le φ hφ).trans (lintegral_mono fun y => h (F + fderiv ℝ φ y))

/-- Every measurable quasiconvex minorant in the definition of `QW` is bounded by `ZW`. -/
theorem QW_le_ZW (W : Mat m N → ℝ≥0∞) (F : Mat m N) : QW W F ≤ ZW W F := by
  unfold QW
  apply iSup_le
  intro g
  apply iSup_le
  intro hg
  exact (le_ZW_of_isQuasiconvex hg.2.1 F).trans (ZW_mono hg.2.2 F)

/-- A continuous quasiconvex cell envelope below `W` is an admissible competitor in `QW`. -/
theorem ZW_le_QW_of_continuous_quasiconvex
    (W : Mat m N → ℝ≥0∞) (hcont : Continuous (ZW W))
    (hqc : IsQuasiconvex (ZW W)) (F : Mat m N) : ZW W F ≤ QW W F := by
  unfold QW
  exact le_iSup₂_of_le (ZW W)
    ⟨hcont.measurable, hqc, fun X => ZW_le_of_isQuasiconvex_domain X⟩ le_rfl

/-- If `ZW` is continuous and quasiconvex, the two envelopes agree. -/
theorem QW_eq_ZW_of_continuous_quasiconvex
    (W : Mat m N → ℝ≥0∞) (hcont : Continuous (ZW W))
    (hqc : IsQuasiconvex (ZW W)) : QW W = ZW W := by
  funext F
  exact le_antisymm (QW_le_ZW W F)
    (ZW_le_QW_of_continuous_quasiconvex W hcont hqc F)

/-- Quasiconvexification by the affine-cell formula extends to integrands whose cell formula
is finite everywhere; finiteness of the original integrand is not required. -/
theorem QW_eq_ZW_of_ZW_finite
    (happrox : Aff0GradientCompactApproximation)
    {W : Mat m N → ℝ≥0∞} (hZfin : ∀ F, ZW W F ≠ ⊤) : QW W = ZW W :=
  QW_eq_ZW_of_continuous_quasiconvex W (continuous_ZW_of_finite_values hZfin)
    (isQuasiconvex_ZW_of_finite_ZW happrox hZfin)

/-- The finite-valued formula reduces to proving continuity and quasiconvexity of the affine
cell envelope. This interface is intended for the finite-cell approximation lemma. -/
theorem quasiconvexificationFormula_of_finite_cell_regular
    (hqc : ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞),
      Measurable W → (∀ F, W F ≠ ⊤) → IsQuasiconvex (ZW W)) :
    quasiconvexificationFormula := by
  intro m N W hWm hWfin
  exact QW_eq_ZW_of_continuous_quasiconvex W (continuous_ZW_of_finite hWfin)
    (hqc m N W hWm hWfin)

/-- Finite-valued quasiconvexification follows from the energy-density approximation of `Aff0`
tests by `W1inf0` tests. -/
theorem quasiconvexificationFormula_of_Aff0EnergyDensity
    (hdense : Aff0EnergyDensityOnUnitCube) : quasiconvexificationFormula := by
  intro m N W hWm hWfin
  exact QW_eq_ZW_of_continuous_quasiconvex W (continuous_ZW_of_finite hWfin)
    (isQuasiconvex_ZW_of_aff0_energy_density hdense hWfin)

end

end BenBelgacemBennequin
