import BenBelgacemBennequin.IntroConvex
import BenBelgacemBennequin.IntroQuasiconvexification
import Homogenization.ApproxConvexZero

/-!
# Compact-gradient affine approximation on a cube

We apply Homogenization's proved convex-zero approximation theorem to the indicator of a closed
ball. Finite energy then forces the gradients of the affine correctors to lie in that ball almost
everywhere.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- The convex indicator of a closed ball in the matrix space. -/
def gradientBallIndicator (R : ℝ) : Mat m N → ℝ≥0∞ := fun A =>
  if ‖A‖ ≤ R then 0 else ⊤

theorem convexENN_gradientBallIndicator {R : ℝ} (hR : 0 ≤ R) :
    ConvexENN (gradientBallIndicator (m := m) (N := N) R) := by
  classical
  intro A B t ht
  by_cases hA : ‖A‖ ≤ R
  · by_cases hB : ‖B‖ ≤ R
    · have hcomb : (t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have ht0 : 0 ≤ (t : ℝ) := NNReal.coe_nonneg _
        have hu : 0 ≤ ((1 - t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        have hcoeff : (t : ℝ) + ((1 - t : ℝ≥0) : ℝ) = 1 := by
          rw [NNReal.coe_sub ht]
          simp
        change ‖(t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B‖ ≤ R
        calc
          ‖(t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B‖ ≤
              ‖(t : ℝ) • A‖ + ‖((1 - t : ℝ≥0) : ℝ) • B‖ := norm_add_le _ _
          _ ≤ (t : ℝ) * R + ((1 - t : ℝ≥0) : ℝ) * R := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
              norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
            exact add_le_add (mul_le_mul_of_nonneg_left hA ht0)
              (mul_le_mul_of_nonneg_left hB hu)
          _ = R := by rw [← add_mul, hcoeff, one_mul]
      have hcomb' : ‖(t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hcomb
      simp [gradientBallIndicator, hA, hB, hcomb']
    · by_cases ht0 : t = 0
      · have hval : (t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B = B := by
          simp [ht0]
        simp [gradientBallIndicator, hA, hB, ht0, hval]
      · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
        by_cases ht1 : t = 1
        · have hval : (t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B = A := by simp [ht1]
          simp [gradientBallIndicator, hA, hB, ht1, hval]
        · have htlt : t < 1 := lt_of_le_of_ne ht ht1
          have hpos : 0 < (1 - t : ℝ≥0) := tsub_pos_iff_lt.mpr htlt
          have hcoeff : ((1 - t : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast hpos.ne'
          have hmul : (1 - (t : ℝ≥0∞)) * ⊤ = ⊤ := by
            have hcoe : (↑(1 - t : ℝ≥0) : ℝ≥0∞) = 1 - (t : ℝ≥0∞) := by
              rw [ENNReal.coe_sub]
              simp
            rw [← hcoe]
            exact ENNReal.mul_top hcoeff
          simp [gradientBallIndicator, hA, hB, hmul]
  · by_cases hB : ‖B‖ ≤ R
    · by_cases ht0 : t = 0
      · have hval : (t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B = B := by
          simp [ht0]
        simp [gradientBallIndicator, hA, hB, ht0, hval]
      · have hcoeff : (t : ℝ≥0∞) ≠ 0 := by
          have : 0 < t := pos_iff_ne_zero.mpr ht0
          exact_mod_cast this.ne'
        have hmul : (t : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.mul_top hcoeff
        simp [gradientBallIndicator, hA, hB, hmul]
    · by_cases ht0 : t = 0
      · have hval : (t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B = B := by simp [ht0]
        simp [gradientBallIndicator, hA, hB, ht0, hval]
      · by_cases ht1 : t = 1
        · have hval : (t : ℝ) • A + ((1 - t : ℝ≥0) : ℝ) • B = A := by simp [ht1]
          simp [gradientBallIndicator, hA, hB, ht1, hval]
        · have hta : (t : ℝ≥0∞) ≠ 0 := by
            have : 0 < t := pos_iff_ne_zero.mpr ht0
            exact_mod_cast this.ne'
          have hmul : (t : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.mul_top hta
          simp [gradientBallIndicator, hA, hB, hmul]

theorem lowerSemicontinuous_gradientBallIndicator {R : ℝ} :
    LowerSemicontinuous (gradientBallIndicator (m := m) (N := N) R) := by
  classical
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y = ⊤
  · simp [hy]
  · have hpre : (gradientBallIndicator (m := m) (N := N) R) ⁻¹' Iic y =
        {A | ‖A‖ ≤ R} := by
      ext A
      by_cases hA : ‖A‖ ≤ R <;> simp [gradientBallIndicator, hA, hy]
    rw [hpre]
    exact isClosed_le continuous_norm continuous_const

/-- A bounded-gradient Sobolev perturbation on the centered unit cube admits `Aff0`
approximants with a.e. bounded gradients, converging a.e. to its weak gradient. -/
theorem exists_Aff0_gradient_bounded_cube
    {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R)
    {u : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hu : u ∈ W1p0 (ENNReal.ofReal p) (cube 1 (0 : Sp N)))
    (huBound : ∀ x, ‖u.2 x‖ ≤ R) :
    ∃ ψ : ℕ → Sp N → Tgt m,
      (∀ n, ψ n ∈ (Aff0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m))) ∧
      (∀ n, ∀ᵐ x ∂(volume.restrict (cube 1 (0 : Sp N))),
        ‖fderiv ℝ (ψ n) x‖ ≤ R) ∧
      (∀ᵐ x ∂(volume.restrict (cube 1 (0 : Sp N))),
        Tendsto (fun n => fderiv ℝ (ψ n) x) atTop (𝓝 (u.2 x))) := by
  let Ψ := gradientBallIndicator (m := m) (N := N) R
  have hΨconv : ConvexENN Ψ := convexENN_gradientBallIndicator (le_of_lt hR)
  have hΨlsc : LowerSemicontinuous Ψ := lowerSemicontinuous_gradientBallIndicator
  have h0 : (0 : Mat m N) ∈ interior (Homogenization.dom Ψ) := by
    have hball : Metric.ball (0 : Mat m N) R ⊆ Homogenization.dom Ψ := by
      intro A hA
      rw [Homogenization.dom, Set.mem_setOf_eq]
      simp only [Ψ, gradientBallIndicator]
      have hclosed : ‖A‖ ≤ R := by
        rw [Metric.mem_ball, dist_zero_right] at hA
        exact hA.le
      simp [hclosed]
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)) hball
  have hzero : ∀ᵐ x ∂(volume.restrict (cube 1 (0 : Sp N))), Ψ (u.2 x) = 0 :=
    Filter.Eventually.of_forall fun x => by
      simp [Ψ, gradientBallIndicator, huBound x]
  have heq : (∫⁻ x in cube 1 (0 : Sp N), Ψ (u.2 x)) = 0 := by
    rw [lintegral_congr_ae hzero]
    simp
  have henergy : (∫⁻ x in cube 1 (0 : Sp N), Ψ (u.2 x)) < ⊤ := by
    rw [heq]
    simp
  obtain ⟨ψ, hψ, hgrad, henergyConv⟩ :=
    Homogenization.approxConvexZero_cube hp (by norm_num : (0 : ℝ) < 1) hu
      hΨconv hΨlsc h0 henergy
  have henergyEventually : ∀ᶠ n : ℕ in atTop,
      (∫⁻ x in cube 1 (0 : Sp N), Ψ (fderiv ℝ (ψ n) x)) < ⊤ := by
    have hconv0 := henergyConv
    rw [heq] at hconv0
    exact hconv0.eventually_lt_const (by simp : (0 : ℝ≥0∞) < ⊤)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 henergyEventually
  let ψ' : ℕ → Sp N → Tgt m := fun n => ψ (n + k)
  have hψ' (n : ℕ) : ψ' n ∈ (Aff0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)) := hψ _
  have hgrad' : ∀ᵐ x ∂(volume.restrict (cube 1 (0 : Sp N))),
      Tendsto (fun n => fderiv ℝ (ψ' n) x) atTop (𝓝 (u.2 x)) := by
    filter_upwards [hgrad] with x hx
    have hshift : Tendsto (fun n : ℕ => n + k) atTop atTop :=
      tendsto_atTop_mono' atTop (Filter.Eventually.of_forall fun n => Nat.le_add_right n k)
        tendsto_id
    exact hx.comp hshift
  refine ⟨ψ', hψ', ?_, hgrad'⟩
  · intro n
    have hfinite : (∫⁻ x in cube 1 (0 : Sp N), Ψ (fderiv ℝ (ψ' n) x)) ≠ ⊤ :=
      (hk _ (Nat.le_add_left k n)).ne
    have hmeas : AEMeasurable (fun x : Sp N => Ψ (fderiv ℝ (ψ' n) x))
        (volume.restrict (cube 1 (0 : Sp N))) := by
      exact hΨlsc.measurable.comp_aemeasurable (measurable_fderiv ℝ (ψ' n)).aemeasurable
    have hnull := measure_eq_top_of_setLIntegral_ne_top hmeas hfinite
    have hae : ∀ᵐ x ∂(volume.restrict (cube 1 (0 : Sp N))),
        Ψ (fderiv ℝ (ψ' n) x) ≠ ⊤ := by
      rw [ae_iff]
      have hm : Measurable (fun x : Sp N => Ψ (fderiv ℝ (ψ' n) x)) :=
        hΨlsc.measurable.comp (measurable_fderiv ℝ (ψ' n))
      have hset : MeasurableSet {x : Sp N | Ψ (fderiv ℝ (ψ' n) x) = ⊤} := by
        change MeasurableSet ((fun x : Sp N => Ψ (fderiv ℝ (ψ' n) x)) ⁻¹' {⊤})
        exact measurableSet_preimage hm (measurableSet_singleton ⊤)
      simp only [not_not]
      change (volume.restrict (cube 1 (0 : Sp N)))
        {x | Ψ (fderiv ℝ (ψ' n) x) = ⊤} = 0
      rw [Measure.restrict_apply hset]
      simpa [Set.setOf_and, Set.inter_comm] using hnull
    filter_upwards [hae] with x hx
    by_contra hbound
    have htop : Ψ (fderiv ℝ (ψ' n) x) = ⊤ := by
      simp [Ψ, gradientBallIndicator, Metric.mem_closedBall, dist_zero_right, not_le.mp hbound]
    exact hx htop

/-- The centered-cube construction transports to the open unit cube. For every Lipschitz
zero-boundary test and every constant matrix, its gradients can be approximated a.e. by
`Aff0` gradients in one fixed compact ball. -/
theorem aff0GradientCompactApproximation_proof : Aff0GradientCompactApproximation := by
  intro m N F φ hφ
  obtain ⟨C, hC⟩ := exists_fderiv_bound_of_mem_W1inf0_general hφ
  let c : Sp N := fun _ => (1 / 2 : ℝ)
  let R : ℝ := (C : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hcenter : (fun y : Sp N => y + c) ⁻¹' unitCube N = cube 1 (0 : Sp N) := by
    ext y
    rw [unitCube_eq_cube_one_center]
    simp only [Set.mem_preimage, Homogenization.cube, Set.mem_pi, Set.mem_univ,
      true_implies, mem_Ioo]
    constructor
    · intro hy i
      specialize hy i
      have hc : c i = (1 / 2 : ℝ) := by simp [c]
      simp only [Pi.add_apply, hc] at hy ⊢
      norm_num at hy ⊢
      constructor <;> linarith
    · intro hy i
      specialize hy i
      have hc : c i = (1 / 2 : ℝ) := by simp [c]
      simp only [Pi.add_apply, hc] at hy ⊢
      norm_num at hy ⊢
      constructor <;> linarith
  have hback : (fun y : Sp N => y - c) ⁻¹' cube 1 (0 : Sp N) = unitCube N := by
    ext y
    rw [unitCube_eq_cube_one_center]
    simp only [Set.mem_preimage, Homogenization.cube, Set.mem_pi, Set.mem_univ,
      true_implies, mem_Ioo]
    constructor
    · intro hy i
      specialize hy i
      have hc : c i = (1 / 2 : ℝ) := by simp [c]
      simp only [Pi.sub_apply, hc] at hy ⊢
      norm_num at hy ⊢
      constructor <;> linarith
    · intro hy i
      specialize hy i
      have hc : c i = (1 / 2 : ℝ) := by simp [c]
      simp only [Pi.sub_apply, hc] at hy ⊢
      norm_num at hy ⊢
      constructor <;> linarith
  have hu : (φ, fderiv ℝ φ) ∈ W1p0 (ENNReal.ofReal 1) (unitCube N) :=
    mem_W1p0_of_mem_W1inf0 hφ
  let uC : (Sp N → Tgt m) × (Sp N → Mat m N) :=
    (fun y => φ (y + c), fun y => fderiv ℝ φ (y + c))
  have huC : uC ∈ W1p0 (ENNReal.ofReal 1) (cube 1 (0 : Sp N)) := by
    have h := Homogenization.W1p0.comp_add hu c
    simpa [uC, hcenter] using h
  have huBound : ∀ y, ‖uC.2 y‖ ≤ R := by
    intro y
    dsimp [uC, R]
    exact (hC (y + c)).trans (by linarith)
  obtain ⟨χ, hχ, hχbound, hχgrad⟩ :=
    exists_Aff0_gradient_bounded_cube (p := 1) (by norm_num) hR huC huBound
  let ψ : ℕ → Sp N → Tgt m := fun n y => χ n (y - c)
  let K : Set (Mat m N) := Metric.closedBall F R
  have hU : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center]
    exact isOpen_cube 1 c
  refine ⟨K, isCompact_closedBall F R, ψ, ?_, ?_, ?_⟩
  · intro n
    have h := Homogenization.comp_add_mem_Aff0 (hχ n) (-c)
    have hmem : ψ n ∈ Aff0 ((fun y : Sp N => y - c) ⁻¹' cube 1 (0 : Sp N)) := by
      simpa [ψ, sub_eq_add_neg] using h
    simpa [hback] using hmem
  · intro n
    have hb := hχbound n
    have hb' : ∀ᵐ y ∂(volume.restrict (unitCube N)),
        ‖fderiv ℝ (ψ n) y‖ ≤ R := by
      let P : Sp N → Prop := fun z => ‖fderiv ℝ (χ n) z‖ ≤ R
      have hnull : volume ({z | ¬ P z} ∩ cube 1 (0 : Sp N)) = 0 := by
        have hae := (ae_iff.mp hb)
        rw [Measure.restrict_apply' (isOpen_cube 1 (0 : Sp N)).measurableSet] at hae
        simpa [P, Set.setOf_and] using hae
      have hset : {y | ¬ P (y - c)} ∩ unitCube N =
          (fun y : Sp N => y - c) ⁻¹' ({z | ¬ P z} ∩ cube 1 (0 : Sp N)) := by
        ext y
        have hy : y - c ∈ cube 1 (0 : Sp N) ↔ y ∈ unitCube N := by
          change y ∈ (fun y : Sp N => y - c) ⁻¹' cube 1 (0 : Sp N) ↔ _
          rw [hback]
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
        exact and_congr_right fun _ => hy.symm
      have hnull' : volume ({y | ¬ P (y - c)} ∩ unitCube N) = 0 := by
        rw [hset, show (fun y : Sp N => y - c) = (fun y => y + (-c)) by
          funext y; simp [sub_eq_add_neg]]
        rw [MeasureTheory.measure_preimage_add_right volume (-c)]
        exact hnull
      rw [ae_iff]
      rw [Measure.restrict_apply' hU.measurableSet]
      simpa [P, ψ, fderiv_comp_add_right, sub_eq_add_neg] using hnull'
    filter_upwards [hb'] with y hy
    have hmem : F + fderiv ℝ (ψ n) y ∈ K := by
      change dist (F + fderiv ℝ (ψ n) y) F ≤ R
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hy
    exact hmem
  · have hgrad' : ∀ᵐ y ∂(volume.restrict (unitCube N)),
        Tendsto (fun n => F + fderiv ℝ (ψ n) y) atTop
          (𝓝 (F + fderiv ℝ φ y)) := by
      let P : Sp N → Prop := fun z => Tendsto
        (fun n => F + fderiv ℝ (χ n) z) atTop (𝓝 (F + uC.2 z))
      have hP : ∀ᵐ z ∂(volume.restrict (cube 1 (0 : Sp N))), P z := by
        filter_upwards [hχgrad] with z hz
        exact (tendsto_const_nhds (x := F)).add hz
      have hnull : volume ({z | ¬ P z} ∩ cube 1 (0 : Sp N)) = 0 := by
        have hae := (ae_iff.mp hP)
        rw [Measure.restrict_apply' (isOpen_cube 1 (0 : Sp N)).measurableSet] at hae
        simpa [P, Set.setOf_and] using hae
      have hset : {y | ¬ P (y - c)} ∩ unitCube N =
          (fun y : Sp N => y - c) ⁻¹' ({z | ¬ P z} ∩ cube 1 (0 : Sp N)) := by
        ext y
        have hy : y - c ∈ cube 1 (0 : Sp N) ↔ y ∈ unitCube N := by
          change y ∈ (fun y : Sp N => y - c) ⁻¹' cube 1 (0 : Sp N) ↔ _
          rw [hback]
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
        exact and_congr_right fun _ => hy.symm
      have hnull' : volume ({y | ¬ P (y - c)} ∩ unitCube N) = 0 := by
        rw [hset, show (fun y : Sp N => y - c) = (fun y => y + (-c)) by
          funext y; simp [sub_eq_add_neg]]
        rw [MeasureTheory.measure_preimage_add_right volume (-c)]
        exact hnull
      rw [ae_iff, Measure.restrict_apply' hU.measurableSet]
      simpa [P, ψ, uC, fderiv_comp_add_right, sub_eq_add_neg] using hnull'
    exact hgrad'

/-- The finite-valued quasiconvexification formula follows by combining the compact-gradient
`Aff0` approximation with dominated convergence of the cell energies. -/
theorem quasiconvexificationFormula_proof : quasiconvexificationFormula := by
  apply quasiconvexificationFormula_of_Aff0EnergyDensity
  exact Aff0EnergyDensityOnUnitCube_of_gradient_compact_approximation
    aff0GradientCompactApproximation_proof

end

end BenBelgacemBennequin
