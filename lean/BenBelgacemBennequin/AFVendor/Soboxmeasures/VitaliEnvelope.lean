import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.MicroMacro
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.CubeDifferentiation
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Covering.Besicovitch

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/











































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}


noncomputable abbrev toE (x : Sp N) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x



structure OCube (N : ℕ) where
  center : Sp N
  side : ℝ
  side_pos : 0 < side
  basis : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))

namespace OCube


noncomputable def coord (Q : OCube N) (i : Fin N) (y : Sp N) : ℝ :=
  inner ℝ (Q.basis i) (toE y - toE Q.center)


def toSet (Q : OCube N) : Set (Sp N) := {y | ∀ i, |Q.coord i y| < Q.side / 2}


noncomputable def diam (Q : OCube N) : ℝ := Q.side * √N

theorem continuous_coord (Q : OCube N) (i : Fin N) : Continuous (Q.coord i) := by
  unfold coord toE
  fun_prop

theorem isOpen_toSet (Q : OCube N) : IsOpen Q.toSet := by
  have : Q.toSet = ⋂ i, (fun y => |Q.coord i y|) ⁻¹' Iio (Q.side / 2) := by
    ext y; simp [toSet]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (Q.continuous_coord i).abs

theorem measurableSet_toSet (Q : OCube N) : MeasurableSet Q.toSet :=
  Q.isOpen_toSet.measurableSet





end OCube





def Fam (x : Sp N) (Q : OCube N) : Prop := ∀ i, |Q.coord i x| < Q.side / 4

theorem isOpen_setOf_fam (Q : OCube N) : IsOpen {x | Fam x Q} := by
  have : {x | Fam x Q} = ⋂ i, (fun y => |Q.coord i y|) ⁻¹' Iio (Q.side / 4) := by
    ext y; simp [Fam]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (Q.continuous_coord i).abs


def Bal0 (μ : Measure (Sp N)) (O : Set (Sp N)) : Set (OCube N) :=
  {Q | closure Q.toSet ⊆ O ∧ μ (frontier Q.toSet) = 0 ∧ 0 < μ Q.toSet}



def Veta (μ : Measure (Sp N)) (η : ℝ) (O : Set (Sp N)) : Set (Set (OCube N)) :=
  {F | F.Countable ∧ F ⊆ Bal0 μ O ∧ μ (O \ ⋃ Q ∈ F, Q.toSet) = 0 ∧ (∀ Q ∈ F, Q.diam < η) ∧
    F.PairwiseDisjoint fun Q => closure Q.toSet}





noncomputable def Vminus (μ : Measure (Sp N)) (G : OCube N → ℝ) (O : Set (Sp N)) : EReal :=
  ⨆ η > (0 : ℝ), ⨅ F ∈ Veta μ η O, ((∑' Q : F, G Q : ℝ) : EReal)


noncomputable def ratio (μ : Measure (Sp N)) (G : OCube N → ℝ) (Q : OCube N) : ℝ :=
  G Q / (μ Q.toSet).toReal


noncomputable def DlowerRho (μ : Measure (Sp N)) (Ω : Set (Sp N)) (G : OCube N → ℝ) (ρ : ℝ)
    (x : Sp N) : EReal :=
  ⨅ Q ∈ {Q | Q ∈ Bal0 μ Ω ∧ Fam x Q ∧ Q.diam ≤ ρ}, ((ratio μ G Q : ℝ) : EReal)


noncomputable def DupperRho (μ : Measure (Sp N)) (Ω : Set (Sp N)) (G : OCube N → ℝ) (ρ : ℝ)
    (x : Sp N) : EReal :=
  ⨆ Q ∈ {Q | Q ∈ Bal0 μ Ω ∧ Fam x Q ∧ Q.diam ≤ ρ}, ((ratio μ G Q : ℝ) : EReal)



noncomputable def Dlower (μ : Measure (Sp N)) (Ω : Set (Sp N)) (G : OCube N → ℝ) (x : Sp N) :
    EReal :=
  ⨆ k : ℕ, DlowerRho μ Ω G (1 / (k + 1)) x


noncomputable def Dupper (μ : Measure (Sp N)) (Ω : Set (Sp N)) (G : OCube N → ℝ) (x : Sp N) :
    EReal :=
  ⨅ k : ℕ, DupperRho μ Ω G (1 / (k + 1)) x










def CitedMorseVitali (μ : Measure (Sp N)) (Ω : Set (Sp N)) : Prop :=
  (∀ (A : Set (Sp N)) (K : Set (OCube N)), K ⊆ Bal0 μ Ω →
    (∀ x ∈ A, ∀ η > (0 : ℝ), ∃ Q ∈ K, Fam x Q ∧ Q.diam < η) →
    ∃ F ⊆ K, F.Countable ∧ F.PairwiseDisjoint (fun Q => closure Q.toSet) ∧
      μ (A \ ⋃ Q ∈ F, closure Q.toSet) = 0) ∧
  (∀ g : Sp N → ℝ, Integrable g μ → ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ),
    ∀ Q ∈ Bal0 μ Ω, Fam x Q → Q.diam ≤ ρ → |(⨍ y in Q.toSet, g y ∂μ) - g x| ≤ ε)



































theorem norm_le_of_abs_inner_le (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {v : EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i, |inner ℝ (b i) v| ≤ t) :
    ‖v‖ ≤ t * √N := by
  have hsq : ‖v‖ ^ 2 ≤ (t * √N) ^ 2 := by
    rw [← b.sum_sq_inner_right, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i, inner ℝ (b i) v ^ 2 ≤ ∑ _i : Fin N, t ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
      _ = t ^ 2 * N := by simp [mul_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq


theorem norm_le_norm_toE (v : Sp N) : ‖v‖ ≤ ‖toE v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  exact (PiLp.norm_apply_le (toE v) j)



theorem closure_subset_closedBall_of_fam {x : Sp N} {Q : OCube N} (hF : Fam x Q) :
    closure Q.toSet ⊆ closedBall x Q.diam := by
  have hcl : closure Q.toSet ⊆ {y | ∀ i, |Q.coord i y| ≤ Q.side / 2} := by
    refine closure_minimal (fun y hy i => (hy i).le) ?_
    have : {y | ∀ i, |Q.coord i y| ≤ Q.side / 2} =
        ⋂ i, (fun y => |Q.coord i y|) ⁻¹' Iic (Q.side / 2) := by
      ext y; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_Iic.preimage (Q.continuous_coord i).abs
  intro y hy
  have hy' := hcl hy
  rw [mem_closedBall, dist_eq_norm]
  refine (norm_le_norm_toE (y - x)).trans ?_
  refine norm_le_of_abs_inner_le Q.basis (t := Q.side) Q.side_pos.le fun i => ?_
  have he : toE (y - x) = (toE y - toE Q.center) - (toE x - toE Q.center) := by
    simp [toE]
  rw [he, inner_sub_right]
  have h1 := hy' i
  have h2 := hF i
  simp only [OCube.coord] at h1 h2
  have := abs_sub (inner ℝ (Q.basis i) (toE y - toE Q.center))
    (inner ℝ (Q.basis i) (toE x - toE Q.center))
  linarith [Q.side_pos]




theorem dist_centers_le_diam_add_of_closure_intersection {x y : Sp N} {Q R : OCube N}
    (hQ : Fam x Q) (hR : Fam y R)
    (hinter : (closure Q.toSet ∩ closure R.toSet).Nonempty) :
    dist x y ≤ Q.diam + R.diam := by
  obtain ⟨z, hzQ, hzR⟩ := hinter
  have hxz : dist x z ≤ Q.diam := by
    have hz := closure_subset_closedBall_of_fam hQ hzQ
    rwa [mem_closedBall, dist_comm] at hz
  have hzy : dist z y ≤ R.diam := by
    exact mem_closedBall.mp (closure_subset_closedBall_of_fam hR hzR)
  calc
    dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ ≤ Q.diam + R.diam := add_le_add hxz hzy



















theorem closedBall_subset_toSet_of_fam [NeZero N] {x : Sp N} {Q : OCube N}
    (hF : Fam x Q) :
    closedBall x (Q.side / (4 * √(N : ℝ))) ⊆ Q.toSet := by
  intro y hy i
  have hdist : dist y x ≤ Q.side / (4 * √(N : ℝ)) := by
    simpa [mem_closedBall, dist_comm] using hy
  have hcoord : ∀ j : Fin N,
      |inner ℝ ((EuclideanSpace.basisFun (Fin N) ℝ) j) (toE (y - x))| ≤ ‖y - x‖ := by
    intro j
    simpa [EuclideanSpace.inner_single_left, toE] using (norm_le_pi_norm (y - x) j)
  have hnorm : ‖toE (y - x)‖ ≤ ‖y - x‖ * √(N : ℝ) :=
    norm_le_of_abs_inner_le (EuclideanSpace.basisFun (Fin N) ℝ) (norm_nonneg _) hcoord
  have hdistnorm : ‖y - x‖ = dist y x := by simp [dist_eq_norm]
  have hmove : |inner ℝ (Q.basis i) (toE y - toE x)| ≤ Q.side / 4 := by
    calc
      |inner ℝ (Q.basis i) (toE y - toE x)| ≤ ‖toE y - toE x‖ := by
        simpa using (abs_real_inner_le_norm (Q.basis i) (toE y - toE x))
      _ = ‖toE (y - x)‖ := by simp [toE]
      _ ≤ ‖y - x‖ * √(N : ℝ) := hnorm
      _ = dist y x * √(N : ℝ) := by rw [hdistnorm]
      _ ≤ Q.side / (4 * √(N : ℝ)) * √(N : ℝ) := by gcongr
      _ = Q.side / 4 := by
        have hs : √(N : ℝ) ≠ 0 :=
          (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))).ne'
        field_simp
  have hcoordx := hF i
  have hcoorddiff : Q.coord i y = Q.coord i x + inner ℝ (Q.basis i) (toE y - toE x) := by
    unfold OCube.coord
    rw [show toE y - toE Q.center = (toE x - toE Q.center) + (toE y - toE x) by abel]
    rw [inner_add_right]
  rw [hcoorddiff]
  calc
    |Q.coord i x + inner ℝ (Q.basis i) (toE y - toE x)| ≤
        |Q.coord i x| + |inner ℝ (Q.basis i) (toE y - toE x)| := abs_add_le _ _
    _ < Q.side / 4 + Q.side / 4 := add_lt_add_of_lt_of_le hcoordx hmove
    _ = Q.side / 2 := by ring





















































































noncomputable def axisCube (x : Sp N) {r : ℝ} (hr : 0 < r) : OCube N :=
  ⟨x, r, hr, EuclideanSpace.basisFun (Fin N) ℝ⟩

theorem axisCube_coord (x : Sp N) {r : ℝ} (hr : 0 < r) (i : Fin N) (y : Sp N) :
    (axisCube x hr).coord i y = y i - x i := by
  simp [axisCube, OCube.coord, toE, EuclideanSpace.inner_single_left]

theorem axisCube_toSet (x : Sp N) {r : ℝ} (hr : 0 < r) : (axisCube x hr).toSet = cube r x := by
  ext y
  change (∀ i, |(axisCube x hr).coord i y| < r / 2) ↔ y ∈ Set.pi univ _
  rw [Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [axisCube_coord, abs_sub_lt_iff, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem fam_axisCube (x : Sp N) {r : ℝ} (hr : 0 < r) : Fam x (axisCube x hr) := by
  intro i
  rw [axisCube_coord, sub_self, abs_zero]
  change 0 < r / 4
  positivity

theorem axisCube_diam (x : Sp N) {r : ℝ} (hr : 0 < r) : (axisCube x hr).diam = r * √N := rfl





theorem exists_fam_closure_subset_closedBall (x : Sp N) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : OCube N, Fam x Q ∧ closure Q.toSet ⊆ closedBall x ε := by
  let r := ε / (2 * (√(N : ℝ) + 1))
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hdiam : r * √(N : ℝ) ≤ ε := by
    dsimp [r]
    have hs : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    have hden : 0 < 2 * (√(N : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div]
    rw [div_le_iff₀ hden]
    nlinarith
  refine ⟨axisCube x hr, fam_axisCube x hr, ?_⟩
  calc
    closure (axisCube x hr).toSet ⊆ closedBall x (axisCube x hr).diam :=
      closure_subset_closedBall_of_fam (fam_axisCube x hr)
    _ ⊆ closedBall x ε := by
      rw [axisCube_diam]
      exact closedBall_subset_closedBall hdiam








































theorem encard_le_encard_of_isSeparated_of_isCover
    {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0} {A C K : Set X}
    (hC : C ⊆ A) (hsep : Metric.IsSeparated ε C)
    (hcover : Metric.IsCover (ε / 2) A K) :
    C.encard ≤ K.encard := by
  calc
    C.encard ≤ Metric.packingNumber ε A :=
      Metric.IsSeparated.encard_le_packingNumber hC hsep
    _ ≤ Metric.externalCoveringNumber (ε / 2) A := by
      simpa [two_mul] using
        (Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A)
    _ ≤ K.encard := hcover.externalCoveringNumber_le_encard









































































































































































































































































































































































































































































theorem ae_exists_admissible [NeZero N] (μ : Measure (Sp N)) [IsFiniteMeasure μ]
    {Ω : Set (Sp N)} (hΩ : IsOpen Ω) :
    ∀ᵐ x ∂μ, x ∈ Ω → ∀ ρ > (0 : ℝ), ∃ Q ∈ Bal0 μ Ω, Fam x Q ∧ Q.diam ≤ ρ := by
  filter_upwards [μ.support_mem_ae] with x hxs hxΩ ρ hρ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  set m := min δ (ρ / √N) with hm_def
  have hm : 0 < m := lt_min hδ (div_pos hρ hN)
  obtain ⟨r, hr_good, hr⟩ :=
    ((countable_positive_cube_frontier_measure (μ := μ) x).dense_compl ℝ).exists_between hm
  have hr0 : 0 < r := hr.1
  have hfr : μ (frontier (cube r x)) = 0 := by
    by_contra h
    exact hr_good ⟨hr0, pos_iff_ne_zero.2 h⟩
  refine ⟨axisCube x hr0, ⟨?_, ?_, ?_⟩, fam_axisCube x hr0, ?_⟩
  · rw [axisCube_toSet, cube_eq_ball hr0]
    refine (closure_ball_subset_closedBall).trans ((closedBall_subset_ball ?_).trans hball)
    linarith [hr.2, min_le_left δ (ρ / √N)]
  · rw [axisCube_toSet]; exact hfr
  · rw [axisCube_toSet]
    refine (Measure.mem_support_iff_forall x).1 hxs _ ((isOpen_cube r x).mem_nhds ?_)
    rw [cube_eq_ball hr0]
    exact mem_ball_self (by linarith)
  · rw [axisCube_diam]
    have : r ≤ ρ / √N := hr.2.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hN] at this



theorem measurable_DlowerRho (μ : Measure (Sp N)) (Ω : Set (Sp N)) (G : OCube N → ℝ) (ρ : ℝ) :
    Measurable (DlowerRho μ Ω G ρ) := by
  refine measurable_of_Iio fun a => ?_
  have : DlowerRho μ Ω G ρ ⁻¹' Iio a =
      ⋃ Q ∈ {Q : OCube N | Q ∈ Bal0 μ Ω ∧ Q.diam ≤ ρ ∧ ((ratio μ G Q : ℝ) : EReal) < a},
        {x | Fam x Q} := by
    ext x
    simp only [mem_preimage, mem_Iio, DlowerRho, mem_ofPred_eq, mem_iUnion, iInf_lt_iff,
      exists_prop]
    constructor
    · rintro ⟨Q, ⟨hQ, hF, hd⟩, hlt⟩
      exact ⟨Q, ⟨hQ, hd, hlt⟩, hF⟩
    · rintro ⟨Q, ⟨hQ, hd, hlt⟩, hF⟩
      exact ⟨Q, ⟨hQ, hF, hd⟩, hlt⟩
  rw [this]
  exact (isOpen_biUnion fun Q _ => isOpen_setOf_fam Q).measurableSet

theorem measurable_Dlower (μ : Measure (Sp N)) (Ω : Set (Sp N)) (G : OCube N → ℝ) :
    Measurable (Dlower μ Ω G) :=
  Measurable.iSup fun _ => measurable_DlowerRho μ Ω G _



theorem EReal.coe_le_of_forall_pos {a : ℝ} {D : EReal}
    (h : ∀ ε > (0 : ℝ), ((a - ε : ℝ) : EReal) ≤ D) : (a : EReal) ≤ D := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hDr, hra⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hra' : r < a := EReal.coe_lt_coe_iff.1 hra
  have := h (a - r) (by linarith)
  rw [sub_sub_cancel] at this
  exact absurd this (not_le.2 hDr)

theorem EReal.le_coe_of_forall_pos {a : ℝ} {D : EReal}
    (h : ∀ ε > (0 : ℝ), D ≤ ((a + ε : ℝ) : EReal)) : D ≤ (a : EReal) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, har, hrD⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have har' : a < r := EReal.coe_lt_coe_iff.1 har
  have := h (r - a) (by linarith)
  rw [add_sub_cancel] at this
  exact absurd this (not_le.2 hrD)


theorem setAverage_eq_div (μ : Measure (Sp N)) (Q : OCube N) (g : Sp N → ℝ) :
    ⨍ y in Q.toSet, g y ∂μ = (∫ y in Q.toSet, g y ∂μ) / μ.real Q.toSet := by
  rw [setAverage_eq, smul_eq_mul, div_eq_inv_mul]


theorem abs_ratio_le_average {μ α : Measure (Sp N)} [IsFiniteMeasure μ] [IsFiniteMeasure α]
    (hαμ : α ≪ μ) {Ω : Set (Sp N)} {G : OCube N → ℝ} {Q : OCube N} (hQ : Q ∈ Bal0 μ Ω)
    (hG : |G Q| ≤ α.real Q.toSet) :
    |ratio μ G Q| ≤ ⨍ y in Q.toSet, (α.rnDeriv μ y).toReal ∂μ := by
  have hpos : 0 < μ.real Q.toSet :=
    ENNReal.toReal_pos hQ.2.2.ne' (measure_ne_top _ _)
  rw [setAverage_eq_div, Measure.setIntegral_toReal_rnDeriv hαμ, ratio, abs_div,
    ← measureReal_def, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hG hpos.le



theorem ae_Dlower_bounds [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hM : CitedMorseVitali μ Ω) {G : OCube N → ℝ}
    (hG : ∀ Q ∈ Bal0 μ Ω, |G Q| ≤ α.real Q.toSet) :
    ∀ᵐ x ∂μ, x ∈ Ω → ((-(α.rnDeriv μ x).toReal : ℝ) : EReal) ≤ Dlower μ Ω G x ∧
      Dlower μ Ω G x ≤ (((α.rnDeriv μ x).toReal : ℝ) : EReal) := by
  set g : Sp N → ℝ := fun y => (α.rnDeriv μ y).toReal with hg_def
  have hgi : Integrable g μ := Measure.integrable_toReal_rnDeriv
  filter_upwards [hM.2 g hgi, ae_exists_admissible μ hΩ] with x hL hadm hxΩ
  constructor
  · refine EReal.coe_le_of_forall_pos fun ε hε => ?_
    obtain ⟨ρ₀, hρ₀, hρ⟩ := hL ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ₀
    refine le_trans ?_ (le_iSup (fun k : ℕ => DlowerRho μ Ω G (1 / (k + 1)) x) k)
    refine le_iInf₂ fun Q ⟨hQ, hF, hd⟩ => EReal.coe_le_coe_iff.2 ?_
    have h1 := hρ Q hQ hF (hd.trans hk.le)
    have h2 := abs_ratio_le_average hαμ hQ (hG Q hQ)
    have h3 := neg_abs_le (ratio μ G Q)
    rw [abs_le] at h1
    simp only [hg_def] at h1 h2 ⊢
    linarith
  · refine EReal.le_coe_of_forall_pos fun ε hε => ?_
    obtain ⟨ρ₀, hρ₀, hρ⟩ := hL ε hε
    refine iSup_le fun k => ?_
    obtain ⟨Q, hQ, hF, hd⟩ := hadm hxΩ (min (1 / (k + 1)) ρ₀) (lt_min (by positivity) hρ₀)
    refine (iInf₂_le Q ⟨hQ, hF, hd.trans (min_le_left _ _)⟩).trans (EReal.coe_le_coe_iff.2 ?_)
    have h1 := hρ Q hQ hF (hd.trans (min_le_right _ _))
    have h2 := abs_ratio_le_average hαμ hQ (hG Q hQ)
    have h3 := le_abs_self (ratio μ G Q)
    rw [abs_le] at h1
    simp only [hg_def] at h1 h2 ⊢
    linarith

theorem EReal.toReal_bounds {a b : ℝ} {D : EReal} (h1 : (a : EReal) ≤ D) (h2 : D ≤ b) :
    a ≤ D.toReal ∧ D.toReal ≤ b ∧ ((D.toReal : ℝ) : EReal) = D := by
  have hB : D ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) h1
  have hT : D ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top b) h2
  have he : ((D.toReal : ℝ) : EReal) = D := EReal.coe_toReal hT hB
  refine ⟨?_, ?_, he⟩
  · rw [← he] at h1; exact EReal.coe_le_coe_iff.1 h1
  · rw [← he] at h2; exact EReal.coe_le_coe_iff.1 h2


theorem integrableOn_Dlower [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hM : CitedMorseVitali μ Ω) {G : OCube N → ℝ}
    (hG : ∀ Q ∈ Bal0 μ Ω, |G Q| ≤ α.real Q.toSet) :
    IntegrableOn (fun x => (Dlower μ Ω G x).toReal) Ω μ := by
  have hgi : Integrable (fun y => (α.rnDeriv μ y).toReal) μ := Measure.integrable_toReal_rnDeriv
  refine Integrable.mono' hgi.integrableOn
    (measurable_Dlower μ Ω G).ereal_toReal.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (ae_Dlower_bounds hαμ hΩ hM hG),
    ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  obtain ⟨h1, h2, -⟩ := EReal.toReal_bounds (hx hxΩ).1 (hx hxΩ).2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h2⟩






theorem tsum_le_setIntegral {μ α : Measure (Sp N)} [IsFiniteMeasure α] {O : Set (Sp N)}
    (hOm : MeasurableSet O) {F : Set (OCube N)} (hFc : F.Countable)
    (hFd : F.PairwiseDisjoint fun Q => closure Q.toSet) (hFO : ∀ Q ∈ F, Q.toSet ⊆ O)
    (hnull : μ (O \ ⋃ Q ∈ F, Q.toSet) = 0) {G : OCube N → ℝ}
    (hG : ∀ Q ∈ F, |G Q| ≤ α.real Q.toSet) {h : Sp N → ℝ} (hh : IntegrableOn h O μ)
    (hle : ∀ Q ∈ F, G Q ≤ ∫ y in Q.toSet, h y ∂μ) :
    ∑' Q : F, G Q ≤ ∫ y in O, h y ∂μ := by
  have : Countable F := hFc.to_subtype
  have hdisj : Pairwise (Disjoint on fun Q : F => Q.1.toSet) := fun Q Q' hne =>
    (hFd Q.2 Q'.2 (Subtype.coe_injective.ne hne)).mono subset_closure subset_closure
  have hm : ∀ Q : F, MeasurableSet Q.1.toSet := fun Q => Q.1.measurableSet_toSet
  have hU : (⋃ Q : F, Q.1.toSet) = ⋃ Q ∈ F, Q.toSet :=
    (biUnion_eq_iUnion F fun Q _ => Q.toSet).symm
  have hUO : (⋃ Q : F, Q.1.toSet) ⊆ O := iUnion_subset fun Q => hFO Q.1 Q.2
  -- summability of `G` by domination
  have hαs : Summable fun Q : F => α.real Q.1.toSet := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hdisj hm]
    exact measure_ne_top _ _
  have hGs : Summable fun Q : F => G Q.1 :=
    Summable.of_norm_bounded hαs fun Q => by
      rw [Real.norm_eq_abs]; exact hG Q.1 Q.2
  have hsum := hasSum_integral_iUnion hm hdisj (hh.mono_set hUO)
  calc ∑' Q : F, G Q = ∑' Q : F, G Q.1 := rfl
    _ ≤ ∑' Q : F, ∫ y in Q.1.toSet, h y ∂μ :=
        hGs.tsum_le_tsum (fun Q => hle Q.1 Q.2) hsum.summable
    _ = ∫ y in ⋃ Q : F, Q.1.toSet, h y ∂μ := hsum.tsum_eq
    _ = ∫ y in O, h y ∂μ := by
        refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hOm.nullMeasurableSet hUO ?_).symm
        rw [hU]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hy'
        exact absurd hy' hy

theorem Bal0_mono {μ : Measure (Sp N)} {O O' : Set (Sp N)} (h : O ⊆ O') : Bal0 μ O ⊆ Bal0 μ O' :=
  fun _ hQ => ⟨hQ.1.trans h, hQ.2⟩



theorem exists_Veta_tsum_le [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hM : CitedMorseVitali μ Ω) {G : OCube N → ℝ}
    (hG : ∀ Q ∈ Bal0 μ Ω, |G Q| ≤ α.real Q.toSet) {O : Set (Sp N)} (hO : IsOpen O)
    (hOΩ : O ⊆ Ω) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ F ∈ Veta μ η O, ∑' Q : F, G Q ≤ ∫ y in O, ((Dlower μ Ω G y).toReal + δ) ∂μ := by
  set f : Sp N → ℝ := fun y => (Dlower μ Ω G y).toReal with hf_def
  have hfi : IntegrableOn f Ω μ := integrableOn_Dlower hαμ hΩ hM hG
  have hf'i : Integrable (Ω.indicator f) μ := hfi.integrable_indicator hΩ.measurableSet
  -- the good points
  set A : Set (Sp N) := {x | x ∈ O ∧ ((-(α.rnDeriv μ x).toReal : ℝ) : EReal) ≤ Dlower μ Ω G x ∧
      Dlower μ Ω G x ≤ (((α.rnDeriv μ x).toReal : ℝ) : EReal) ∧
      ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ Q ∈ Bal0 μ Ω, Fam x Q → Q.diam ≤ ρ →
        |(⨍ y in Q.toSet, Ω.indicator f y ∂μ) - Ω.indicator f x| ≤ ε} with hA_def
  have hOA : μ (O \ A) = 0 := by
    have hae := (ae_Dlower_bounds hαμ hΩ hM hG).and (hM.2 _ hf'i)
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro x ⟨hxO, hxA⟩ hx
    exact hxA ⟨hxO, (hx.1 (hOΩ hxO)).1, (hx.1 (hOΩ hxO)).2, hx.2⟩
  -- the fine cover
  set K : Set (OCube N) := {Q | Q ∈ Bal0 μ O ∧ Q.diam < η ∧
      G Q ≤ ∫ y in Q.toSet, (f y + δ) ∂μ} with hK_def
  have hKΩ : K ⊆ Bal0 μ Ω := fun Q hQ => Bal0_mono hOΩ hQ.1
  have hfine : ∀ x ∈ A, ∀ η' > (0 : ℝ), ∃ Q ∈ K, Fam x Q ∧ Q.diam < η' := by
    rintro x ⟨hxO, hlo, hup, hL⟩ η' hη'
    obtain ⟨-, -, hdx⟩ := EReal.toReal_bounds hlo hup
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x hxO
    obtain ⟨ρ₁, hρ₁, hρ⟩ := hL (δ / 2) (by positivity)
    set t := min (min η η') (min r ρ₁) with ht_def
    have ht : 0 < t := lt_min (lt_min hη hη') (lt_min hr hρ₁)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
    have hlt : DlowerRho μ Ω G (1 / (k + 1)) x < ((f x + δ / 2 : ℝ) : EReal) := by
      refine lt_of_le_of_lt (le_iSup (fun k : ℕ => DlowerRho μ Ω G (1 / (k + 1)) x) k) ?_
      change Dlower μ Ω G x < _
      rw [← hdx]
      exact EReal.coe_lt_coe_iff.2 (by simp only [hf_def]; linarith)
    simp only [DlowerRho, iInf_lt_iff] at hlt
    obtain ⟨Q, ⟨hQ, hF, hd⟩, hQlt⟩ := hlt
    have hQlt' : ratio μ G Q < f x + δ / 2 := EReal.coe_lt_coe_iff.1 hQlt
    have hdt : Q.diam < t := lt_of_le_of_lt hd hk
    have hpos : 0 < μ.real Q.toSet := ENNReal.toReal_pos hQ.2.2.ne' (measure_ne_top _ _)
    have hQO : closure Q.toSet ⊆ O :=
      (closure_subset_closedBall_of_fam hF).trans ((closedBall_subset_ball
        (lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_left _ _)))).trans hball)
    have hQΩ : Q.toSet ⊆ Ω := (subset_closure.trans hQO).trans hOΩ
    refine ⟨Q, ⟨⟨hQO, hQ.2⟩, lt_of_lt_of_le hdt ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩,
      hF, lt_of_lt_of_le hdt ((min_le_left _ _).trans (min_le_right _ _))⟩
    -- `G(Q) ≤ ∫_Q (f + δ)`
    have hLeb := hρ Q hQ hF (hd.trans (hk.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hind : ∫ y in Q.toSet, Ω.indicator f y ∂μ = ∫ y in Q.toSet, f y ∂μ :=
      setIntegral_congr_fun Q.measurableSet_toSet fun y hy => indicator_of_mem (hQΩ hy) f
    rw [setAverage_eq_div, hind, indicator_of_mem (hOΩ hxO), abs_le] at hLeb
    have hfQ : IntegrableOn f Q.toSet μ := hfi.mono_set hQΩ
    rw [integral_add hfQ (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
      smul_eq_mul]
    have hGQ : G Q = ratio μ G Q * μ.real Q.toSet := by
      rw [ratio, measureReal_def, div_mul_cancel₀ _ (ne_of_gt (by rwa [← measureReal_def]))]
    have h1 : (∫ y in Q.toSet, f y ∂μ) / μ.real Q.toSet * μ.real Q.toSet =
        ∫ y in Q.toSet, f y ∂μ := div_mul_cancel₀ _ hpos.ne'
    rw [hGQ]
    nlinarith [hLeb.1]
  obtain ⟨F, hFK, hFc, hFd, hFnull⟩ := hM.1 A K hKΩ hfine
  have hFO : ∀ Q ∈ F, Q.toSet ⊆ O := fun Q hQ =>
    subset_closure.trans (hFK hQ).1.1
  -- the family belongs to `𝓥^η(O)`
  have hnull : μ (O \ ⋃ Q ∈ F, Q.toSet) = 0 := by
    have hfr : μ (⋃ Q ∈ F, frontier Q.toSet) = 0 :=
      (measure_biUnion_null_iff hFc).2 fun Q hQ => (hFK hQ).1.2.1
    refine measure_mono_null ?_ (measure_union_null (measure_union_null hOA hFnull) hfr)
    intro y ⟨hyO, hyU⟩
    by_cases hyA : y ∈ A
    · by_cases hyc : y ∈ ⋃ Q ∈ F, closure Q.toSet
      · right
        simp only [mem_iUnion] at hyc hyU ⊢
        obtain ⟨Q, hQ, hyQ⟩ := hyc
        refine ⟨Q, hQ, ?_⟩
        rw [frontier, Q.isOpen_toSet.interior_eq]
        exact ⟨hyQ, fun h => hyU ⟨Q, hQ, h⟩⟩
      · exact Or.inl (Or.inr ⟨hyA, hyc⟩)
    · exact Or.inl (Or.inl ⟨hyO, hyA⟩)
  refine ⟨F, ⟨hFc, fun Q hQ => (hFK hQ).1, hnull, fun Q hQ => (hFK hQ).2.1, hFd⟩, ?_⟩
  exact tsum_le_setIntegral hO.measurableSet hFc hFd hFO hnull
    (fun Q hQ => hG Q (hKΩ (hFK hQ))) ((hfi.mono_set hOΩ).add
      (integrableOn_const (measure_ne_top _ _))) fun Q hQ => (hFK hQ).2.2







theorem vitali_envelope_0 [NeZero N] {μ α : Measure (Sp N)} [IsFiniteMeasure μ]
    [IsFiniteMeasure α] (hαμ : α ≪ μ) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    (hM : CitedMorseVitali μ Ω) {G : OCube N → ℝ}
    (hG : ∀ Q ∈ Bal0 μ Ω, |G Q| ≤ α.real Q.toSet) :
    (∀ᵐ x ∂μ.restrict Ω, Dlower μ Ω G x ≠ ⊥ ∧ Dlower μ Ω G x ≠ ⊤) ∧
    IntegrableOn (fun x => (Dlower μ Ω G x).toReal) Ω μ ∧
    ∀ O : Set (Sp N), IsOpen O → O ⊆ Ω →
      Vminus μ G O ≤ ((∫ x in O, (Dlower μ Ω G x).toReal ∂μ : ℝ) : EReal) := by
  refine ⟨?_, integrableOn_Dlower hαμ hΩ hM hG, fun O hO hOΩ => ?_⟩
  · filter_upwards [ae_restrict_of_ae (ae_Dlower_bounds hαμ hΩ hM hG),
      ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hx hxΩ).1,
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hx hxΩ).2⟩
  have hfO : IntegrableOn (fun x => (Dlower μ Ω G x).toReal) O μ :=
    (integrableOn_Dlower hαμ hΩ hM hG).mono_set hOΩ
  refine iSup₂_le fun η hη => EReal.le_coe_of_forall_pos fun ε hε => ?_
  set δ : ℝ := ε / (μ.real O + 1) with hδ_def
  have hO0 : 0 ≤ μ.real O := measureReal_nonneg
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hF, hsum⟩ := exists_Veta_tsum_le hαμ hΩ hM hG hO hOΩ hη hδ
  refine (iInf₂_le F hF).trans (EReal.coe_le_coe_iff.2 (hsum.trans ?_))
  rw [integral_add hfO (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
    smul_eq_mul]
  have : μ.real O * δ ≤ ε := by
    rw [hδ_def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Soboxmeasures


end BenBelgacemBennequin
