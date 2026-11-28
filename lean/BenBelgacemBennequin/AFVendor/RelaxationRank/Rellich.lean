import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.RelaxationRank.WeakConvTools
import BenBelgacemBennequin.AFVendor.Soboxmeasures.PoincareWirtinger
import Homogenization.DensityHaff
import BenBelgacemBennequin.AFVendor.DacorognaRelax.RelaxW1p

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/













open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace RelaxationRank

open Homogenization

variable {m N : ℕ}


theorem setAverage_tendsto {p : ℝ} (hp : 1 < p) {Ω : Set (Sp N)}
    {s : ℕ → W1p N m (ENNReal.ofReal p) Ω} {u : W1p N m (ENNReal.ofReal p) Ω}
    (h : WeakConv p s u) {Q : Set (Sp N)} (hQm : MeasurableSet Q) (hQΩ : Q ⊆ Ω)
    (hQt : volume Q ≠ ⊤) :
    Tendsto (fun n => ⨍ y in Q, (s n).toFun y) atTop (𝓝 (⨍ y in Q, u.toFun y)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [ENNReal.one_le_ofReal]; linarith
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQt
  have hψ : MemLp (Q.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict Ω) := by
    refine (memLp_indicator_iff_restrict hQm).2 ?_
    rw [Measure.restrict_restrict hQm, inter_eq_left.2 hQΩ]
    exact memLp_const _
  have hint : ∀ v : W1p N m (ENNReal.ofReal p) Ω, Integrable v.toFun (volume.restrict Q) :=
    fun v => (v.memLp.mono_measure (Measure.restrict_mono hQΩ le_rfl)).integrable hp1
  have hcomp : ∀ (v : W1p N m (ENNReal.ofReal p) Ω) (i : Fin m),
      (⨍ y in Q, v.toFun y) i =
        (volume Q).toReal⁻¹ * ∫ x in Ω, v.toFun x i * Q.indicator (fun _ => (1 : ℝ)) x := by
    intro v i
    have hc : (∫ x in Q, v.toFun x) i = ∫ x in Q, v.toFun x i :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).integral_comp_comm
        (hint v)).symm
    rw [setAverage_eq, Pi.smul_apply, smul_eq_mul, Measure.real, hc]
    congr 1
    rw [← integral_indicator hQm]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => ?_).symm.trans ?_
    · simp [indicator_of_notMem (fun h => hx (hQΩ h))]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Q <;> simp [hx]
  refine tendsto_pi_nhds.2 fun i => ?_
  simp_rw [hcomp]
  exact ((h _ hψ).1 i).const_mul _


theorem add_three_rpow_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p) :
    (a + b + c) ^ p ≤ 4 ^ p * (a ^ p + b ^ p + c ^ p) := by
  have hmax : a + b + c ≤ 4 * max (max a b) c := by
    linarith [le_max_left a b, le_max_right a b, le_max_left (max a b) c,
      le_max_right (max a b) c]
  have hM : 0 ≤ max (max a b) c := le_max_of_le_right hc
  calc (a + b + c) ^ p ≤ (4 * max (max a b) c) ^ p :=
        Real.rpow_le_rpow (by positivity) hmax hp
    _ = 4 ^ p * (max (max a b) c) ^ p := Real.mul_rpow (by norm_num) hM
    _ ≤ 4 ^ p * (a ^ p + b ^ p + c ^ p) := by
        gcongr
        have h1 := Real.rpow_nonneg ha p
        have h2 := Real.rpow_nonneg hb p
        have h3 := Real.rpow_nonneg hc p
        rcases le_total (max a b) c with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]
          rcases le_total a b with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith


theorem lintegral_biUnion_finset_le {β α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ a in ⋃ b ∈ F, t b, f a ∂μ ≤ ∑ b ∈ F, ∫⁻ a in t b, f a ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.sum_insert hb, Finset.set_biUnion_insert]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)




theorem cell_estimate {p : ℝ} (hp : 1 ≤ p) {Ω : Set (Sp N)}
    (v w : W1p N m (ENNReal.ofReal p) Ω) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ') (x : Sp N)
    (hV : cube ρ' x ⊆ Ω) :
    ∫⁻ z in cube ρ x, ENNReal.ofReal (‖v.toFun z - w.toFun z‖ ^ p) ≤
      ENNReal.ofReal (4 ^ p) *
        (ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (ρ ^ p) *
            (∫⁻ z in cube ρ x, ENNReal.ofReal (‖v.grad z‖ ^ p)) +
          volume (cube ρ x) * ENNReal.ofReal
            (‖(⨍ y in cube ρ x, v.toFun y) - ⨍ y in cube ρ x, w.toFun y‖ ^ p) +
          ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (ρ ^ p) *
            ∫⁻ z in cube ρ x, ENNReal.ofReal (‖w.grad z‖ ^ p)) := by
  set Q := cube ρ x
  set a := ⨍ y in Q, v.toFun y
  set b := ⨍ y in Q, w.toFun y
  have hp0 : 0 ≤ p := by linarith
  have hQΩ : Q ⊆ Ω := (Soboxmeasures.SubaddCube.cube_subset_cube hρρ'.le x).trans hV
  have hvm : AEMeasurable v.toFun (volume.restrict Q) :=
    (v.memLp.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)).aemeasurable
  -- pointwise splitting
  have hpt : ∀ z, ENNReal.ofReal (‖v.toFun z - w.toFun z‖ ^ p) ≤
      ENNReal.ofReal (4 ^ p) * (ENNReal.ofReal (‖a - v.toFun z‖ ^ p) +
        ENNReal.ofReal (‖a - b‖ ^ p) + ENNReal.ofReal (‖b - w.toFun z‖ ^ p)) := by
    intro z
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ‖v.toFun z - w.toFun z‖ ≤ ‖a - v.toFun z‖ + ‖a - b‖ + ‖b - w.toFun z‖ := by
      calc ‖v.toFun z - w.toFun z‖ = ‖-(a - v.toFun z) + (a - b) + (b - w.toFun z)‖ := by
            congr 1; abel
        _ ≤ ‖-(a - v.toFun z)‖ + ‖a - b‖ + ‖b - w.toFun z‖ := norm_add₃_le
        _ = _ := by rw [norm_neg]
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0).trans
      (add_three_rpow_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hp0)
  have hm1 : AEMeasurable (fun z => ENNReal.ofReal (‖a - v.toFun z‖ ^ p)) (volume.restrict Q) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((aemeasurable_const.sub hvm).norm.pow_const _)
  have hPv := Soboxmeasures.lintegral_norm_average_sub_rpow_le hp v.weak v.memLp v.memLp_grad hρ
    hρρ' x hV
  have hPw := Soboxmeasures.lintegral_norm_average_sub_rpow_le hp w.weak w.memLp w.memLp_grad hρ
    hρρ' x hV
  have hwm : AEMeasurable w.toFun (volume.restrict Q) :=
    (w.memLp.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)).aemeasurable
  have hm3 : AEMeasurable (fun z => ENNReal.ofReal (‖b - w.toFun z‖ ^ p)) (volume.restrict Q) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((aemeasurable_const.sub hwm).norm.pow_const _)
  calc ∫⁻ z in Q, ENNReal.ofReal (‖v.toFun z - w.toFun z‖ ^ p)
      ≤ ∫⁻ z in Q, ENNReal.ofReal (4 ^ p) * (ENNReal.ofReal (‖a - v.toFun z‖ ^ p) +
          ENNReal.ofReal (‖a - b‖ ^ p) + ENNReal.ofReal (‖b - w.toFun z‖ ^ p)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (4 ^ p) * ((∫⁻ z in Q, ENNReal.ofReal (‖a - v.toFun z‖ ^ p)) +
          volume Q * ENNReal.ofReal (‖a - b‖ ^ p) +
          ∫⁻ z in Q, ENNReal.ofReal (‖b - w.toFun z‖ ^ p)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hm3,
          lintegral_add_right' _ aemeasurable_const, setLIntegral_const, mul_comm (volume Q)]
    _ ≤ _ := by
        gcongr
        · exact hPv
        · exact hPw

theorem cube_two_subset_cthickening {s : ℝ} (hs : 0 < s) (z : Fin N → ℤ) {A : Set (Sp N)}
    {a : Sp N} (ha : a ∈ A) (haz : a ∈ closure (gridCell s z)) :
    cube (2 * s) (s • _root_.Homogenization.zcast z) ⊆ cthickening (2 * s) A := by
  intro y hy
  refine mem_cthickening_of_dist_le y a (2 * s) A ha ?_
  have hc : s • _root_.Homogenization.zcast z ∈ closure (gridCell s z) := subset_closure (by
    intro i _; simp only [mem_Ioo]; constructor <;> linarith)
  have h1 : dist (s • _root_.Homogenization.zcast z) a ≤ s := dist_le_of_mem_closure_cube hs hc haz
  have h2 : dist y (s • _root_.Homogenization.zcast z) ≤ s := by
    refine (dist_pi_le_iff hs.le).2 fun i => ?_
    have := hy i (mem_univ i)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [this.1, this.2]
  linarith [dist_triangle y (s • _root_.Homogenization.zcast z) a]



theorem rellich_interior [NeZero N] {p : ℝ} (hp : 1 < p) {Ω : Set (Sp N)}
    {s : ℕ → W1p N m (ENNReal.ofReal p) Ω} {u : W1p N m (ENNReal.ofReal p) Ω}
    (h : WeakConv p s u) {A : Set (Sp N)} (hA : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r)
    (hAr : cthickening r A ⊆ Ω) :
    Tendsto (fun n => ∫⁻ x in A, ENNReal.ofReal (‖(s n).toFun x - u.toFun x‖ ^ p)) atTop
      (𝓝 0) := by
  classical
  have hp0 : 0 < p := by linarith
  -- bounds on the gradients
  obtain ⟨Mf, hMf, hbd⟩ := weakConv_bdd_frob hp h
  obtain ⟨K, hK, hKn⟩ := DacorognaRelax.norm_le_frob (m := m) (N := N)
  set M' := ENNReal.ofReal (K ^ p) * Mf
  have hM'n : ∀ n, ∫⁻ x in Ω, ENNReal.ofReal (‖(s n).grad x‖ ^ p) ≤ M' := by
    intro n
    calc ∫⁻ x in Ω, ENNReal.ofReal (‖(s n).grad x‖ ^ p)
        ≤ ∫⁻ x in Ω, ENNReal.ofReal (K ^ p) *
            ENNReal.ofReal (matrixFrobeniusNorm ((s n).grad x) ^ p) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hK.le
            (DacorognaRelax.frob_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hKn _) hp0.le)
      _ ≤ M' := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (hbd n)
  have hM'T : M' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMf
  set G := ∫⁻ x in Ω, ENNReal.ofReal (‖u.grad x‖ ^ p)
  have hGT : G ≠ ⊤ := by
    have hi := u.memLp_grad.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    exact hi.lintegral_lt_top.ne
  -- choice of the grid size
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  set C0 : ℝ≥0∞ := ENNReal.ofReal (4 ^ p) * ENNReal.ofReal (2 ^ N)
  have hsmall : Tendsto (fun t : ℝ => C0 * (ENNReal.ofReal (t ^ p) * (M' + G))) (𝓝[>] 0)
      (𝓝 (C0 * (ENNReal.ofReal ((0 : ℝ) ^ p) * (M' + G)))) := by
    refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const ?_ (Or.inr
      (ENNReal.add_ne_top.2 ⟨hM'T, hGT⟩))) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top))
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto.mono_left nhdsWithin_le_nhds)
  rw [Real.zero_rpow hp0.ne', ENNReal.ofReal_zero, zero_mul, mul_zero] at hsmall
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨t, htε, ht0, htr⟩ := ((hsmall.eventually (gt_mem_nhds hε2)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by positivity))).exists
  -- the cells meeting `A`
  have hsub : ∀ z, (closure (gridCell t z) ∩ A).Nonempty →
      closure (gridCell t z) ⊆ cthickening r A := by
    rintro z ⟨a, haz, ha⟩ y hy
    exact cthickening_mono (by linarith) A
      (mem_cthickening_of_dist_le y a t A ha (dist_le_of_mem_closure_cube ht0 hy haz))
  have hFfin : {z : Fin N → ℤ | (closure (gridCell t z) ∩ A).Nonempty}.Finite :=
    (finite_gridCells ht0 (hA.cthickening (δ := r))).subset fun z hz => hsub z hz
  set F := hFfin.toFinset
  have hmemF : ∀ z, z ∈ F ↔ (closure (gridCell t z) ∩ A).Nonempty := fun z => by
    simp [F]
  have hbig : ∀ z ∈ F, cube (2 * t) (t • _root_.Homogenization.zcast z) ⊆ Ω := by
    intro z hz
    obtain ⟨a, haz, ha⟩ := (hmemF z).1 hz
    exact ((cube_two_subset_cthickening ht0 z ha haz).trans
      (cthickening_mono (by linarith) A)).trans hAr
  have hcellΩ : ∀ z ∈ F, gridCell t z ⊆ Ω := fun z hz =>
    (Soboxmeasures.SubaddCube.cube_subset_cube (by linarith) _).trans (hbig z hz)
  have hcover : A ⊆ ⋃ z ∈ F, closure (gridCell t z) := by
    intro x hx
    refine mem_iUnion₂.2 ⟨fun i => round (x i / t), (hmemF _).2
      ⟨x, mem_closure_gridCell_round ht0 x, hx⟩, mem_closure_gridCell_round ht0 x⟩
  have hdisj : (F : Set (Fin N → ℤ)).PairwiseDisjoint (gridCell t) :=
    fun z _ z' _ hzz' => gridCell_disjoint ht0 hzz'
  have hcm : ∀ z ∈ F, MeasurableSet (gridCell t z) := fun z _ => (isOpen_cube _ _).measurableSet
  have hsumΩ : ∀ g : Sp N → ℝ≥0∞,
      ∑ z ∈ F, ∫⁻ x in gridCell t z, g x ≤ ∫⁻ x in Ω, g x := by
    intro g
    rw [← lintegral_biUnion_finset hdisj hcm]
    exact lintegral_mono_set (iUnion₂_subset hcellΩ)
  have hclos : ∀ (z : Fin N → ℤ) (g : Sp N → ℝ≥0∞),
      ∫⁻ x in closure (gridCell t z), g x = ∫⁻ x in gridCell t z, g x := by
    intro z g
    refine setLIntegral_congr (ae_eq_set.2 ⟨?_, by simp [sdiff_eq_empty.2 subset_closure]⟩)
    refine measure_mono_null (fun y hy => ?_) (volume_frontier_cube t (t • _root_.Homogenization.zcast z))
    rw [frontier, (isOpen_cube _ _).interior_eq]
    exact hy
  have hvolT : ∀ z : Fin N → ℤ, volume (gridCell t z) ≠ ⊤ := fun z => by
    rw [gridCell, volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- the mean values
  set D : ℕ → ℝ≥0∞ := fun n => ∑ z ∈ F, ENNReal.ofReal (4 ^ p) * volume (gridCell t z) *
    ENNReal.ofReal (‖(⨍ y in gridCell t z, (s n).toFun y) - ⨍ y in gridCell t z, u.toFun y‖ ^ p)
    with hD_def
  have hD : Tendsto D atTop (𝓝 0) := by
    have : (0 : ℝ≥0∞) = ∑ z ∈ F, ENNReal.ofReal (4 ^ p) * volume (gridCell t z) *
        ENNReal.ofReal (‖(⨍ y in gridCell t z, u.toFun y) - ⨍ y in gridCell t z, u.toFun y‖ ^ p) :=
      by simp [Real.zero_rpow hp0.ne']
    rw [this]
    refine tendsto_finsetSum _ fun z hz => ENNReal.Tendsto.const_mul ?_ (Or.inr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvolT z)))
    refine (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuousAt_rpow_const _ p (Or.inr hp0.le)).tendsto.comp ?_)
    exact ((setAverage_tendsto hp h (isOpen_cube _ _).measurableSet (hcellΩ z hz)
      (hvolT z)).sub
      tendsto_const_nhds).norm
  obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_atTop_zero.1 hD) (ε / 2) hε2
  refine ⟨n₀, fun n hn => ?_⟩
  set f : Sp N → ℝ≥0∞ := fun x => ENNReal.ofReal (‖(s n).toFun x - u.toFun x‖ ^ p)
  calc ∫⁻ x in A, f x ≤ ∫⁻ x in ⋃ z ∈ F, closure (gridCell t z), f x := lintegral_mono_set hcover
    _ ≤ ∑ z ∈ F, ∫⁻ x in closure (gridCell t z), f x := lintegral_biUnion_finset_le _ _ _
    _ = ∑ z ∈ F, ∫⁻ x in gridCell t z, f x := Finset.sum_congr rfl fun z _ => hclos z f
    _ ≤ ∑ z ∈ F, ENNReal.ofReal (4 ^ p) *
          (ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (t ^ p) *
              (∫⁻ x in gridCell t z, ENNReal.ofReal (‖(s n).grad x‖ ^ p)) +
            volume (gridCell t z) * ENNReal.ofReal
              (‖(⨍ y in gridCell t z, (s n).toFun y) - ⨍ y in gridCell t z, u.toFun y‖ ^ p) +
            ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (t ^ p) *
              ∫⁻ x in gridCell t z, ENNReal.ofReal (‖u.grad x‖ ^ p)) :=
        Finset.sum_le_sum fun z hz => cell_estimate hp.le (s n) u ht0 (by linarith) _ (hbig z hz)
    _ = C0 * (ENNReal.ofReal (t ^ p) * ((∑ z ∈ F, ∫⁻ x in gridCell t z,
            ENNReal.ofReal (‖(s n).grad x‖ ^ p)) +
          ∑ z ∈ F, ∫⁻ x in gridCell t z, ENNReal.ofReal (‖u.grad x‖ ^ p))) + D n := by
        simp only [hD_def, C0, mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring
    _ ≤ C0 * (ENNReal.ofReal (t ^ p) * (M' + G)) + ε / 2 := by
        gcongr
        · exact (hsumΩ _).trans (hM'n n)
        · exact hsumΩ _
        · exact hn₀ n hn
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

end RelaxationRank


end BenBelgacemBennequin
