import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.LocalLowerBound
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.GammaConvergence

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/


































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}




theorem exists_cells_of_countable {F : Set (OCube N)} (hFc : F.Countable)
    (hFd : F.PairwiseDisjoint fun Q => closure Q.toSet) :
    ∃ C : ℕ → Set (Sp N), (∀ n, C n = ∅ ∨ ∃ Q ∈ F, C n = Q.toSet) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ (⋃ n, C n) = ⋃ Q ∈ F, Q.toSet ∧
      (∀ h : Set (Sp N) → ℝ≥0∞, h ∅ = 0 → ∑' n, h (C n) = ∑' Q : F, h Q.1.toSet) ∧
      (∀ h : Set (Sp N) → ℝ, h ∅ = 0 → ∑' n, h (C n) = ∑' Q : F, h Q.1.toSet) := by
  classical
  have := hFc.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (↥F)
  set C : ℕ → Set (Sp N) := extend e (fun Q : F => Q.1.toSet) (fun _ => ∅) with hC_def
  have hcases : ∀ n, (∃ Q : F, e Q = n ∧ C n = Q.1.toSet) ∨ ((¬ ∃ Q : F, e Q = n) ∧ C n = ∅) := by
    intro n
    by_cases hn : ∃ Q : F, e Q = n
    · obtain ⟨Q, rfl⟩ := hn
      exact Or.inl ⟨Q, rfl, he.extend_apply _ _ Q⟩
    · exact Or.inr ⟨hn, extend_apply' _ _ _ hn⟩
  have hsum : ∀ {β : Type} [AddCommMonoid β] [TopologicalSpace β] (h : Set (Sp N) → β),
      h ∅ = 0 → (fun n => h (C n)) = extend e (fun Q : F => h Q.1.toSet) 0 := by
    intro β _ _ h h0
    funext n
    rcases hcases n with ⟨Q, rfl, hQ⟩ | ⟨hn, hn'⟩
    · rw [hQ, he.extend_apply]
    · rw [hn', h0, extend_apply' _ _ _ hn]; rfl
  refine ⟨C, fun n => ?_, fun i j hij => ?_, ?_, fun h h0 => ?_, fun h h0 => ?_⟩
  · rcases hcases n with ⟨Q, -, hQ⟩ | ⟨-, hn⟩
    · exact Or.inr ⟨Q.1, Q.2, hQ⟩
    · exact Or.inl hn
  · rcases hcases i with ⟨Q, rfl, hQ⟩ | ⟨-, hi⟩
    · rcases hcases j with ⟨Q', rfl, hQ'⟩ | ⟨-, hj⟩
      · rw [hQ, hQ']
        have hne : Q.1 ≠ Q'.1 := fun h => hij (by rw [Subtype.ext h])
        exact (hFd Q.2 Q'.2 hne).mono subset_closure subset_closure
      · rw [hj]; exact disjoint_empty _
    · rw [hi]; exact empty_disjoint _
  · ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      rcases hcases n with ⟨Q, -, hQ⟩ | ⟨-, hn'⟩
      · rw [hQ] at hn; exact ⟨Q.1, Q.2, hn⟩
      · rw [hn'] at hn; exact hn.elim
    · rintro ⟨Q, hQ, hy⟩
      refine ⟨e ⟨Q, hQ⟩, ?_⟩
      rw [hC_def, he.extend_apply]; exact hy
  · change ∑' n, (fun n => h (C n)) n = _
    rw [hsum h h0, tsum_extend_zero he]
  · change ∑' n, (fun n => h (C n)) n = _
    rw [hsum h h0, tsum_extend_zero he]


theorem exists_meps_competitor {p : ℝ≥0∞} {f : Sp N → Mat m N → Rl l → ℝ≥0∞}
    {F : Sp N → Mat m N} {a : Rl l} {A : Set (Sp N)} (hfin : meps p f F a A ≠ ⊤) {w : ℝ≥0∞}
    (hw : 0 < w) : ∃ φ ∈ (W1p0 p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
      ∃ g : Sp N → Rl l, IntegrableOn g A ∧ ∫ x in A, g x = a ∧
        ∫⁻ x in A, f x (F x + φ.2 x) (g x) ≤ meps p f F a A + w := by
  have hlt : meps p f F a A < meps p f F a A + w := ENNReal.lt_add_right hfin hw.ne'
  conv_lhs at hlt => rw [meps]
  obtain ⟨φ, hφ⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hφm, hφ⟩ := iInf_lt_iff.1 hφ
  obtain ⟨g, hg⟩ := iInf_lt_iff.1 hφ
  obtain ⟨hgi, hg⟩ := iInf_lt_iff.1 hg
  obtain ⟨hgs, hg⟩ := iInf_lt_iff.1 hg
  exact ⟨φ, hφm, g, hgi, hgs, hg.le⟩


theorem W1p.exists_add_W1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (u : W1p N m p Ω) {O : Set (Sp N)}
    {φ : (Sp N → Tgt m) × (Sp N → Mat m N)} (hφ : φ ∈ W1p0 p O) :
    ∃ U : W1p N m p Ω, U.toFun = u.toFun + φ.1 ∧ U.grad = u.grad + φ.2 := by
  obtain ⟨-, h1, h2, h3⟩ := hφ
  exact ⟨⟨u.toFun + φ.1, u.grad + φ.2, memLp_add' u.memLp (h1.restrict Ω),
    memLp_add' u.memLp_grad (h2.restrict Ω), HasWeakGrad.add hΩo hΩb u.memLp u.memLp_grad
      (h1.restrict Ω) (h2.restrict Ω) u.weak
      (fun ψ hψ hcs _ v => h3 ψ hψ hcs (subset_univ _) v)⟩, rfl, rfl⟩


theorem meps_le_alphaUNu' {p : ℝ} {Ω : Set (Sp N)} (hΩfin : volume Ω ≠ ⊤)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l), f y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : AEStronglyMeasurable F (volume.restrict Ω))
    (ν : VectorMeasure (Sp N) (Rl l)) {A : Set (Sp N)} (hA : IsOpen A) (hAΩ : A ⊆ Ω) :
    meps (ENNReal.ofReal p) f F (ν A) A ≤ alphaUNu p C Ω F ν A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [VectorMeasure.empty, meps_empty]; exact bot_le
  · exact meps_le_alphaUNu hΩfin hC hgr hF ν hA hne hAΩ







theorem exists_glued_competitor [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (hOne : O.Nonempty)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖v‖)) ≤ f y ξ v ∧
      f y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    (u : W1p N m (ENNReal.ofReal p) Ω) (ν : VectorMeasure (Sp N) (Rl l))
    (Cl : ℕ → Set (Sp N)) (hCo : ∀ n, IsOpen (Cl n)) (hCf : ∀ n, volume (frontier (Cl n)) = 0)
    (hCd : Pairwise fun i j => Disjoint (Cl i) (Cl j)) (hCO : ∀ n, Cl n ⊆ O)
    (hcov : volume (O \ ⋃ n, Cl n) = 0) {R : ℝ} (hCR : ∀ n, ∃ x, Cl n ⊆ cube R x)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ U : W1p N m (ENNReal.ofReal p) Ω, ∃ g : Sp N → Rl l, Integrable g ∧
      (∀ y ∉ ⋃ n, Cl n, g y = 0) ∧ (∀ n, ∫ y in Cl n, g y = ν (Cl n)) ∧
      ∫⁻ y in O, f y (U.grad y) (g y) ≤
        (∑' n, meps (ENNReal.ofReal p) f u.grad (ν (Cl n)) (Cl n)) + ENNReal.ofReal τ ∧
      ∫⁻ y in Ω, ‖U.toFun y - u.toFun y‖ₑ ^ p ≤ m * ENNReal.ofReal R ^ p *
        (2 ^ (p - 1) * ((ENNReal.ofReal c)⁻¹ * (alphaUNu p C Ω u.grad ν O + 1) +
          ∫⁻ y in Ω, ‖u.grad y‖ₑ ^ p)) ∧
      ∫⁻ y, ‖g y‖ₑ ≤ (ENNReal.ofReal c)⁻¹ * (alphaUNu p C Ω u.grad ν O + 1) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have hΩfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hOfin : volume O ≠ ⊤ := measure_ne_top_of_subset hOΩ hΩfin
  have hOpos : volume O ≠ 0 := (hOo.measure_pos volume hOne).ne'
  set α := alphaUNu p C Ω u.grad ν with hα_def
  have hαfin : IsFiniteMeasure α := isFiniteMeasure_alphaUNu hp0 hΩfin u.memLp_grad ν
  set M : ℕ → ℝ≥0∞ := fun n => meps (ENNReal.ofReal p) f u.grad (ν (Cl n)) (Cl n) with hM_def
  set w : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal τ * volume (Cl n) / volume O with hw_def
  have hCm : ∀ n, MeasurableSet (Cl n) := fun n => (hCo n).measurableSet
  have hMα : ∀ n, M n ≤ α (Cl n) := fun n =>
    meps_le_alphaUNu' hΩfin hC (fun y hy ξ v => (hgr y hy ξ v).2) u.memLp_grad.1 ν (hCo n)
      ((hCO n).trans hOΩ)
  -- the competitors on the cells
  have hcomp : ∀ n, ∃ φ ∈ (W1p0 (ENNReal.ofReal p) (Cl n) :
        Set ((Sp N → Tgt m) × (Sp N → Mat m N))), ∃ g : Sp N → Rl l, Integrable g ∧
      (∀ y ∉ Cl n, g y = 0) ∧ ∫ y in Cl n, g y = ν (Cl n) ∧
      ∫⁻ y in Cl n, f y (u.grad y + φ.2 y) (g y) ≤ M n + w n := by
    intro n
    rcases (Cl n).eq_empty_or_nonempty with he | hne
    · refine ⟨(0, 0), by rw [he]; exact zero_mem_W1p0 _ _, 0, integrable_zero _ _ _,
        fun _ _ => rfl, by rw [he, VectorMeasure.empty]; simp, by rw [he]; simp⟩
    · have hfin : M n ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top α _) (hMα n)
      have hw : 0 < w n := by
        refine ENNReal.div_pos (mul_ne_zero ?_ ((hCo n).measure_pos volume hne).ne') hOfin
        simpa using hτ
      obtain ⟨φ, hφ, g, hgi, hgs, hgE⟩ := exists_meps_competitor hfin hw
      refine ⟨φ, hφ, (Cl n).indicator g, hgi.integrable_indicator (hCm n),
        fun y hy => indicator_of_notMem hy _, ?_, ?_⟩
      · rw [setIntegral_indicator (hCm n), inter_self]; exact hgs
      · refine le_trans (le_of_eq (setLIntegral_congr_fun (hCm n) fun y hy => ?_)) hgE
        rw [indicator_of_mem hy]
  choose φ hφ g hgi hg0 hgs hgE using hcomp
  -- the sum of the local energies
  have hsumw : ∑' n, w n ≤ ENNReal.ofReal τ := by
    calc ∑' n, w n = (ENNReal.ofReal τ * (volume O)⁻¹) * ∑' n, volume (Cl n) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [hw_def]; simp only; rw [div_eq_mul_inv]; ring
      _ = (ENNReal.ofReal τ * (volume O)⁻¹) * volume (⋃ n, Cl n) := by
          rw [measure_iUnion hCd hCm]
      _ ≤ (ENNReal.ofReal τ * (volume O)⁻¹) * volume O := by
          gcongr; exact iUnion_subset hCO
      _ = ENNReal.ofReal τ := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hOpos hOfin, mul_one]
  have hsumMw : ∑' n, (M n + w n) ≤ α O + 1 := by
    rw [ENNReal.tsum_add]
    refine add_le_add ?_ ?_
    · calc ∑' n, M n ≤ ∑' n, α (Cl n) := ENNReal.tsum_le_tsum hMα
        _ = α (⋃ n, Cl n) := (measure_iUnion hCd hCm).symm
        _ ≤ α O := measure_mono (iUnion_subset hCO)
    · exact hsumw.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hτ1)
  have hdivc : ∀ x y : ℝ≥0∞, ENNReal.ofReal c * x ≤ y → x ≤ (ENNReal.ofReal c)⁻¹ * y := by
    intro x y h
    have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hc0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  -- coercivity on each cell
  have hcoer : ∀ n, ∫⁻ y in Cl n, (‖u.grad y + (φ n).2 y‖ₑ ^ p + ‖g n y‖ₑ) ≤
      (ENNReal.ofReal c)⁻¹ * (M n + w n) := by
    intro n
    refine hdivc _ _ ((lintegral_const_mul_le _ _).trans ((setLIntegral_mono' (hCm n)
      fun y hy => ?_).trans (hgE n)))
    have hco := (hgr y ((hCO n).trans hOΩ hy) (u.grad y + (φ n).2 y) (g n y)).1
    rwa [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
      (norm_nonneg _), ofReal_norm_rpow hp0.le, ofReal_norm] at hco
  -- the `Lᵖ` bounds of the gradients
  set q : ℝ := p - 1 with hq_def
  have h2T : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  set B : ℝ≥0∞ := 2 ^ (p - 1) * ((ENNReal.ofReal c)⁻¹ * (α O + 1) +
    ∫⁻ y in Ω, ‖u.grad y‖ₑ ^ p) with hB_def
  have hgradu : (∫⁻ y in Ω, ‖u.grad y‖ₑ ^ p) ≠ ⊤ := by
    rw [← lintegral_congr fun y => ofReal_norm_rpow hp0.le (u.grad y),
      lintegral_ofReal_norm_rpow_eq hp0]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le u.memLp_grad.eLpNorm_lt_top.ne
  have hBT : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top h2T (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_
      (ENNReal.add_ne_top.2 ⟨measure_ne_top α _, ENNReal.one_ne_top⟩), hgradu⟩)
    exact ENNReal.inv_ne_top.2 (by simpa using hc)
  have hφgrad : ∀ n, ∫⁻ y, ‖(φ n).2 y‖ₑ ^ p = ∫⁻ y in Cl n, ‖(φ n).2 y‖ₑ ^ p := by
    intro n
    rw [← lintegral_indicator (hCm n)]
    refine lintegral_congr_ae ?_
    filter_upwards [W1p0.ae_grad_eq_zero_off (hCo n) (hCf n) (hφ n)] with y hy
    by_cases hyC : y ∈ Cl n
    · rw [indicator_of_mem hyC]
    · rw [indicator_of_notMem hyC, hy hyC, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp0]
  have hsum2le : ∑' n, ∫⁻ y, ‖(φ n).2 y‖ₑ ^ p ≤ B := by
    have hpt : ∀ n y, ‖(φ n).2 y‖ₑ ^ p ≤
        2 ^ q * (‖u.grad y + (φ n).2 y‖ₑ ^ p + ‖u.grad y‖ₑ ^ p) := by
      intro n y
      have he : ‖(φ n).2 y‖ₑ ≤ ‖u.grad y + (φ n).2 y‖ₑ + ‖u.grad y‖ₑ := by
        calc ‖(φ n).2 y‖ₑ = ‖(u.grad y + (φ n).2 y) - u.grad y‖ₑ := by congr 1; abel
          _ ≤ _ := enorm_sub_le
      exact (ENNReal.rpow_le_rpow he hp0.le).trans
        (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1)
    have hm : ∀ n, AEMeasurable (fun y => ‖u.grad y‖ₑ ^ p) (volume.restrict (Cl n)) :=
      fun n => ((u.memLp_grad.1.mono_measure (Measure.restrict_mono ((hCO n).trans hOΩ)
        le_rfl)).enorm).pow_const p
    calc ∑' n, ∫⁻ y, ‖(φ n).2 y‖ₑ ^ p = ∑' n, ∫⁻ y in Cl n, ‖(φ n).2 y‖ₑ ^ p :=
          tsum_congr hφgrad
      _ ≤ ∑' n, 2 ^ q * ((∫⁻ y in Cl n, ‖u.grad y + (φ n).2 y‖ₑ ^ p) +
            ∫⁻ y in Cl n, ‖u.grad y‖ₑ ^ p) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [← lintegral_add_right' _ (hm n), ← lintegral_const_mul' _ _ h2T]
          exact lintegral_mono fun y => hpt n y
      _ = 2 ^ q * ((∑' n, ∫⁻ y in Cl n, ‖u.grad y + (φ n).2 y‖ₑ ^ p) +
            ∑' n, ∫⁻ y in Cl n, ‖u.grad y‖ₑ ^ p) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ B := by
          rw [hB_def]
          gcongr
          · calc ∑' n, ∫⁻ y in Cl n, ‖u.grad y + (φ n).2 y‖ₑ ^ p
                ≤ ∑' n, (ENNReal.ofReal c)⁻¹ * (M n + w n) := ENNReal.tsum_le_tsum fun n =>
                  (lintegral_mono fun y => le_self_add).trans (hcoer n)
              _ = (ENNReal.ofReal c)⁻¹ * ∑' n, (M n + w n) := ENNReal.tsum_mul_left
              _ ≤ _ := by gcongr
          · rw [← lintegral_iUnion hCm hCd]
            exact lintegral_mono_set (iUnion_subset fun n => (hCO n).trans hOΩ)
  have hsum1le : ∑' n, ∫⁻ y, ‖(φ n).1 y‖ₑ ^ p ≤ m * ENNReal.ofReal R ^ p * B := by
    calc ∑' n, ∫⁻ y, ‖(φ n).1 y‖ₑ ^ p
        ≤ ∑' n, m * ENNReal.ofReal R ^ p * ∫⁻ y, ‖(φ n).2 y‖ₑ ^ p :=
          ENNReal.tsum_le_tsum fun n => by
            obtain ⟨x, hx⟩ := hCR n
            exact poincare_cube_W1p0 hp1 (W1p0.mono hx (hφ n))
      _ = m * ENNReal.ofReal R ^ p * ∑' n, ∫⁻ y, ‖(φ n).2 y‖ₑ ^ p := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr
  have hsum1 : ∑' n, ∫⁻ y, ‖(φ n).1 y‖ₑ ^ p < ⊤ :=
    hsum1le.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)) hBT.lt_top)
  have hsum2 : ∑' n, ∫⁻ y, ‖(φ n).2 y‖ₑ ^ p < ⊤ := hsum2le.trans_lt hBT.lt_top
  -- the glued function
  have hΦ := W1p0.tsum_of_disjoint' hCo hCf hCd hCO hφ hsum1 hsum2
  set Φ : Sp N → Tgt m := fun y => ∑' n, (φ n).1 y with hΦ_def
  set Γ : Sp N → Mat m N := fun y => ∑' n, (Cl n).indicator (φ n).2 y with hΓ_def
  obtain ⟨U, hUf, hUg⟩ := W1p.exists_add_W1p0 hΩo hΩb u hΦ
  have hΦQ : ∀ n, ∀ y ∈ Cl n, Φ y = (φ n).1 y := fun n y hy =>
    tsum_eq_of_disjoint N hCd (fun k => (hφ k).1) hy
  have hΦout : ∀ y ∉ ⋃ n, Cl n, Φ y = 0 := fun y hy =>
    tsum_eq_zero_of_notMem (fun k => (hφ k).1) hy
  have hΓQ : ∀ n, ∀ y ∈ Cl n, Γ y = (φ n).2 y := fun n y hy => by
    change ∑' k, (Cl k).indicator (φ k).2 y = _
    rw [tsum_eq_of_disjoint N hCd (fun k y hy => indicator_of_notMem hy _) hy, indicator_of_mem hy]
  -- the density
  set gt : Sp N → Rl l := fun y => ∑' n, g n y with hgt_def
  have hgtQ : ∀ n, ∀ y ∈ Cl n, gt y = g n y := fun n y hy => tsum_eq_of_disjoint N hCd hg0 hy
  have hgtout : ∀ y ∉ ⋃ n, Cl n, gt y = 0 := fun y hy => tsum_eq_zero_of_notMem hg0 hy
  have hgtm : AEStronglyMeasurable gt volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun n y => ∑ i ∈ Finset.range n, g i y)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hgi i).1)
      (ae_of_all _ fun y => (hasSum_of_disjoint hCd hg0 y).tendsto_sum_nat)
  have hgtl : ∫⁻ y, ‖gt y‖ₑ = ∑' n, ∫⁻ y in Cl n, ‖g n y‖ₑ := by
    have hpt : ∀ y, ‖gt y‖ₑ = ∑' n, (Cl n).indicator (fun y => ‖g n y‖ₑ) y := by
      intro y
      by_cases hy : ∃ i, y ∈ Cl i
      · obtain ⟨i, hi⟩ := hy
        rw [hgtQ i y hi, tsum_eq_single i fun j hj =>
          indicator_of_notMem (fun h' => (hCd hj).le_bot ⟨h', hi⟩) _, indicator_of_mem hi]
      · have hy' : y ∉ ⋃ i, Cl i := fun h' => hy (mem_iUnion.1 h')
        rw [hgtout y hy', enorm_zero]
        symm
        exact ENNReal.tsum_eq_zero.2 fun i => indicator_of_notMem (fun h' => hy ⟨i, h'⟩) _
    rw [lintegral_congr hpt, lintegral_tsum fun n => (hgi n).1.enorm.indicator (hCm n)]
    exact tsum_congr fun n => lintegral_indicator (hCm n) _
  have hgtle : ∫⁻ y, ‖gt y‖ₑ ≤ (ENNReal.ofReal c)⁻¹ * (α O + 1) := by
    rw [hgtl]
    calc ∑' n, ∫⁻ y in Cl n, ‖g n y‖ₑ ≤ ∑' n, (ENNReal.ofReal c)⁻¹ * (M n + w n) :=
          ENNReal.tsum_le_tsum fun n => (lintegral_mono fun y => le_add_self).trans (hcoer n)
      _ = (ENNReal.ofReal c)⁻¹ * ∑' n, (M n + w n) := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr
  have hcT : (ENNReal.ofReal c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using hc)
  have hgtint : Integrable gt := ⟨hgtm, hgtle.trans_lt (ENNReal.mul_lt_top hcT.lt_top
    (ENNReal.add_lt_top.2 ⟨measure_lt_top α _, ENNReal.one_lt_top⟩))⟩
  refine ⟨U, gt, hgtint, hgtout, fun n => ?_, ?_, ?_, hgtle⟩
  · rw [setIntegral_congr_fun (hCm n) fun y hy => hgtQ n y hy]; exact hgs n
  · -- the energy
    have hUO : ∀ n, ∫⁻ y in Cl n, f y (U.grad y) (gt y) ≤ M n + w n := fun n =>
      le_trans (le_of_eq (setLIntegral_congr_fun (hCm n) fun y hy => by
        rw [hUg, Pi.add_apply]
        change f y (u.grad y + Γ y) (gt y) = _
        rw [hΓQ n y hy, hgtQ n y hy])) (hgE n)
    calc ∫⁻ y in O, f y (U.grad y) (gt y)
        ≤ ∫⁻ y in (⋃ n, Cl n) ∪ (O \ ⋃ n, Cl n), f y (U.grad y) (gt y) :=
          lintegral_mono_set fun y hy => by
            by_cases h : y ∈ ⋃ n, Cl n
            · exact Or.inl h
            · exact Or.inr ⟨hy, h⟩
      _ ≤ (∫⁻ y in ⋃ n, Cl n, f y (U.grad y) (gt y)) +
            ∫⁻ y in O \ ⋃ n, Cl n, f y (U.grad y) (gt y) := lintegral_union_le _ _ _
      _ = ∑' n, ∫⁻ y in Cl n, f y (U.grad y) (gt y) := by
          rw [lintegral_iUnion hCm hCd, setLIntegral_measure_zero _ _ hcov, add_zero]
      _ ≤ ∑' n, (M n + w n) := ENNReal.tsum_le_tsum hUO
      _ = (∑' n, M n) + ∑' n, w n := ENNReal.tsum_add
      _ ≤ _ := by gcongr
  · -- the `Lᵖ` distance
    calc ∫⁻ y in Ω, ‖U.toFun y - u.toFun y‖ₑ ^ p ≤ ∫⁻ y, ‖Φ y‖ₑ ^ p := by
          refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr fun y => ?_))
          rw [hUf, Pi.add_apply, add_sub_cancel_left]
      _ ≤ ∑' n, ∫⁻ y, ‖(φ n).1 y‖ₑ ^ p :=
          lintegral_enorm_rpow_le_tsum hCo hCd (h := fun n => (φ n).1)
            (fun n => (hφ n).2.1.1) hΦQ hΦout
      _ ≤ _ := hsum1le


theorem ENNReal.limsup_finset_sum_le {ι κ : Type*} {F : Filter ι} (s : Finset κ)
    (u : κ → ι → ℝ≥0∞) : limsup (fun i => ∑ k ∈ s, u k i) F ≤ ∑ k ∈ s, limsup (u k) F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (ENNReal.limsup_add_le' (u k) fun i => ∑ k ∈ s, u k i).trans (add_le_add le_rfl ih)





theorem limsup_tsum_meps_le {p : ℝ} (hp : 0 < p) {Ω : Set (Sp N)} (hΩfin : volume Ω ≠ ⊤)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ ε > 0, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : MemLp F (ENNReal.ofReal p) (volume.restrict Ω))
    (ν : VectorMeasure (Sp N) (Rl l)) (Cl : ℕ → Set (Sp N)) (hCo : ∀ n, IsOpen (Cl n))
    (hCd : Pairwise fun i j => Disjoint (Cl i) (Cl j)) (hCΩ : ∀ n, Cl n ⊆ Ω) {δ : ℝ}
    (hδ : 0 < δ) :
    limsup (fun ε => ∑' n, meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n)) (𝓝[>] 0) ≤
      ENNReal.ofReal δ + ∑' n, mplus (ENNReal.ofReal p) fε F ν (Cl n) := by
  set α := alphaUNu p C Ω F ν with hα_def
  have hαfin : IsFiniteMeasure α := isFiniteMeasure_alphaUNu hp hΩfin hF ν
  have hsumα : ∑' n, α (Cl n) ≠ ⊤ := by
    rw [← measure_iUnion hCd fun n => (hCo n).measurableSet]; exact measure_ne_top _ _
  obtain ⟨K, hK⟩ := ((ENNReal.tendsto_sum_nat_add _ hsumα).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal δ by simpa using hδ))).exists
  have hstep : ∀ ε > 0, ∑' n, meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n) ≤
      ∑ n ∈ Finset.range K, meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n) +
        ENNReal.ofReal δ := by
    intro ε hε
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := fun n =>
      meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n)) (k := K)]
    gcongr
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) hK.le
    exact meps_le_alphaUNu' hΩfin hC (hgr ε hε) hF.1 ν (hCo _) (hCΩ _)
  calc limsup (fun ε => ∑' n, meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n)) (𝓝[>] 0)
      ≤ limsup (fun ε => ∑ n ∈ Finset.range K,
          meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n) + ENNReal.ofReal δ) (𝓝[>] 0) :=
        limsup_le_limsup (eventually_nhdsWithin_of_forall (s := Ioi 0) hstep)
    _ ≤ limsup (fun ε => ∑ n ∈ Finset.range K,
          meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n)) (𝓝[>] 0) + ENNReal.ofReal δ := by
        rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    _ ≤ (∑ n ∈ Finset.range K, mplus (ENNReal.ofReal p) fε F ν (Cl n)) + ENNReal.ofReal δ := by
        gcongr
        exact ENNReal.limsup_finset_sum_le _ fun n ε =>
          meps (ENNReal.ofReal p) (fε ε) F (ν (Cl n)) (Cl n)
    _ ≤ _ := by rw [add_comm]; gcongr; exact ENNReal.sum_le_tsum _




theorem cells_of_Veta [NeZero N] {Ω O : Set (Sp N)} (hOΩ : O ⊆ Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) {η : ℝ} {F : Set (OCube N)}
    (hF : F ∈ Veta ((muOf νs).restrict Ω) η O) :
    ∃ C : ℕ → Set (Sp N), (∀ n, IsOpen (C n)) ∧ (∀ n, volume (frontier (C n)) = 0) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ (∀ n, C n ⊆ O) ∧
      volume (O \ ⋃ n, C n) = 0 ∧ ν.variation (O \ ⋃ n, C n) = 0 ∧
      (∀ n, ∃ x, C n ⊆ cube (4 * η) x) ∧ (∀ n, Metric.ediam (C n) ≤ ENNReal.ofReal (2 * η)) ∧
      ∀ h : Set (Sp N) → ℝ, h ∅ = 0 → ∑' n, h (C n) = ∑' Q : F, h Q.1.toSet := by
  obtain ⟨hFc, hFB, hcov, hdiam, hdisj⟩ := hF
  obtain ⟨C, hC, hCd, hCU, -, hCsum⟩ := exists_cells_of_countable hFc hdisj
  have hle : ∀ s ⊆ Ω, volume s ≤ (muOf νs).restrict Ω s ∧ ν.variation s ≤ ⊤ := fun s hs =>
    ⟨by rw [Measure.restrict_eq_self _ hs, muOf, Measure.add_apply]; exact le_self_add, le_top⟩
  have hnull : (muOf νs).restrict Ω (O \ ⋃ n, C n) = 0 := by rw [hCU]; exact hcov
  have hnull' : muOf νs (O \ ⋃ n, C n) = 0 := by
    rwa [Measure.restrict_eq_self _ (sdiff_subset.trans hOΩ)] at hnull
  have hdiam_pos : ∀ Q : OCube N, 0 < Q.diam := fun Q =>
    mul_pos Q.side_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)))
  refine ⟨C, fun n => ?_, fun n => ?_, hCd, fun n => ?_, ?_, ?_, fun n => ?_, fun n => ?_, hCsum⟩
  · rcases hC n with h | ⟨Q, -, h⟩ <;> rw [h]
    · exact isOpen_empty
    · exact Q.isOpen_toSet
  · rcases hC n with h | ⟨Q, hQ, h⟩ <;> rw [h]
    · simp
    · obtain ⟨hcl, hfr, -⟩ := hFB hQ
      have hsub : frontier Q.toSet ⊆ Ω :=
        (frontier_subset_closure).trans (hcl.trans hOΩ)
      exact le_antisymm ((hle _ hsub).1.trans hfr.le) bot_le
  · rcases hC n with h | ⟨Q, hQ, h⟩ <;> rw [h]
    · exact empty_subset _
    · exact subset_closure.trans (hFB hQ).1
  · exact le_antisymm ((hle _ (sdiff_subset.trans hOΩ)).1.trans hnull.le) bot_le
  · exact variation_absolutelyContinuous_muOf hdec hnull'
  · rcases hC n with h | ⟨Q, hQ, h⟩
    · exact ⟨0, by rw [h]; exact empty_subset _⟩
    · refine ⟨Q.center, ?_⟩
      rw [h]
      have h1 := subset_closure.trans (closure_subset_closedBall_of_fam (fam_center Q))
      have hd := hdiam_pos Q
      refine h1.trans (Subset.trans ?_ (SubaddCube.cube_subset_cube
        (show 4 * Q.diam ≤ 4 * η by linarith [hdiam Q hQ]) Q.center))
      rw [cube_eq_ball (by positivity)]
      exact closedBall_subset_ball (by linarith)
  · rcases hC n with h | ⟨Q, hQ, h⟩
    · rw [h]; simp
    · rw [h]
      have h1 := subset_closure.trans (closure_subset_closedBall_of_fam (fam_center Q))
      have hd := hdiam_pos Q
      refine ediam_le_iff.mpr fun x hx y hy => ?_
      have hx' := h1 hx
      have hy' := h1 hy
      rw [mem_closedBall] at hx' hy'
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      calc dist x y ≤ dist x Q.center + dist y Q.center := dist_triangle_right _ _ _
        _ ≤ 2 * η := by linarith [hdiam Q hQ]





theorem iplus_le_of_vminus_le [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω fε) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (hOne : O.Nonempty) (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) {V : ℝ}
    (hV : Vminus ((muOf νs).restrict Ω) (fun Q => mplusReal p fε u.grad ν Q.toSet) O ≤
      (V : EReal)) :
    Iplus fε u ν O ≤ ENNReal.ofReal V := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have hΩfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  obtain ⟨-, c, C, hc, hC, hgr⟩ := hgrowth
  have hgr' : ∀ ε > 0, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)) :=
    fun ε hε y hy ξ v => (hgr ε hε y hy ξ v).2
  set μ := (muOf νs).restrict Ω with hμ_def
  set G : OCube N → ℝ := fun Q => mplusReal p fε u.grad ν Q.toSet with hG_def
  set α := alphaUNu p C Ω u.grad ν with hα_def
  have hαfin : IsFiniteMeasure α := isFiniteMeasure_alphaUNu hp0 hΩfin u.memLp_grad ν
  set δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδk_def
  have hδk : ∀ k, 0 < δk k := fun k => by simp only [hδk_def]; positivity
  -- near-optimal Vitali families and their cells
  have hfam : ∀ k : ℕ, ∃ Cl : ℕ → Set (Sp N), (∀ n, IsOpen (Cl n)) ∧
      (∀ n, volume (frontier (Cl n)) = 0) ∧ (Pairwise fun i j => Disjoint (Cl i) (Cl j)) ∧
      (∀ n, Cl n ⊆ O) ∧ volume (O \ ⋃ n, Cl n) = 0 ∧ ν.variation (O \ ⋃ n, Cl n) = 0 ∧
      (∀ n, ∃ x, Cl n ⊆ cube (4 * δk k) x) ∧
      (∀ n, Metric.ediam (Cl n) ≤ ENNReal.ofReal (2 * δk k)) ∧
      (∑' n, mplus (ENNReal.ofReal p) fε u.grad ν (Cl n)) ≤ ENNReal.ofReal (V + δk k) ∧
      0 < V + δk k := by
    intro k
    have hlt : (⨅ F ∈ Veta μ (δk k) O, ((∑' Q : F, G Q : ℝ) : EReal)) <
        ((V + δk k : ℝ) : EReal) := by
      refine lt_of_le_of_lt ((le_iSup₂ (f := fun η (_ : η > (0 : ℝ)) =>
        ⨅ F ∈ Veta μ η O, ((∑' Q : F, G Q : ℝ) : EReal)) (δk k) (hδk k)).trans hV) ?_
      exact EReal.coe_lt_coe_iff.2 (by linarith [hδk k])
    obtain ⟨F, hF⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hFV, hFlt⟩ := iInf_lt_iff.1 hF
    rw [EReal.coe_lt_coe_iff] at hFlt
    obtain ⟨Cl, hCo, hCf, hCd, hCO, hcov, hcovν, hCR, hCdiam, hCsum⟩ := cells_of_Veta hOΩ hdec hFV
    have hmα : ∀ n, mplus (ENNReal.ofReal p) fε u.grad ν (Cl n) ≤ α (Cl n) := fun n =>
      mplus_le_alpha hΩfin hC.le hgr' u.memLp_grad.1 ν (hCo n) ((hCO n).trans hOΩ)
    have hmT : ∀ n, mplus (ENNReal.ofReal p) fε u.grad ν (Cl n) ≠ ⊤ := fun n =>
      ne_top_of_le_ne_top (measure_ne_top α _) (hmα n)
    have hsumT : (∑' n, mplus (ENNReal.ofReal p) fε u.grad ν (Cl n)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (measure_ne_top α (⋃ n, Cl n)) ?_
      rw [measure_iUnion hCd fun n => (hCo n).measurableSet]
      exact ENNReal.tsum_le_tsum hmα
    have hreal : ∑' n, mplusReal p fε u.grad ν (Cl n) = ∑' Q : F, G Q :=
      hCsum (fun A => mplusReal p fε u.grad ν A) (mplusReal_empty p fε u.grad ν)
    have hnn : 0 ≤ ∑' Q : F, G Q := tsum_nonneg fun Q => ENNReal.toReal_nonneg
    refine ⟨Cl, hCo, hCf, hCd, hCO, hcov, hcovν, hCR, hCdiam, ?_, by linarith⟩
    rw [← ENNReal.ofReal_toReal hsumT, ENNReal.tsum_toReal_eq hmT]
    refine ENNReal.ofReal_le_ofReal ?_
    change ∑' n, mplusReal p fε u.grad ν (Cl n) ≤ _
    rw [hreal]; exact hFlt.le
  choose Cl hCo hCf hCd hCO hcov hcovν hCR hCdiam hsumle hVpos using hfam
  -- the glued competitors, for every `k` and `ε > 0`
  set B : ℝ≥0∞ := 2 ^ (p - 1) * ((ENNReal.ofReal c)⁻¹ * (α O + 1) +
    ∫⁻ y in Ω, ‖u.grad y‖ₑ ^ p) with hB_def
  set Mb : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ * (α O + 1) with hMb_def
  have hcompet : ∀ (k : ℕ) (ε : ℝ), ∃ U : W1p N m (ENNReal.ofReal p) Ω, ∃ gt : Sp N → Rl l,
      0 < ε → Integrable gt ∧ (∀ y ∉ ⋃ n, Cl k n, gt y = 0) ∧
        (∀ n, ∫ y in Cl k n, gt y = ν (Cl k n)) ∧
        ∫⁻ y in O, fε ε y (U.grad y) (gt y) ≤
          (∑' n, meps (ENNReal.ofReal p) (fε ε) u.grad (ν (Cl k n)) (Cl k n)) +
            ENNReal.ofReal (min ε 1) ∧
        ∫⁻ y in Ω, ‖U.toFun y - u.toFun y‖ₑ ^ p ≤ m * ENNReal.ofReal (4 * δk k) ^ p * B ∧
        ∫⁻ y, ‖gt y‖ₑ ≤ Mb := by
    intro k ε
    by_cases hε : 0 < ε
    · obtain ⟨U, gt, h1, h2, h3, h4, h5, h6⟩ := exists_glued_competitor hΩo hΩb hOo hOΩ hOne hc
        hC.le (hgr ε hε) u ν (Cl k) (hCo k) (hCf k) (hCd k) (hCO k) (hcov k) (hCR k)
        (lt_min hε one_pos) (min_le_right ε 1)
      exact ⟨U, gt, fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨u, 0, fun h => absurd h hε⟩
  choose U gt hUg using hcompet
  -- the energies
  set a : ℕ → ℝ → ℝ≥0∞ := fun k ε => ∫⁻ y in O, fε ε y ((U k ε).grad y) (gt k ε y) with ha_def
  have hmin : Tendsto (fun ε : ℝ => ENNReal.ofReal (min ε 1)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => min ε 1) (𝓝[>] 0) (𝓝 (min 0 1)) :=
      ((continuous_id.min continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h
  have hlim : ∀ k, limsup (a k) (𝓝[>] 0) < ENNReal.ofReal (V + 3 * δk k) := by
    intro k
    have h1 := limsup_tsum_meps_le hp0 hΩfin hC.le hgr' u.memLp_grad ν (Cl k) (hCo k) (hCd k)
      (fun n => (hCO k n).trans hOΩ) (hδk k)
    calc limsup (a k) (𝓝[>] 0)
        ≤ limsup (fun ε => (∑' n, meps (ENNReal.ofReal p) (fε ε) u.grad (ν (Cl k n)) (Cl k n)) +
            ENNReal.ofReal (min ε 1)) (𝓝[>] 0) :=
          limsup_le_limsup (eventually_nhdsWithin_of_forall (s := Ioi 0) fun ε hε =>
            ((hUg k ε hε).2.2.2.1))
      _ ≤ limsup (fun ε => ∑' n, meps (ENNReal.ofReal p) (fε ε) u.grad (ν (Cl k n)) (Cl k n))
            (𝓝[>] 0) + limsup (fun ε : ℝ => ENNReal.ofReal (min ε 1)) (𝓝[>] 0) :=
          ENNReal.limsup_add_le' _ _
      _ ≤ (ENNReal.ofReal (δk k) + ENNReal.ofReal (V + δk k)) + 0 := by
          rw [hmin.limsup_eq]
          gcongr
          exact h1.trans (by gcongr; exact hsumle k)
      _ = ENNReal.ofReal (V + 2 * δk k) := by
          rw [add_zero, ← ENNReal.ofReal_add (hδk k).le (hVpos k).le]; ring_nf
      _ < ENNReal.ofReal (V + 3 * δk k) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith [hVpos k, hδk k])).2
            (by linarith [hδk k])
  have hev : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), a k ε ≤ ENNReal.ofReal (V + 3 * δk k) := fun k =>
    (eventually_lt_of_limsup_lt (hlim k)).mono fun _ h => h.le
  obtain ⟨κ, hκ, hκev⟩ := exists_diagonal_nhdsGT
    (fun k ε => a k ε ≤ ENNReal.ofReal (V + 3 * δk k)) hev
  have hδκ : Tendsto (fun ε => δk (κ ε)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hκ
  -- the family
  set Uf : ℝ → W1p N m (ENNReal.ofReal p) Ω := fun ε => U (κ ε) ε with hUf_def
  set Λf : ℝ → VectorMeasure (Sp N) (Rl l) := fun ε => volume.withDensityᵥ (gt (κ ε) ε)
    with hΛf_def
  have hdens : ∀ ε > 0, HasDensity (Λf ε) (gt (κ ε) ε) := fun ε hε =>
    ⟨(hUg _ ε hε).1, fun s hs => withDensityᵥ_apply (hUg _ ε hε).1 hs⟩
  have hout : ∀ k, ∀ y ∉ O, y ∉ ⋃ n, Cl k n := fun k y hy h => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact hy (hCO k n hn)
  -- (i) the measures are supported in `Ω`
  have hsupp : ∀ ε > 0, SupportedIn (Λf ε) Ω := by
    intro ε hε s hs
    rw [(hdens ε hε).2 _ (hs.diff hΩo.measurableSet)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
      (hUg _ ε hε).2.1 y (hout _ y fun h => hy.2 (hOΩ h))
  -- (ii) `U_ε → u` in `Lᵖ(Ω)`
  have hLp : LpTendsto Uf u := by
    have hb : Tendsto (fun ε => (m : ℝ≥0∞) * ENNReal.ofReal (4 * δk (κ ε)) ^ p * B) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 : Tendsto (fun ε => ENNReal.ofReal (4 * δk (κ ε))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal (hδκ.const_mul 4)
      have h2 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h1
      rw [ENNReal.zero_rpow_of_pos hp0] at h2
      have hBT : B ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
          (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simpa using hc))
            (ENNReal.add_ne_top.2 ⟨measure_ne_top α _, ENNReal.one_ne_top⟩), ?_⟩)
        rw [← lintegral_congr fun y => ofReal_norm_rpow hp0.le (u.grad y),
          lintegral_ofReal_norm_rpow_eq hp0]
        exact ENNReal.rpow_ne_top_of_nonneg hp0.le u.memLp_grad.eLpNorm_lt_top.ne
      have h3 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h2
        (Or.inr (ENNReal.natCast_ne_top m))) (Or.inr hBT)
      simpa using h3
    have hX : Tendsto (fun ε => ∫⁻ y in Ω, ‖(Uf ε).toFun y - u.toFun y‖ₑ ^ p) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
        (Eventually.of_forall fun _ => bot_le)
        (eventually_nhdsWithin_of_forall fun ε hε => (hUg _ ε hε).2.2.2.2.1)
    have h := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hX
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h
    refine h.congr fun ε => ?_
    simp only [Function.comp_apply]
    rw [← lintegral_congr fun y => ofReal_norm_rpow hp0.le ((Uf ε).toFun y - u.toFun y),
      lintegral_ofReal_norm_rpow_eq hp0, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
    rfl
  -- (iii) `ν_ε ⇀* ν` in `𝓜(O;ℝˡ)` (Lemma 7.6, along sequences)
  have hweak : WeakStarTendsto O Λf ν := by
    intro φ hφ
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hx.eventually self_mem_nhdsWithin)
    rw [← tendsto_add_atTop_iff_nat N0]
    set y : ℕ → ℝ := fun n => x (n + N0) with hy_def
    have hy : Tendsto y atTop (𝓝[>] 0) := hx.comp (tendsto_add_atTop_nat N0)
    have hypos : ∀ n, 0 < y n := fun n => hN0 _ (Nat.le_add_left _ _)
    have hδ : Tendsto (fun n => 2 * δk (κ (y n))) atTop (𝓝 0) := by
      simpa using (hδκ.comp hy).const_mul 2
    exact micro_macro_measure_of_variation (hΩb.subset hOΩ) ν hδ
      (fun n i => Cl (κ (y n)) i) (fun n i => (hCo _ i).measurableSet) (fun n i => hCO _ i)
      (fun n => hCd _) (fun n i => hCdiam _ i) (fun n => Λf (y n))
      (fun n i => by
        rw [(hdens _ (hypos n)).2 _ (hCo _ i).measurableSet]
        exact (hUg _ _ (hypos n)).2.2.1 i)
      (fun n s hs => by
        rw [(hdens _ (hypos n)).2 _ (hs.diff (MeasurableSet.iUnion fun i =>
          (hCo _ i).measurableSet))]
        exact setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
          (hUg _ _ (hypos n)).2.1 z hz.2)
      ⟨Mb, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simpa using hc))
        (ENNReal.add_ne_top.2 ⟨measure_ne_top α _, ENNReal.one_ne_top⟩), fun n => by
          change (volume.withDensityᵥ (gt (κ (y n)) (y n))).variation O ≤ Mb
          rw [Measure.variation_withDensityᵥ (hUg _ _ (hypos n)).1,
            withDensity_apply _ hOo.measurableSet]
          exact (setLIntegral_le_lintegral _ _).trans (hUg _ _ (hypos n)).2.2.2.2.2⟩
      (fun n => hcovν _) φ hφ
  -- (iv) the energies
  have hlimsup : limsup (fun ε => Ieps (fε ε) (Uf ε) (Λf ε) O) (𝓝[>] 0) ≤ ENNReal.ofReal V := by
    have hT : Tendsto (fun ε => ENNReal.ofReal (V + 3 * δk (κ ε))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal V)) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.add (hδκ.const_mul 3))
    refine (limsup_le_limsup ?_).trans hT.limsup_eq.le
    filter_upwards [hκev, self_mem_nhdsWithin] with ε hε hεpos
    rw [Ieps_eq_of_hasDensity _ _ (hdens ε hεpos)]
    exact hε
  calc Iplus fε u ν O ≤ limsup (fun ε => Ieps (fε ε) (Uf ε) (Λf ε) O) (𝓝[>] 0) := by
        unfold Iplus
        exact iInf_le_of_le Uf (iInf_le_of_le Λf (iInf_le_of_le ⟨hsupp, hLp, hweak⟩ le_rfl))
    _ ≤ _ := hlimsup






theorem upper_bound_global [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω fε) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (hOne : O.Nonempty) (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) :
    Iplus fε u ν O ≤ ENNReal.ofReal
      ((∫ x in O, (Dlower ((muOf νs).restrict Ω) Ω
          (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal) +
        ∫ x in O, (Dlower ((muOf νs).restrict Ω) Ω
          (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal ∂νs.variation) :=
  iplus_le_of_vminus_le hΩo hΩb hgrowth hOo hOΩ hOne u hdec
    ((vitali_pre hΩo hΩb hgrowth u hdec).2.2.2 O hOo hOΩ)

end Soboxmeasures


end BenBelgacemBennequin
