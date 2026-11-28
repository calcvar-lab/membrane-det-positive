import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.VitaliEnvelope

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/
















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal
namespace Soboxmeasures
variable {N : ℕ}

theorem OCube.coord_combo (Q : OCube N) (i : Fin N) (y z : Sp N) {a b : ℝ} (hab : a + b = 1) :
    Q.coord i (a • y + b • z) = a * Q.coord i y + b * Q.coord i z := by
  unfold OCube.coord toE
  have : WithLp.toLp 2 Q.center = (a + b) • WithLp.toLp 2 Q.center := by rw [hab, one_smul]
  rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  conv_lhs => rw [this]
  rw [show a • WithLp.toLp 2 y + b • WithLp.toLp 2 z - (a + b) • WithLp.toLp 2 Q.center =
    a • (WithLp.toLp 2 y - WithLp.toLp 2 Q.center) + b • (WithLp.toLp 2 z - WithLp.toLp 2 Q.center)
    by rw [add_smul, smul_sub, smul_sub]; abel]
  rw [inner_add_right, inner_smul_right, inner_smul_right]

theorem OCube.convex_toSet (Q : OCube N) : Convex ℝ Q.toSet := by
  intro y hy z hz a b ha hb hab i
  rw [Q.coord_combo i y z hab]
  have h1 := hy i
  have h2 := hz i
  calc |a * Q.coord i y + b * Q.coord i z| ≤ a * |Q.coord i y| + b * |Q.coord i z| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < Q.side / 2 := by
        rcases ha.lt_or_eq with ha' | ha'
        · nlinarith [abs_nonneg (Q.coord i z)]
        · subst ha'; simp only [zero_add] at hab; subst hab; simpa using h2



theorem closedBall_cone_subset [NeZero N] {x q : Sp N} {Q : OCube N} (hF : Fam x Q)
    (hq : q ∈ closure Q.toSet) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    closedBall (q + t • (x - q)) (t * (Q.side / (4 * √(N : ℝ)))) ⊆ Q.toSet := by
  intro z hz
  set b := q + t⁻¹ • (z - q) with hb
  have hbx : b ∈ closedBall x (Q.side / (4 * √(N : ℝ))) := by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have : b - x = t⁻¹ • (z - (q + t • (x - q))) := by
      simp only [hb, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    calc t⁻¹ * ‖z - (q + t • (x - q))‖ ≤ t⁻¹ * (t * (Q.side / (4 * √(N : ℝ)))) := by gcongr
      _ = _ := by field_simp
  have hbint : b ∈ interior Q.toSet := by
    rw [Q.isOpen_toSet.interior_eq]; exact closedBall_subset_toSet_of_fam hF hbx
  have hz' : z = (1 - t) • q + t • b := by
    simp only [hb, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, sub_smul]; abel
  have := Q.convex_toSet.combo_closure_interior_mem_interior hq hbint (sub_nonneg.2 ht1) ht0
    (by ring)
  rw [hz']
  exact interior_subset this



noncomputable def morseTau (N : ℕ) : ℝ := 1 + 1 / (16 * N)

theorem morseTau_le_two [NeZero N] : morseTau N ≤ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  unfold morseTau
  have : 1 / (16 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  linarith


theorem exists_card_le_of_separated_in_ball (R δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ {ι : Type*} (F : Finset ι) (w : ι → Sp N), (∀ i ∈ F, ‖w i‖ ≤ R) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → δ < dist (w i) (w j)) → F.card ≤ C := by
  let ε : ℝ≥0 := ⟨δ, hδ.le⟩
  have hε : ε ≠ 0 := by
    intro h
    have : (ε : ℝ) = 0 := congrArg NNReal.toReal h
    change δ = 0 at this
    linarith
  have hε2 : ε / 2 ≠ 0 := by positivity
  obtain ⟨K, -, hKfin, hKcov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hε2 (isCompact_closedBall (0 : Sp N) R)
  refine ⟨hKfin.toFinset.card, ?_⟩
  intro ι F w hw hsep
  have hinj : Set.InjOn w (F : Set ι) := by
    intro i hi j hj h
    by_contra hij
    have := hsep i hi j hj hij
    rw [h, dist_self] at this
    linarith
  have hsub : w '' (F : Set ι) ⊆ closedBall 0 R := by
    rintro _ ⟨i, hi, rfl⟩
    simpa using hw i hi
  have hS : Metric.IsSeparated ε (w '' (F : Set ι)) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    rw [edist_dist, ENNReal.coe_lt_ofReal]
    exact hsep i hi j hj hij
  have h := encard_le_encard_of_isSeparated_of_isCover hsub hS hKcov
  rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard,
    hKfin.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem dist_gt_of_not_mem_of_fam [NeZero N] {x z : Sp N} {Q : OCube N} (hF : Fam x Q)
    (hz : z ∉ Q.toSet) : Q.side / (4 * √(N : ℝ)) < dist z x := by
  by_contra h
  exact hz (closedBall_subset_toSet_of_fam hF (mem_closedBall.2 (not_lt.1 h)))






theorem morse_large_sep [NeZero N] {y xi xj : Sp N} {P Qi Qj : OCube N} (hP : Fam y P)
    (hi : Fam xi Qi) (hci : (closure Qi.toSet ∩ closure P.toSet).Nonempty)
    (hLi : 8 * N * P.side ≤ Qi.side) (hLj : 8 * N * P.side ≤ Qj.side)
    (hnot : xj ∉ Qi.toSet) (hsz : Qj.side ≤ morseTau N * Qi.side) :
    1 / (16 * √(N : ℝ)) < dist (Qi.side⁻¹ • (xi - y)) (Qj.side⁻¹ • (xj - y)) := by
  set σ := √(N : ℝ) with hσdef
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hσ : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have hσ2 : σ * σ = N := Real.mul_self_sqrt (by linarith)
  set si := Qi.side
  set sj := Qj.side
  set sP := P.side
  have hsi : 0 < si := Qi.side_pos
  have hsj : 0 < sj := Qj.side_pos
  have hsP : 0 < sP := P.side_pos
  set zi := si⁻¹ • (xi - y)
  set zj := sj⁻¹ • (xj - y)
  have e2 : xi = y + si • zi := by
    simp only [zi, smul_smul, mul_inv_cancel₀ hsi.ne', one_smul]; abel
  have e1 : xj = y + sj • zj := by
    simp only [zj, smul_smul, mul_inv_cancel₀ hsj.ne', one_smul]; abel
  by_contra hle
  push Not at hle
  rw [dist_comm, dist_eq_norm] at hle
  apply hnot
  obtain ⟨q, hqi, hqP⟩ := hci
  have hyq : ‖y - q‖ ≤ sP * σ := by
    have := closure_subset_closedBall_of_fam hP hqP
    rw [mem_closedBall, dist_eq_norm, ← norm_neg] at this
    simpa [OCube.diam, neg_sub] using this
  rcases le_or_gt sj si with hji | hij
  · -- cone case
    set t := sj / si
    have ht0 : 0 < t := div_pos hsj hsi
    have ht1 : t ≤ 1 := (div_le_one hsi).2 hji
    have hts : sj = t * si := by simp only [t]; field_simp
    refine closedBall_cone_subset hi hqi ht0 ht1 ?_
    rw [mem_closedBall, dist_eq_norm]
    have hid : xj - (q + t • (xi - q)) = (1 - t) • (y - q) + sj • (zj - zi) := by
      rw [e1, e2, hts]; module
    rw [hid]
    calc ‖(1 - t) • (y - q) + sj • (zj - zi)‖ ≤ (1 - t) * ‖y - q‖ + sj * ‖zj - zi‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hsj.le]
      _ ≤ 1 * (sP * σ) + sj * (1 / (16 * σ)) := by
          gcongr
          · linarith
      _ ≤ t * (si / (4 * σ)) := by
          rw [show t * (si / (4 * σ)) = sj / (4 * σ) by rw [hts]; ring]
          have h8 : sP * (σ * σ) * 8 ≤ sj := by rw [hσ2]; linarith
          rw [← sub_nonneg]
          have : sj / (4 * σ) - (1 * (sP * σ) + sj * (1 / (16 * σ))) =
              (3 * sj - 16 * sP * (σ * σ)) / (16 * σ) := by field_simp; ring
          rw [this]
          apply div_nonneg _ (by positivity)
          nlinarith
  · -- comparable sizes
    refine closedBall_subset_toSet_of_fam hi ?_
    rw [mem_closedBall, dist_eq_norm]
    have hid : xj - xi = sj • (zj - zi) + (sj - si) • zi := by rw [e1, e2]; module
    have hPi : sP ≤ si := by nlinarith
    have hzi : ‖zi‖ ≤ 2 * σ := by
      have h1 : dist xi y ≤ si * σ + sP * σ := by
        have := dist_centers_le_diam_add_of_closure_intersection hi hP ⟨q, hqi, hqP⟩
        simpa [OCube.diam] using this
      have h2 : ‖zi‖ = si⁻¹ * dist xi y := by
        simp only [zi, norm_smul, dist_eq_norm, Real.norm_of_nonneg (inv_nonneg.2 hsi.le)]
      rw [h2, inv_mul_le_iff₀ hsi]
      nlinarith
    have h16 : 16 * N * (sj - si) ≤ si := by
      have h := hsz
      unfold morseTau at h
      have hr : (1 + 1 / (16 * (N : ℝ))) * si = si + si / (16 * N) := by ring
      have : sj ≤ si + si / (16 * N) := by linarith
      have h' : si / (16 * N) * (16 * N) = si := by field_simp
      nlinarith
    rw [hid]
    calc ‖sj • (zj - zi) + (sj - si) • zi‖ ≤ sj * ‖zj - zi‖ + (sj - si) * ‖zi‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hsj.le,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ sj * (1 / (16 * σ)) + (sj - si) * (2 * σ) := by gcongr
      _ ≤ si / (4 * σ) := by
          rw [← sub_nonneg]
          have : si / (4 * σ) - (sj * (1 / (16 * σ)) + (sj - si) * (2 * σ)) =
              (4 * si - sj - 32 * (sj - si) * (σ * σ)) / (16 * σ) := by field_simp; ring
          rw [this, hσ2]
          apply div_nonneg _ (by positivity)
          nlinarith







theorem exists_morse_neighbor_bound [NeZero N] :
    ∃ M : ℕ, ∀ {ι : Type*} (F : Finset ι) (y : Sp N) (P : OCube N) (x : ι → Sp N)
      (Q : ι → OCube N), Fam y P → (∀ i ∈ F, Fam (x i) (Q i)) →
      (∀ i ∈ F, P.side ≤ morseTau N * (Q i).side) →
      (∀ i ∈ F, (closure (Q i).toSet ∩ closure P.toSet).Nonempty) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j →
        (x j ∉ (Q i).toSet ∧ (Q j).side ≤ morseTau N * (Q i).side) ∨
        (x i ∉ (Q j).toSet ∧ (Q i).side ≤ morseTau N * (Q j).side)) →
      F.card ≤ M := by
  set σ := √(N : ℝ) with hσdef
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hσ : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have hτ2 := morseTau_le_two (N := N)
  have hτ0 : 0 < morseTau N := by unfold morseTau; positivity
  obtain ⟨C1, hC1⟩ := exists_card_le_of_separated_in_ball (N := N) (2 * σ) (1 / (16 * σ))
    (by positivity)
  obtain ⟨C2, hC2⟩ := exists_card_le_of_separated_in_ball (N := N) ((8 * N + 1) * σ)
    (1 / (8 * σ)) (by positivity)
  refine ⟨C1 + C2, ?_⟩
  intro ι F y P x Q hP hQ hsz hint hpair
  have hsP : 0 < P.side := P.side_pos
  -- distance from the centers to `y`
  have hdist : ∀ i ∈ F, dist (x i) y ≤ (Q i).side * σ + P.side * σ := by
    intro i hi
    simpa [OCube.diam] using
      dist_centers_le_diam_add_of_closure_intersection (hQ i hi) hP (hint i hi)
  rw [← Finset.card_filter_add_card_filter_not
    (fun i => 8 * N * P.side ≤ (Q i).side)]
  apply add_le_add
  · apply hC1 _ (fun i => (Q i).side⁻¹ • (x i - y))
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hsi := (Q i).side_pos
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsi.le), ← dist_eq_norm,
        inv_mul_le_iff₀ hsi]
      have := hdist i hi.1
      have hPs : P.side ≤ (Q i).side := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hPs hσ.le]
    · intro i hi j hj hij
      rw [Finset.mem_filter] at hi hj
      rcases hpair i hi.1 j hj.1 hij with ⟨hn, hs⟩ | ⟨hn, hs⟩
      · exact morse_large_sep hP (hQ i hi.1) (hint i hi.1) hi.2 hj.2 hn hs
      · rw [dist_comm]
        exact morse_large_sep hP (hQ j hj.1) (hint j hj.1) hj.2 hi.2 hn hs
  · apply hC2 _ (fun i => P.side⁻¹ • (x i - y))
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsP.le), ← dist_eq_norm,
        inv_mul_le_iff₀ hsP]
      have := hdist i hi.1
      have h2 : (Q i).side < 8 * N * P.side := lt_of_not_ge hi.2
      nlinarith
    · intro i hi j hj hij
      rw [Finset.mem_filter] at hi hj
      have key : ∀ a ∈ F, ∀ b : ι, x b ∉ (Q a).toSet →
          1 / (8 * σ) < dist (P.side⁻¹ • (x a - y)) (P.side⁻¹ • (x b - y)) := by
        intro a ha b hn
        have h1 := dist_gt_of_not_mem_of_fam (hQ a ha) hn
        have h2 := hsz a ha
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsP.le),
          show x a - y - (x b - y) = x a - x b by abel, ← dist_eq_norm, dist_comm,
          lt_inv_mul_iff₀ hsP]
        refine lt_of_le_of_lt ?_ h1
        rw [show P.side * (1 / (8 * σ)) = P.side / 2 / (4 * σ) by field_simp; ring]
        gcongr
        nlinarith [(Q a).side_pos]
      rcases hpair i hi.1 j hj.1 hij with ⟨hn, -⟩ | ⟨hn, -⟩
      · exact key i hi.1 j hn
      · rw [dist_comm]; exact key j hj.1 i hn




theorem tendsto_measure_inter_of_monotone {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : Set α) (U : ℕ → Set α) (hU : Monotone U) (hA : A ⊆ ⋃ n, U n) :
    Tendsto (fun n => μ (A ∩ U n)) atTop (𝓝 (μ A)) := by
  have h : A = ⋃ n, A ∩ U n := by
    rw [← Set.inter_iUnion]; exact (Set.inter_eq_left.2 hA).symm
  conv_rhs => rw [h]
  exact tendsto_measure_iUnion_atTop (fun m n hmn => Set.inter_subset_inter_right _ (hU hmn))

end Soboxmeasures


end BenBelgacemBennequin
