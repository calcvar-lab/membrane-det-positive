import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Affine
import BenBelgacemBennequin.AFVendor.Soboxmeasures.PoincareWirtinger
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Splitting

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

























open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}

theorem enorm_sub_rpow_le {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p) (a b c : E) :
    ‖a - b‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖a - c‖ₑ ^ p + ‖c - b‖ₑ ^ p) := by
  refine (ENNReal.rpow_le_rpow ?_ (by linarith)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
  exact edist_triangle a c b



theorem ae_tendsto_lintegral_enorm_sub_rpow_cube [NeZero N] {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {p : ℝ} (hp : 1 ≤ p) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {g : Sp N → E} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω), Tendsto
      (fun ρ => (∫⁻ y in cube ρ x, ‖g y - g x‖ₑ ^ p) / volume (cube ρ x)) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hΩm := hΩ.measurableSet
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  set h : E → Sp N → ℝ≥0∞ := fun c => Ω.indicator fun y => ‖g y - c‖ₑ ^ p with hh_def
  have hhm : ∀ c, AEMeasurable (h c) volume := fun c =>
    (aemeasurable_indicator_iff hΩm).2 ((hg.1.sub aestronglyMeasurable_const).enorm.pow_const p)
  have hgfin : ∫⁻ y in Ω, ‖g y‖ₑ ^ p ≠ ⊤ := by
    have h1 := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le] at h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h1 |>.ne
  have h2top : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hlamfin : ∀ c, ∀ K, IsCompact K → K ⊆ Ω → volume.withDensity (h c) K < ⊤ := by
    intro c K hK hKΩ
    rw [withDensity_apply' _ K]
    calc ∫⁻ y in K, h c y ≤ ∫⁻ y in K, 2 ^ (p - 1) * (‖g y‖ₑ ^ p + ‖(0 : E) - c‖ₑ ^ p) := by
          refine lintegral_mono fun y => ?_
          simp only [hh_def]
          by_cases hy : y ∈ Ω
          · rw [indicator_of_mem hy]
            simpa using enorm_sub_rpow_le hp (g y) c 0
          · rw [indicator_of_notMem hy]; exact zero_le
      _ = 2 ^ (p - 1) * ((∫⁻ y in K, ‖g y‖ₑ ^ p) + ‖(0 : E) - c‖ₑ ^ p * volume K) := by
          rw [lintegral_const_mul' _ _ h2top, lintegral_add_right _ measurable_const,
            setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top h2top.lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
          · exact lt_of_le_of_lt (lintegral_mono_set hKΩ) hgfin.lt_top
          · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le enorm_ne_top)
              hK.measure_lt_top
  have hsf : ∀ c, SigmaFinite (volume.withDensity (h c)) := fun c =>
    SigmaFinite.withDensity_of_ne_top' fun y => by
      simp only [hh_def]
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy]; exact ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top
      · rw [indicator_of_notMem hy]; exact ENNReal.zero_ne_top
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ c ∈ D, Tendsto
      (fun ρ => volume.withDensity (h c) (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0)
      (𝓝 (h c x)) := by
    rw [ae_ball_iff hDc]
    intro c _
    filter_upwards [ae_tendsto_rnDeriv_cube_of_isOpen hΩ volume (volume.withDensity (h c))
      (hlamfin c), ae_restrict_of_ae (Measure.rnDeriv_withDensity₀ volume (hhm c))] with x hx hr
    rwa [hr] at hx
  filter_upwards [hall, ae_restrict_mem hΩm] with x hx hxΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ cube ρ x ⊆ Ω := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 2 * r by linarith))] with ρ hρ hρr
    refine ⟨hρ, ?_⟩
    rw [cube_eq_ball hρ]
    exact (ball_subset_ball (by linarith)).trans hball
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose `c ∈ D` close to `g x`
  obtain ⟨η, hη0, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < ε := by
    rcases ENNReal.lt_iff_exists_real_btwn.1 hε with ⟨η, h0, h1, h2⟩
    exact ⟨η, ENNReal.ofReal_pos.1 h1, h2⟩
  set δ : ℝ := (η / 2 ^ (p + 1)) ^ (1 / p) with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hcD, hc⟩ := hDd.exists_dist_lt (g x) hδ
  have hcx : ‖g x - c‖ₑ ^ p ≤ ENNReal.ofReal (η / 2 ^ (p + 1)) := by
    rw [← edist_eq_enorm_sub, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (g x) c ^ p ≤ δ ^ p := Real.rpow_le_rpow dist_nonneg hc.le hp0.le
      _ = η / 2 ^ (p + 1) := by
          rw [hδ_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hlim := hx c hcD
  rw [show h c x = ‖g x - c‖ₑ ^ p by simp [hh_def, indicator_of_mem hxΩ]] at hlim
  -- the bound `2^{p-1} (λ_c(Q)/|Q| + |c - g(x)|ᵖ)` tends to `2^p |g(x) - c|ᵖ < ε`
  have hT : Tendsto (fun ρ => 2 ^ (p - 1) * (volume.withDensity (h c) (cube ρ x) /
      volume (cube ρ x) + ‖c - g x‖ₑ ^ p)) (𝓝[>] 0)
      (𝓝 (2 ^ (p - 1) * (‖g x - c‖ₑ ^ p + ‖c - g x‖ₑ ^ p))) :=
    ENNReal.Tendsto.const_mul (hlim.add tendsto_const_nhds) (Or.inr h2top)
  have hlt : 2 ^ (p - 1) * (‖g x - c‖ₑ ^ p + ‖c - g x‖ₑ ^ p) < ε := by
    have h22 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
      calc (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = 2 ^ p := by
          rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]
    rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub, edist_comm c, ← two_mul, ← mul_assoc, h22,
      edist_eq_enorm_sub]
    refine lt_of_le_of_lt ?_ hηε
    calc (2 : ℝ≥0∞) ^ p * ‖g x - c‖ₑ ^ p ≤ 2 ^ p * ENNReal.ofReal (η / 2 ^ (p + 1)) := by gcongr
      _ ≤ ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) p]
  filter_upwards [hsmall, hT.eventually (gt_mem_nhds hlt)] with ρ ⟨hρ, hsub⟩ hρlt
  refine le_trans ?_ hρlt.le
  have hQ0 : volume (cube ρ x) ≠ 0 := volume_cube_ne_zero' hρ x
  have hQT : volume (cube ρ x) ≠ ⊤ := volume_cube_ne_top ρ x
  have hQm := (isOpen_cube ρ x).measurableSet
  have hlam : volume.withDensity (h c) (cube ρ x) = ∫⁻ y in cube ρ x, ‖g y - c‖ₑ ^ p := by
    rw [withDensity_apply _ hQm]
    exact setLIntegral_congr_fun hQm fun y hy => by
      simp only [hh_def, indicator_of_mem (hsub hy)]
  rw [hlam]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in cube ρ x, ‖g y - g x‖ₑ ^ p
      ≤ ∫⁻ y in cube ρ x, 2 ^ (p - 1) * (‖g y - c‖ₑ ^ p + ‖c - g x‖ₑ ^ p) :=
        lintegral_mono fun y => enorm_sub_rpow_le hp (g y) (g x) c
    _ = 2 ^ (p - 1) * ((∫⁻ y in cube ρ x, ‖g y - c‖ₑ ^ p) +
          ‖c - g x‖ₑ ^ p * volume (cube ρ x)) := by
        rw [lintegral_const_mul' _ _ h2top, lintegral_add_right _ measurable_const,
          setLIntegral_const]
    _ = 2 ^ (p - 1) * ((∫⁻ y in cube ρ x, ‖g y - c‖ₑ ^ p) / volume (cube ρ x) +
          ‖c - g x‖ₑ ^ p) * volume (cube ρ x) := by
        rw [mul_assoc, add_mul, ENNReal.div_mul_cancel hQ0 hQT]



theorem setIntegral_cube_linear_eq_zero (A : Mat m N) (ρ : ℝ) (x : Sp N) :
    ∫ y in cube ρ x, A (y - x) = 0 := by
  set f : Sp N → Tgt m := (cube ρ x).indicator fun y => A (y - x) with hf_def
  have hmem : ∀ y, (x + x - y ∈ cube ρ x ↔ y ∈ cube ρ x) := by
    intro y
    change (x + x - y) ∈ Set.pi univ _ ↔ y ∈ Set.pi univ _
    rw [Set.mem_univ_pi, Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    simp only [Pi.sub_apply, Pi.add_apply, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hrefl : ∀ y, f (x + x - y) = -f y := by
    intro y
    by_cases hy : y ∈ cube ρ x
    · rw [hf_def, indicator_of_mem ((hmem y).2 hy), indicator_of_mem hy, ← map_neg]
      congr 1; abel
    · rw [hf_def, indicator_of_notMem (fun h => hy ((hmem y).1 h)), indicator_of_notMem hy,
        neg_zero]
  have h := integral_sub_left_eq_self f volume (x + x)
  simp only [hrefl, integral_neg] at h
  rw [← integral_indicator (isOpen_cube ρ x).measurableSet]
  change ∫ y, f y = 0
  have h2 : (2 : ℝ) • ∫ y, f y = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem ofReal_norm_rpow {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 ≤ p) (v : E) :
    ENNReal.ofReal (‖v‖ ^ p) = ‖v‖ₑ ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]


theorem memLp_add_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} {q : ℝ≥0∞} (hf : MemLp f q μ) (c : E) :
    MemLp (f + fun _ => c) q μ :=
  hf.add (memLp_const c)






theorem ae_tendsto_affine_mean [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩ : IsOpen Ω) (u : W1p N m (ENNReal.ofReal p) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun ρ =>
      (∫⁻ z in cube ρ x, ENNReal.ofReal
        (‖((⨍ y in cube ρ x, u.toFun y) + u.grad x (z - x)) - u.toFun z‖ ^ p)) /
        (ENNReal.ofReal (ρ ^ p) * volume (cube ρ x))) (𝓝[>] 0) (𝓝 0) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  filter_upwards [ae_tendsto_lintegral_enorm_sub_rpow_cube hp1 hΩ u.memLp_grad,
    ae_restrict_mem hΩ.measurableSet] with x hL hxΩ
  set A : Mat m N := u.grad x with hA_def
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hup : Tendsto (fun ρ => ENNReal.ofReal (2 ^ N) *
      ((∫⁻ y in cube ρ x, ‖u.grad y - u.grad x‖ₑ ^ p) / volume (cube ρ x))) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 ^ N)) hL
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < r by linarith))] with ρ hρ hρr
  have hρ0 : (0 : ℝ) < ρ := hρ
  -- the cube `U = Q_{2ρ}(x) ⊆ Ω`
  set U := cube (2 * ρ) x with hU_def
  have hUΩ : U ⊆ Ω := by
    rw [hU_def, cube_eq_ball (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
    exact (ball_subset_ball hρr.le).trans hball
  have hUo : IsOpen U := isOpen_cube _ x
  have hUb : Bornology.IsBounded U := (isBounded_cube _ x)
  have hres : volume.restrict U ≤ volume.restrict Ω := Measure.restrict_mono hUΩ le_rfl
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 (volume_cube_ne_top _ x)
  -- `v = u - A(· - x)` has weak gradient `∇u - A` on `U`
  have hwu : HasWeakGrad U u.toFun u.grad := fun ψ h1 h2 h3 => u.weak ψ h1 h2 (h3.trans hUΩ)
  have hwv : HasWeakGrad U (u.toFun + affineMap 0 (-A) x) (u.grad + fun _ => -A) :=
    HasWeakGrad.add hUo hUb (u.memLp.mono_measure hres) (u.memLp_grad.mono_measure hres)
      (memLp_affineMap hUb 0 (-A) x _) (memLp_const (-A)) hwu (hasWeakGrad_affineMap U 0 (-A) x)
  have hPW := lintegral_norm_average_sub_rpow_le hp1 hwv
    ((u.memLp.mono_measure hres).add (memLp_affineMap hUb 0 (-A) x _))
    (memLp_add_const (u.memLp_grad.mono_measure hres) (-A)) hρ0 (ρ' := 2 * ρ) (by linarith) x
    subset_rfl
  -- identify `v_Q - v(z) = u_Q + A(z - x) - u(z)` and `∇v = ∇u - A`
  have hQU : cube ρ x ⊆ U := SubaddCube.cube_subset_cube (by linarith) x
  have : IsFiniteMeasure (volume.restrict (cube ρ x)) :=
    isFiniteMeasure_restrict.2 (volume_cube_ne_top ρ x)
  have hiu : IntegrableOn u.toFun (cube ρ x) :=
    ((u.memLp.mono_measure (Measure.restrict_mono (hQU.trans hUΩ) le_rfl)).integrable
      (by simpa using ENNReal.ofReal_le_ofReal hp1))
  have hia : IntegrableOn (fun y => A (y - x)) (cube ρ x) :=
    ((A.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      (isBounded_cube ρ x).isCompact_closure).mono_set subset_closure
  have hmean : (⨍ y in cube ρ x, (u.toFun + affineMap 0 (-A) x) y) =
      ⨍ y in cube ρ x, u.toFun y := by
    have haff : ∀ y, affineMap 0 (-A) x y = -A (y - x) := fun y => by
      simp [affineMap]
    simp only [Pi.add_apply, haff]
    rw [setAverage_eq, setAverage_eq, integral_add hiu hia.fun_neg, integral_neg,
      setIntegral_cube_linear_eq_zero, neg_zero, add_zero]
  have hnum : (∫⁻ z in cube ρ x, ENNReal.ofReal
      (‖((⨍ y in cube ρ x, u.toFun y) + u.grad x (z - x)) - u.toFun z‖ ^ p)) =
      ∫⁻ z in cube ρ x, ENNReal.ofReal (‖(⨍ y in cube ρ x, (u.toFun + affineMap 0 (-A) x) y) -
        (u.toFun + affineMap 0 (-A) x) z‖ ^ p) := by
    refine lintegral_congr fun z => ?_
    rw [hmean]
    congr 3
    simp only [Pi.add_apply, affineMap, zero_add, hA_def, FunLike.coe_neg, Pi.neg_apply]
    abel
  have hgrad : (∫⁻ w in cube ρ x,
      ENNReal.ofReal (‖(u.grad + (fun _ => -A : Sp N → Mat m N)) w‖ ^ p)) =
      ∫⁻ w in cube ρ x, ‖u.grad w - u.grad x‖ₑ ^ p := by
    refine lintegral_congr fun w => ?_
    rw [ofReal_norm_rpow hp0.le]
    simp only [Pi.add_apply, hA_def, ← sub_eq_add_neg]
  rw [hnum]
  have hc0 : ENNReal.ofReal (ρ ^ p) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  calc _ ≤ ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (ρ ^ p) *
        (∫⁻ w in cube ρ x, ‖u.grad w - u.grad x‖ₑ ^ p) /
          (ENNReal.ofReal (ρ ^ p) * volume (cube ρ x)) := by
        gcongr
        rw [← hgrad]
        exact hPW
    _ = _ := by
        rw [mul_assoc, mul_div_assoc, ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]

end Soboxmeasures


end BenBelgacemBennequin
