import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.LpDifferentiation
import BenBelgacemBennequin.AFVendor.Soboxmeasures.VitaliPre

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/






































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}

theorem W1p0.neg {p : ℝ≥0∞} {U : Set (Sp N)} {φ : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (h : φ ∈ W1p0 p U) : (-φ.1, -φ.2) ∈ W1p0 p U := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨fun y hy => by simp [h0 y hy], h1.neg, h2.neg, ?_⟩
  intro ψ hψ hcs hsub v
  have := h3 ψ hψ hcs hsub v
  simp only [Pi.neg_apply, smul_neg, integral_neg, neg_apply, this]


theorem ENNReal.add3_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b c : ℝ≥0∞) :
    (a + b + c) ^ p ≤ 4 ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≤ 4 ^ (p - 1) :=
    ENNReal.rpow_le_rpow (by norm_num) (by linarith)
  have h4 : (2 : ℝ≥0∞) ^ (p - 1) * 2 ^ (p - 1) = 4 ^ (p - 1) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; norm_num
  calc (a + b + c) ^ p ≤ 2 ^ (p - 1) * ((a + b) ^ p + c ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (a ^ p + b ^ p) + c ^ p) := by
        gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (a ^ p + b ^ p) + 2 ^ (p - 1) * c ^ p) := by
        gcongr
        calc c ^ p = 1 * c ^ p := (one_mul _).symm
          _ ≤ 2 ^ (p - 1) * c ^ p := by
              gcongr
              calc (1 : ℝ≥0∞) = 2 ^ (0 : ℝ) := (ENNReal.rpow_zero).symm
                _ ≤ 2 ^ (p - 1) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 4 ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
        rw [← mul_add, ← mul_assoc, h4]


theorem volume_annulus_pos [NeZero N] {ρ s : ℝ} (hρ : 0 < ρ) (hρs : ρ < s) (x : Sp N) :
    0 < volume (cube s x \ cube ρ x) := by
  have hs : 0 < s := hρ.trans hρs
  rw [SubaddCube.volume_cube_diff hs hρ.le hρs.le]
  refine ENNReal.mul_pos (volume_cube_pos hs x).ne' ?_
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact pow_lt_one₀ (div_nonneg hρ.le hs.le) ((div_lt_one hs).2 hρs) (NeZero.ne N)







theorem meps_le_cutoff [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (u : W1p N m (ENNReal.ofReal p) Ω)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l), f y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    (a : Tgt m) (A : Mat m N) (x : Sp N) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {ρ R s : ℝ}
    (hρ : 0 < ρ) (hρR : ρ = s₀ * R) (hRs : R ≤ s) (hΩx : closedBall x (s / 2) ⊆ Ω) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (cutoff hs₀ R x) y‖ ≤ K) (aρ as : Rl l) :
    meps (ENNReal.ofReal p) f u.grad as (cube s x) ≤
      meps (ENNReal.ofReal p) f (fun _ => A) aρ (cube ρ x) + ENNReal.ofReal C *
        ((∫⁻ y in cube s x \ cube ρ x, (1 + 4 ^ (p - 1) * (‖u.grad y‖ₑ ^ p + ‖A‖ₑ ^ p +
          ENNReal.ofReal K ^ p * ‖u.toFun y - affineMap a A x y‖ₑ ^ p))) + ‖as - aρ‖ₑ) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have hR : 0 < R := by
    rw [hρR] at hρ; exact pos_of_mul_pos_right hρ hs₀.1.le
  have hρR' : ρ < R := by rw [hρR]; nlinarith [hs₀.2]
  have hρs : ρ < s := hρR'.trans_le hRs
  have hρsub : cube ρ x ⊆ cube s x := SubaddCube.cube_subset_cube hρs.le x
  have hRsub : cube R x ⊆ cube s x := SubaddCube.cube_subset_cube hRs x
  have hsΩ : cube s x ⊆ Ω := by
    rw [cube_eq_ball (hρ.trans hρs)]
    exact ball_subset_closedBall.trans hΩx
  set c := cutoff hs₀ R x with hc_def
  set ℓ := affineMap a A x with hℓ_def
  set ann := cube s x \ cube ρ x with hann_def
  have hannm : MeasurableSet ann :=
    (isOpen_cube s x).measurableSet.diff (isOpen_cube ρ x).measurableSet
  have hcut := cutoff_sub_affine_mem_W1p0 hΩo hΩb u a A x hs₀ hR x
    ((closedBall_subset_closedBall (by linarith)).trans hΩx)
  have hannpos : 0 < volume ann := volume_annulus_pos hρ hρs x
  have hannfin : volume ann ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset) (volume_cube_ne_top s x)
  set k : Rl l := ((volume ann).toReal)⁻¹ • (as - aρ) with hk_def
  simp only [meps, ENNReal.iInf_add, le_iInf_iff]
  intro φw hw g hgi hgs
  -- the competitor on `Q_s(x)`
  set ψ : (Sp N → Tgt m) × (Sp N → Mat m N) :=
    (φw.1 + -(fun y => c y • (u.toFun y - ℓ y)),
      φw.2 + -(fun y => c y • (u.grad y - A) + (fderiv ℝ c y).smulRight (u.toFun y - ℓ y)))
    with hψ_def
  have hψ : ψ ∈ W1p0 (ENNReal.ofReal p) (cube s x) := W1p0.add hρsub hRsub hw (W1p0.neg hcut)
  set gs : Sp N → Rl l := (cube ρ x).indicator g + ann.indicator fun _ => k with hgs_def
  have hi1 : Integrable ((cube ρ x).indicator g) :=
    hgi.integrable_indicator (isOpen_cube ρ x).measurableSet
  have hi2 : Integrable (ann.indicator fun _ : Sp N => k) :=
    (integrable_indicator_iff hannm).2 (integrableOn_const hannfin)
  have hgsi : IntegrableOn gs (cube s x) := (hi1.add hi2).integrableOn
  have hgss : ∫ y in cube s x, gs y = as := by
    simp only [hgs_def, Pi.add_apply]
    rw [integral_add hi1.integrableOn hi2.integrableOn,
      setIntegral_indicator (isOpen_cube ρ x).measurableSet, inter_eq_right.2 hρsub, hgs,
      setIntegral_indicator hannm, inter_eq_right.2 sdiff_subset, setIntegral_const,
      measureReal_def, hk_def, smul_smul,
      mul_inv_cancel₀ (ENNReal.toReal_pos hannpos.ne' hannfin).ne',
      one_smul, add_sub_cancel]
  refine (iInf₂_le ψ hψ).trans ((iInf_le _ gs).trans ((iInf_le _ hgsi).trans
    ((iInf_le _ hgss).trans ?_)))
  have hsplit : ∀ F : Sp N → ℝ≥0∞, ∫⁻ y in cube s x, F y =
      (∫⁻ y in cube ρ x, F y) + ∫⁻ y in ann, F y := fun F => by
    rw [← lintegral_union hannm disjoint_sdiff_right, union_sdiff_cancel hρsub]
  rw [hsplit]
  refine add_le_add (le_of_eq (setLIntegral_congr_fun (isOpen_cube ρ x).measurableSet
    fun y hy => ?_)) ?_
  · -- on `Q_ρ(x)`: `φ = 1`, `∇φ = 0`
    have hyR : y ∈ cube (s₀ * R) x := by rwa [← hρR]
    have hc1 : c y = 1 := cutoff_eq_one hs₀ hR x hyR
    have hev : c =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_cube ρ x).mem_nhds hy] with z hz
      exact cutoff_eq_one hs₀ hR x (by rwa [← hρR])
    have hdc : fderiv ℝ c y = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply _
    have hy' : y ∉ ann := fun h => h.2 hy
    have heq : u.grad y + ψ.2 y = A + φw.2 y := by
      simp only [hψ_def, Pi.add_apply, Pi.neg_apply, hc1, hdc, one_smul,
        ContinuousLinearMap.zero_smulRight, add_zero]
      abel
    rw [heq]
    simp only [hgs_def, Pi.add_apply, indicator_of_mem hy, indicator_of_notMem hy', add_zero]
  · -- on the annulus
    calc ∫⁻ y in ann, f y (u.grad y + ψ.2 y) (gs y)
        ≤ ∫⁻ y in ann, ENNReal.ofReal C * ((1 + 4 ^ (p - 1) * (‖u.grad y‖ₑ ^ p + ‖A‖ₑ ^ p +
            ENNReal.ofReal K ^ p * ‖u.toFun y - ℓ y‖ₑ ^ p)) + ‖k‖ₑ) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (W1p0.ae_grad_eq_zero_off (isOpen_cube ρ x)
            (volume_frontier_cube ρ x) hw), ae_restrict_mem hannm] with y hy0 hyann
          have hφ0 : φw.2 y = 0 := hy0 hyann.2
          have hgy : gs y = k := by
            simp only [hgs_def, Pi.add_apply, indicator_of_notMem hyann.2, indicator_of_mem hyann,
              zero_add]
          have hξ : u.grad y + ψ.2 y = (1 - c y) • u.grad y + c y • A -
              (fderiv ℝ c y).smulRight (u.toFun y - ℓ y) := by
            simp only [hψ_def, Pi.add_apply, Pi.neg_apply, hφ0, zero_add]
            module
          set w := u.toFun y - ℓ y with hw_def
          have hc0 : 0 ≤ c y := cutoff_nonneg hs₀ R x y
          have hc1 : c y ≤ 1 := cutoff_le_one hs₀ R x y
          have hnorm : ‖u.grad y + ψ.2 y‖ ≤ ‖u.grad y‖ + ‖A‖ + K * ‖w‖ := by
            rw [hξ]
            calc ‖(1 - c y) • u.grad y + c y • A - (fderiv ℝ c y).smulRight w‖
                ≤ ‖(1 - c y) • u.grad y‖ + ‖c y • A‖ + ‖(fderiv ℝ c y).smulRight w‖ :=
                  (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
              _ ≤ ‖u.grad y‖ + ‖A‖ + K * ‖w‖ := by
                  rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
                    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
                    abs_of_nonneg hc0]
                  gcongr
                  · nlinarith [norm_nonneg (u.grad y)]
                  · nlinarith [norm_nonneg A]
                  · exact hK y
          have henorm : ‖u.grad y + ψ.2 y‖ₑ ≤ ‖u.grad y‖ₑ + ‖A‖ₑ + ENNReal.ofReal K * ‖w‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal hnorm
          rw [hgy]
          calc f y (u.grad y + ψ.2 y) k
              ≤ ENNReal.ofReal (C * (1 + ‖u.grad y + ψ.2 y‖ ^ p + ‖k‖)) :=
                hgr y (hsΩ hyann.1) _ _
            _ = ENNReal.ofReal C * (1 + ‖u.grad y + ψ.2 y‖ₑ ^ p + ‖k‖ₑ) := by
                rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (norm_nonneg _),
                  ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ofReal_norm,
                  ofReal_norm_rpow hp0.le]
            _ ≤ _ := by
                gcongr
                refine (ENNReal.rpow_le_rpow henorm hp0.le).trans ?_
                refine (ENNReal.add3_rpow_le hp1 _ _ _).trans (le_of_eq ?_)
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      _ = ENNReal.ofReal C * ((∫⁻ y in ann, (1 + 4 ^ (p - 1) * (‖u.grad y‖ₑ ^ p + ‖A‖ₑ ^ p +
            ENNReal.ofReal K ^ p * ‖u.toFun y - ℓ y‖ₑ ^ p))) + ‖as - aρ‖ₑ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const,
            setLIntegral_const]
          congr 2
          have ht : 0 < (volume ann).toReal := ENNReal.toReal_pos hannpos.ne' hannfin
          have hv : volume ann = ENNReal.ofReal (volume ann).toReal :=
            (ENNReal.ofReal_toReal hannfin).symm
          rw [hk_def, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 ht.le)]
          nth_rewrite 2 [hv]
          rw [mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), inv_mul_cancel₀ ht.ne',
            ENNReal.ofReal_one, one_mul]


theorem ENNReal.one_add_mul_add3_le {Q : ℝ≥0∞} (hQ : 1 ≤ Q) (a₁ a₂ c : ℝ≥0∞) :
    1 + Q * (a₁ + a₂ + c) ≤ Q * (1 + a₂) * (1 + a₁) + Q * c := by
  calc 1 + Q * (a₁ + a₂ + c) = (1 + Q * (a₁ + a₂)) + Q * c := by ring
    _ ≤ Q * (1 + a₁ + a₂) + Q * c := by
        have h1 : 1 + Q * (a₁ + a₂) ≤ Q * (1 + a₁ + a₂) := by
          calc 1 + Q * (a₁ + a₂) ≤ Q * 1 + Q * (a₁ + a₂) := by rw [mul_one]; gcongr
            _ = Q * (1 + a₁ + a₂) := by ring
        gcongr
    _ ≤ Q * ((1 + a₂) * (1 + a₁)) + Q * c := by
        have h2 : 1 + a₁ + a₂ ≤ (1 + a₂) * (1 + a₁) := by
          calc 1 + a₁ + a₂ ≤ 1 + a₁ + a₂ + a₂ * a₁ := le_self_add
            _ = (1 + a₂) * (1 + a₁) := by ring
        gcongr
    _ = Q * (1 + a₂) * (1 + a₁) + Q * c := by ring


noncomputable def gammaM (p : ℝ) (Ω : Set (Sp N)) (F : Sp N → Mat m N)
    (ν : VectorMeasure (Sp N) (Rl l)) : Measure (Sp N) :=
  (volume.restrict Ω).withDensity (fun y => 1 + ‖F y‖ₑ ^ p) + ν.variation






theorem limsup_meps_div_le_cutoff [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (hgr : ∀ ε > 0, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    (ν : VectorMeasure (Sp N) (Rl l)) (σ : Measure (Sp N)) (A : Mat m N) (x : Sp N)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {ρ R s : ℝ} (hρ : 0 < ρ) (hρR : ρ = s₀ * R)
    (hRs : R ≤ s) (hΩx : closedBall x (s / 2) ⊆ Ω) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, ‖fderiv ℝ (cutoff hs₀ R x) y‖ ≤ K) (hσρs : σ (cube ρ x) ≤ σ (cube s x)) :
    limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) u.grad (ν (cube s x)) (cube s x) /
        σ (cube s x)) (𝓝[>] 0) ≤
      limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A) (ν (cube ρ x)) (cube ρ x) /
        σ (cube ρ x)) (𝓝[>] 0) +
      ENNReal.ofReal C * ((4 ^ (p - 1) * (1 + ‖A‖ₑ ^ p) * gammaM p Ω u.grad ν
        (cube s x \ cube ρ x) + 4 ^ (p - 1) * ENNReal.ofReal K ^ p *
          ∫⁻ y in cube s x, ‖u.toFun y - affineMap (⨍ z in cube s x, u.toFun z) A x y‖ₑ ^ p) /
          σ (cube s x)) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  set a := ⨍ z in cube s x, u.toFun z with ha_def
  set ann := cube s x \ cube ρ x with hann_def
  have hR : 0 < R := by rw [hρR] at hρ; exact pos_of_mul_pos_right hρ hs₀.1.le
  have hρs : ρ < s := by
    have : ρ < R := by rw [hρR]; nlinarith [hs₀.2]
    linarith
  have hsΩ : cube s x ⊆ Ω := by
    rw [cube_eq_ball (hρ.trans hρs)]
    exact ball_subset_closedBall.trans hΩx
  have hannΩ : ann ⊆ Ω := sdiff_subset.trans hsΩ
  have hannm : MeasurableSet ann :=
    (isOpen_cube s x).measurableSet.diff (isOpen_cube ρ x).measurableSet
  -- the bound `X` of the cut-off step, by the measure `γ`
  set X : ℝ≥0∞ := (∫⁻ y in ann, (1 + 4 ^ (p - 1) * (‖u.grad y‖ₑ ^ p + ‖A‖ₑ ^ p +
      ENNReal.ofReal K ^ p * ‖u.toFun y - affineMap a A x y‖ₑ ^ p))) +
      ‖ν (cube s x) - ν (cube ρ x)‖ₑ with hX_def
  have hXle : X ≤ 4 ^ (p - 1) * (1 + ‖A‖ₑ ^ p) * gammaM p Ω u.grad ν ann +
      4 ^ (p - 1) * ENNReal.ofReal K ^ p *
        ∫⁻ y in cube s x, ‖u.toFun y - affineMap a A x y‖ₑ ^ p := by
    set q : ℝ := p - 1 with hq_def
    have h41 : (1 : ℝ≥0∞) ≤ 4 ^ q :=
      calc (1 : ℝ≥0∞) = 4 ^ (0 : ℝ) := (ENNReal.rpow_zero).symm
        _ ≤ 4 ^ q := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    set B : ℝ≥0∞ := 4 ^ q * (1 + ‖A‖ₑ ^ p) with hB_def
    have hB1 : 1 ≤ B := h41.trans (le_mul_of_one_le_right' le_self_add)
    have hpt : ∀ y, 1 + 4 ^ q * (‖u.grad y‖ₑ ^ p + ‖A‖ₑ ^ p +
        ENNReal.ofReal K ^ p * ‖u.toFun y - affineMap a A x y‖ₑ ^ p) ≤
        B * (1 + ‖u.grad y‖ₑ ^ p) +
          4 ^ q * ENNReal.ofReal K ^ p * ‖u.toFun y - affineMap a A x y‖ₑ ^ p := by
      intro y
      have h := ENNReal.one_add_mul_add3_le h41 (‖u.grad y‖ₑ ^ p) (‖A‖ₑ ^ p)
        (ENNReal.ofReal K ^ p * ‖u.toFun y - affineMap a A x y‖ₑ ^ p)
      rwa [← hB_def, ← mul_assoc] at h
    have hνann : ν (cube s x) - ν (cube ρ x) = ν ann :=
      (VectorMeasure.of_sdiff (isOpen_cube ρ x).measurableSet (isOpen_cube s x).measurableSet
        (SubaddCube.cube_subset_cube hρs.le x)).symm
    have hγ : gammaM p Ω u.grad ν ann = (∫⁻ y in ann, (1 + ‖u.grad y‖ₑ ^ p)) + ν.variation ann := by
      rw [gammaM, Measure.add_apply, withDensity_apply _ hannm, Measure.restrict_restrict hannm,
        inter_eq_left.2 hannΩ]
    have hBT : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (by simp)) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top⟩)
    have hKT : (4 : ℝ≥0∞) ^ q * ENNReal.ofReal K ^ p ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    have hm1 : AEMeasurable (fun y => B * (1 + ‖u.grad y‖ₑ ^ p)) (volume.restrict ann) :=
      (aemeasurable_const.add (((u.memLp_grad.1.mono_measure
        (Measure.restrict_mono hannΩ le_rfl)).enorm).pow_const p)).const_mul B
    calc X ≤ (∫⁻ y in ann, (B * (1 + ‖u.grad y‖ₑ ^ p) +
          4 ^ q * ENNReal.ofReal K ^ p * ‖u.toFun y - affineMap a A x y‖ₑ ^ p)) +
          ν.variation ann := by
          rw [hX_def, hνann]
          exact add_le_add (lintegral_mono fun y => hpt y)
            (VectorMeasure.enorm_measure_le_variation _ _)
      _ = B * (∫⁻ y in ann, (1 + ‖u.grad y‖ₑ ^ p)) + 4 ^ q * ENNReal.ofReal K ^ p *
          (∫⁻ y in ann, ‖u.toFun y - affineMap a A x y‖ₑ ^ p) + ν.variation ann := by
          rw [lintegral_add_left' hm1, lintegral_const_mul' B _ hBT,
            lintegral_const_mul' (4 ^ q * ENNReal.ofReal K ^ p) _ hKT]
      _ ≤ B * ((∫⁻ y in ann, (1 + ‖u.grad y‖ₑ ^ p)) + ν.variation ann) + 4 ^ q *
          ENNReal.ofReal K ^ p * ∫⁻ y in cube s x, ‖u.toFun y - affineMap a A x y‖ₑ ^ p := by
          rw [mul_add]
          have hv : ν.variation ann ≤ B * ν.variation ann := le_mul_of_one_le_left' hB1
          have hint : (∫⁻ y in ann, ‖u.toFun y - affineMap a A x y‖ₑ ^ p) ≤
              ∫⁻ y in cube s x, ‖u.toFun y - affineMap a A x y‖ₑ ^ p :=
            lintegral_mono_set sdiff_subset
          calc B * (∫⁻ y in ann, (1 + ‖u.grad y‖ₑ ^ p)) + 4 ^ q * ENNReal.ofReal K ^ p *
                (∫⁻ y in ann, ‖u.toFun y - affineMap a A x y‖ₑ ^ p) + ν.variation ann
              ≤ B * (∫⁻ y in ann, (1 + ‖u.grad y‖ₑ ^ p)) + 4 ^ q * ENNReal.ofReal K ^ p *
                (∫⁻ y in cube s x, ‖u.toFun y - affineMap a A x y‖ₑ ^ p) +
                  B * ν.variation ann := by gcongr
            _ = _ := by ring
      _ = _ := by rw [← hγ]
  have hstep : ∀ ε > 0, meps (ENNReal.ofReal p) (fε ε) u.grad (ν (cube s x)) (cube s x) /
      σ (cube s x) ≤ meps (ENNReal.ofReal p) (fε ε) (fun _ => A) (ν (cube ρ x)) (cube ρ x) /
        σ (cube ρ x) + ENNReal.ofReal C * ((4 ^ (p - 1) * (1 + ‖A‖ₑ ^ p) *
          gammaM p Ω u.grad ν ann + 4 ^ (p - 1) * ENNReal.ofReal K ^ p *
            ∫⁻ y in cube s x, ‖u.toFun y - affineMap a A x y‖ₑ ^ p) / σ (cube s x)) := by
    intro ε hε
    have h := meps_le_cutoff hΩo hΩb u hC (hgr ε hε) a A x hs₀ hρ hρR hRs hΩx hK0 hK
      (ν (cube ρ x)) (ν (cube s x))
    calc meps (ENNReal.ofReal p) (fε ε) u.grad (ν (cube s x)) (cube s x) / σ (cube s x)
        ≤ (meps (ENNReal.ofReal p) (fε ε) (fun _ => A) (ν (cube ρ x)) (cube ρ x) +
            ENNReal.ofReal C * X) / σ (cube s x) := by
          gcongr
      _ ≤ meps (ENNReal.ofReal p) (fε ε) (fun _ => A) (ν (cube ρ x)) (cube ρ x) /
            σ (cube ρ x) + ENNReal.ofReal C * X / σ (cube s x) := by
          rw [ENNReal.add_div]
          gcongr
      _ ≤ _ := by
          rw [mul_div_assoc]
          gcongr
  refine (limsup_le_limsup (eventually_nhdsWithin_of_forall (s := Ioi 0)
    fun ε hε => hstep ε hε)).trans ?_
  refine (ENNReal.limsup_add_le' _ _).trans ?_
  rw [limsup_const]




theorem ENNReal.limsup_le_tsub {ι : Type*} {F : Filter ι} [NeBot F] {x a : ι → ℝ≥0∞}
    {b d : ℝ≥0∞} (hb : b ≠ ⊤) (ha : limsup a F ≤ b) (hxa : ∀ᶠ j in F, x j ≤ a j)
    (hxd : ∀ e < d, ∀ᶠ j in F, x j + e ≤ a j) : limsup x F ≤ b - d := by
  have hL : limsup x F ≤ b := (limsup_le_limsup hxa).trans ha
  have hLT : limsup x F ≠ ⊤ := ne_top_of_le_ne_top hb hL
  have key : ∀ e < d, e ≤ b - limsup x F := by
    intro e he
    refine ENNReal.le_sub_of_add_le_left hLT ?_
    rw [← limsup_add_const F x e (by isBoundedDefault) (by isBoundedDefault)]
    exact (limsup_le_limsup (hxd e he)).trans ha
  have hd : d ≤ b - limsup x F := le_of_forall_lt_imp_le_of_dense fun e he => key e he
  have hdT : d ≠ ⊤ := ne_top_of_le_ne_top (ne_top_of_le_ne_top hb tsub_le_self) hd
  refine ENNReal.le_sub_of_add_le_right hdT ?_
  exact (ENNReal.le_sub_iff_add_le_left hLT hL).1 hd





theorem exists_radii [NeZero N] (σ : Measure (Sp N)) {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    {x : Sp N} (hxΩ : x ∈ Ω) {G : Set ℝ} (hG : {r : ℝ | 0 < r ∧ r ∉ G}.Countable)
    {t' θ : ℝ} (ht' : t' ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hreg : ENNReal.ofReal (t' ^ N) ≤
      limsup (fun ρ => σ (cube (t' * ρ) x) / σ (cube ρ x)) (𝓝[>] 0)) (j : ℕ) :
    ∃ ρ s : ℝ, 0 < ρ ∧ ρ < 1 / ((j : ℝ) + 1) ∧ closedBall x (ρ / 2) ⊆ Ω ∧ s ∈ G ∧
      θ * ρ ≤ s ∧ s ≤ ρ ∧
      ENNReal.ofReal (t' ^ N - 1 / ((j : ℝ) + 1)) < σ (cube (t' * ρ) x) / σ (cube ρ x) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo x hxΩ
  have hpos : 0 < t' ^ N := pow_pos ht'.1 N
  have hlt : ENNReal.ofReal (t' ^ N - 1 / ((j : ℝ) + 1)) <
      limsup (fun ρ => σ (cube (t' * ρ) x) / σ (cube ρ x)) (𝓝[>] 0) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos).2 (by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith)) hreg
  have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < 1 / ((j : ℝ) + 1) ∧ ρ < r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)),
      nhdsWithin_le_nhds (eventually_lt_nhds hr)] with ρ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ρ, hρlt, hρ0, hρj, hρr⟩ := (hfreq.and_eventually hev).exists
  have hθρ : θ * ρ < ρ := by nlinarith [hθ.2]
  obtain ⟨s, hsG, hs⟩ := (hG.dense_compl ℝ).exists_between hθρ
  refine ⟨ρ, s, hρ0, hρj, (closedBall_subset_ball (by linarith)).trans hball, ?_, hs.1.le,
    hs.2.le, hρlt⟩
  by_contra h
  exact hsG ⟨(mul_pos hθ.1 hρ0).trans hs.1, h⟩





theorem local_upper_bound_ratio [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (hgr : ∀ ε > 0, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    (ν : VectorMeasure (Sp N) (Rl l)) (σ : Measure (Sp N)) (A : Mat m N) {x : Sp N}
    (hxΩ : x ∈ Ω) {G : Set ℝ} (hG : {r : ℝ | 0 < r ∧ r ∉ G}.Countable) {L : ℝ≥0∞}
    (h0 : Tendsto (fun s => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) u.grad
      (ν (cube s x)) (cube s x) / σ (cube s x)) (𝓝[>] 0)) (𝓝[G] 0) (𝓝 L))
    (hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤)
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h3 : Tendsto (fun ρ => gammaM p Ω u.grad ν (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 b))
    (h4 : Tendsto (fun s => (∫⁻ z in cube s x,
      ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) A x z‖ₑ ^ p) /
        (ENNReal.ofReal (s ^ p) * σ (cube s x))) (𝓝[>] 0) (𝓝 0))
    {t' : ℝ} (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (hreg : ENNReal.ofReal (t' ^ N) ≤
      limsup (fun ρ => σ (cube (t' * ρ) x) / σ (cube ρ x)) (𝓝[>] 0)) :
    L ≤ limsup (fun ρ => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A)
      (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)) (𝓝[>] 0) +
      ENNReal.ofReal C * (4 ^ (p - 1) * (1 + ‖A‖ₑ ^ p) * (b - b * ENNReal.ofReal (t' ^ N))) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  set θ : ℝ := (1 + t') / 2 with hθ_def
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have htθ : t' < θ := by linarith [ht'.2]
  have hs₀ : t' / θ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht'.1 hθ.1, (div_lt_one hθ.1).2 htθ⟩
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cutoff_fderiv_bound (N := N) hs₀
  choose ρh s hρh0 hρhj hρhΩ hsG hθs hsρ hratio using
    fun j => exists_radii σ hΩo hxΩ hG ht' hθ hreg j
  set Φ : ℝ → ℝ≥0∞ := fun s => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) u.grad
      (ν (cube s x)) (cube s x) / σ (cube s x)) (𝓝[>] 0) with hΦ_def
  set Ψ : ℝ → ℝ≥0∞ := fun ρ => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A)
      (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) with hΨ_def
  set γ := gammaM p Ω u.grad ν with hγ_def
  set c1 : ℝ≥0∞ := 4 ^ (p - 1) * (1 + ‖A‖ₑ ^ p) with hc1_def
  set c3 : ℝ≥0∞ := 4 ^ (p - 1) * ENNReal.ofReal (Kc / θ) ^ p with hc3_def
  set ρ : ℕ → ℝ := fun j => t' * ρh j with hρ_def
  set xj : ℕ → ℝ≥0∞ := fun j => γ (cube (s j) x \ cube (ρ j) x) / σ (cube (s j) x) with hxj_def
  set Ej : ℕ → ℝ≥0∞ := fun j => (∫⁻ z in cube (s j) x,
      ‖u.toFun z - affineMap (⨍ y in cube (s j) x, u.toFun y) A x z‖ₑ ^ p) /
        (ENNReal.ofReal (s j ^ p) * σ (cube (s j) x)) with hEj_def
  -- limits of the radii
  have hρh0' : Tendsto ρh atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => (hρh0 j).le) fun j => (hρhj j).le
  have hspos : ∀ j, 0 < s j := fun j => (mul_pos hθ.1 (hρh0 j)).trans_le (hθs j)
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρh0'
      (fun j => (hspos j).le) hsρ
  have hsG' : Tendsto s atTop (𝓝[G] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall hsG⟩
  have hsI : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall hspos⟩
  have hρI : Tendsto ρ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => mul_pos ht'.1 (hρh0 j)⟩
    simpa using hρh0'.const_mul t'
  -- the inequality for each `j`
  have hstep : ∀ j, Φ (s j) ≤ Ψ (ρ j) + ENNReal.ofReal C * (c1 * xj j + c3 * Ej j) := by
    intro j
    have hR : 0 < θ * ρh j := mul_pos hθ.1 (hρh0 j)
    have hρR : ρ j = t' / θ * (θ * ρh j) := by
      simp only [hρ_def]
      rw [div_mul_eq_mul_div, mul_comm θ, ← mul_assoc, mul_div_assoc, div_self hθ.1.ne', mul_one]
    have hρs : ρ j ≤ s j := by
      simp only [hρ_def]; nlinarith [hθs j, hρh0 j, htθ]
    have hΩx : closedBall x (s j / 2) ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith [hsρ j])).trans (hρhΩ j)
    have hK0 : 0 ≤ Kc / (θ * ρh j) := div_nonneg hKc0 hR.le
    have h := limsup_meps_div_le_cutoff hΩo hΩb u hC hgr ν σ A x hs₀
      (mul_pos ht'.1 (hρh0 j)) hρR (hθs j) hΩx hK0 (fun y => hKc _ x y hR)
      (measure_mono (SubaddCube.cube_subset_cube hρs x))
    refine h.trans ?_
    suffices hsuff : (c1 * γ (cube (s j) x \ cube (ρ j) x) + 4 ^ (p - 1) *
        ENNReal.ofReal (Kc / (θ * ρh j)) ^ p * ∫⁻ z in cube (s j) x,
          ‖u.toFun z - affineMap (⨍ y in cube (s j) x, u.toFun y) A x z‖ₑ ^ p) /
          σ (cube (s j) x) ≤ c1 * xj j + c3 * Ej j by gcongr
    set I := ∫⁻ z in cube (s j) x,
      ‖u.toFun z - affineMap (⨍ y in cube (s j) x, u.toFun y) A x z‖ₑ ^ p with hI_def
    have hσs := hσ (s j) (hspos j)
    have hsp0 : ENNReal.ofReal (s j ^ p) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; exact Real.rpow_pos_of_pos (hspos j) p
    have hIσ : I / σ (cube (s j) x) = ENNReal.ofReal (s j ^ p) * Ej j := by
      rw [hEj_def, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hsp0 ENNReal.ofReal_ne_top]
    have hKs : ENNReal.ofReal (Kc / (θ * ρh j)) ^ p * ENNReal.ofReal (s j ^ p) ≤
        ENNReal.ofReal (Kc / θ) ^ p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (hspos j).le hp0.le,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul hK0]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp0.le
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hR hθ.1]
      have := mul_le_mul_of_nonneg_left (hsρ j) (mul_nonneg hKc0 hθ.1.le)
      nlinarith [this]
    rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc, hIσ]
    refine add_le_add le_rfl ?_
    calc 4 ^ (p - 1) * ENNReal.ofReal (Kc / (θ * ρh j)) ^ p * (ENNReal.ofReal (s j ^ p) * Ej j)
        = 4 ^ (p - 1) * (ENNReal.ofReal (Kc / (θ * ρh j)) ^ p * ENNReal.ofReal (s j ^ p)) *
            Ej j := by ring
      _ ≤ c3 * Ej j := by rw [hc3_def]; gcongr
  have hc1T : c1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (by simp)) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top⟩)
  have hc3T : c3 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (by simp)) (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  -- the limits along `j`
  have hΦ : Tendsto (fun j => Φ (s j)) atTop (𝓝 L) := h0.comp hsG'
  have hE : Tendsto Ej atTop (𝓝 0) := h4.comp hsI
  set aj : ℕ → ℝ≥0∞ := fun j => γ (cube (s j) x) / σ (cube (s j) x) with haj_def
  have ha : Tendsto aj atTop (𝓝 b) := h3.comp hsI
  have hsplit : ∀ j, aj j = xj j + γ (cube (ρ j) x) / σ (cube (s j) x) := by
    intro j
    have hρs : cube (ρ j) x ⊆ cube (s j) x :=
      SubaddCube.cube_subset_cube (by simp only [hρ_def]; nlinarith [hθs j, hρh0 j, htθ]) x
    rw [haj_def, hxj_def, ← ENNReal.add_div, ← measure_union disjoint_sdiff_left
      (isOpen_cube _ x).measurableSet, sdiff_union_of_subset hρs]
  have hlow : ∀ j, (γ (cube (ρ j) x) / σ (cube (ρ j) x)) *
      (σ (cube (t' * ρh j) x) / σ (cube (ρh j) x)) ≤ γ (cube (ρ j) x) / σ (cube (s j) x) := by
    intro j
    have hρσ := hσ (ρ j) (mul_pos ht'.1 (hρh0 j))
    calc (γ (cube (ρ j) x) / σ (cube (ρ j) x)) * (σ (cube (t' * ρh j) x) / σ (cube (ρh j) x))
        = γ (cube (ρ j) x) / σ (cube (ρh j) x) := by
          simp only [hρ_def, div_eq_mul_inv]
          rw [mul_assoc, ← mul_assoc (σ (cube (t' * ρh j) x))⁻¹,
            ENNReal.inv_mul_cancel hρσ.1.ne' hρσ.2, one_mul]
      _ ≤ γ (cube (ρ j) x) / σ (cube (s j) x) :=
          ENNReal.div_le_div_left (measure_mono (SubaddCube.cube_subset_cube (hsρ j) x)) _
  have hlb : Tendsto (fun j => (γ (cube (ρ j) x) / σ (cube (ρ j) x)) *
      ENNReal.ofReal (t' ^ N - 1 / ((j : ℝ) + 1))) atTop (𝓝 (b * ENNReal.ofReal (t' ^ N))) := by
    have h1 : Tendsto (fun j => γ (cube (ρ j) x) / σ (cube (ρ j) x)) atTop (𝓝 b) := h3.comp hρI
    have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal (t' ^ N - 1 / ((j : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (t' ^ N))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h := (tendsto_const_nhds (x := t' ^ N)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h
    exact ENNReal.Tendsto.mul h1 (Or.inr ENNReal.ofReal_ne_top) h2 (Or.inr hb)
  have hx : limsup xj atTop ≤ b - b * ENNReal.ofReal (t' ^ N) := by
    refine ENNReal.limsup_le_tsub hb ha.limsup_eq.le
      (Eventually.of_forall fun j => by rw [hsplit j]; exact le_self_add) fun e he => ?_
    filter_upwards [hlb.eventually (lt_mem_nhds he)] with j hj
    rw [hsplit j]
    refine add_le_add le_rfl ((hj.le.trans ?_).trans (hlow j))
    gcongr
    exact (hratio j).le
  -- conclusion
  have hΨ : limsup (fun j => Ψ (ρ j)) atTop ≤ limsup Ψ (𝓝[>] 0) :=
    limsup_le_limsup_of_le hρI (by isBoundedDefault) (by isBoundedDefault)
  calc L = limsup (fun j => Φ (s j)) atTop := hΦ.limsup_eq.symm
    _ ≤ limsup (fun j => Ψ (ρ j) + ENNReal.ofReal C * (c1 * xj j + c3 * Ej j)) atTop :=
        limsup_le_limsup (Eventually.of_forall hstep)
    _ ≤ limsup (fun j => Ψ (ρ j)) atTop +
          limsup (fun j => ENNReal.ofReal C * (c1 * xj j + c3 * Ej j)) atTop :=
        ENNReal.limsup_add_le' _ _
    _ ≤ limsup Ψ (𝓝[>] 0) + ENNReal.ofReal C * (c1 * (b - b * ENNReal.ofReal (t' ^ N))) := by
        gcongr
        rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        gcongr
        refine (ENNReal.limsup_add_le' _ _).trans ?_
        rw [ENNReal.limsup_const_mul_of_ne_top hc1T, ENNReal.limsup_const_mul_of_ne_top hc3T,
          hE.limsup_eq, mul_zero, add_zero]
        gcongr
    _ = _ := by rw [hc1_def]




theorem local_upper_bound_at [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (hgr : ∀ ε > 0, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    (ν : VectorMeasure (Sp N) (Rl l)) (σ : Measure (Sp N)) (A : Mat m N) {x : Sp N}
    (hxΩ : x ∈ Ω) {G : Set ℝ} (hG : {r : ℝ | 0 < r ∧ r ∉ G}.Countable) {L : ℝ≥0∞}
    (h0 : Tendsto (fun s => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) u.grad
      (ν (cube s x)) (cube s x) / σ (cube s x)) (𝓝[>] 0)) (𝓝[G] 0) (𝓝 L))
    (hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤)
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h3 : Tendsto (fun ρ => gammaM p Ω u.grad ν (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 b))
    (h4 : Tendsto (fun s => (∫⁻ z in cube s x,
      ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) A x z‖ₑ ^ p) /
        (ENNReal.ofReal (s ^ p) * σ (cube s x))) (𝓝[>] 0) (𝓝 0))
    (h5 : ∀ t' ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (t' ^ N) ≤
      limsup (fun ρ => σ (cube (t' * ρ) x) / σ (cube ρ x)) (𝓝[>] 0)) :
    L ≤ limsup (fun ρ => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A)
      (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)) (𝓝[>] 0) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  set Λ := limsup (fun ρ => limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A)
      (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)) (𝓝[>] 0) with hΛ_def
  set c : ℝ≥0∞ := ENNReal.ofReal C * (4 ^ (p - 1) * (1 + ‖A‖ₑ ^ p)) with hc_def
  have hcT : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top⟩))
  -- `c (b - b t'ᴺ) → 0` as `t' → 1⁻`
  have hpow : Tendsto (fun t' : ℝ => ENNReal.ofReal (t' ^ N)) (𝓝[<] 1) (𝓝 1) := by
    have h0' : Tendsto (fun t : ℝ => t ^ N) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((continuous_pow N).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using ENNReal.tendsto_ofReal h0'
  have hT : Tendsto (fun t' : ℝ => c * (b - b * ENNReal.ofReal (t' ^ N))) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t' : ℝ => b * ENNReal.ofReal (t' ^ N)) (𝓝[<] 1) (𝓝 (b * 1)) :=
      ENNReal.Tendsto.const_mul hpow (Or.inr hb)
    have h2 : Tendsto (fun t' : ℝ => b - b * ENNReal.ofReal (t' ^ N)) (𝓝[<] 1) (𝓝 (b - b * 1)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl hb)
    rw [mul_one, tsub_self] at h2
    have h3' := ENNReal.Tendsto.const_mul h2 (Or.inr hcT)
    rwa [mul_zero] at h3'
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεpos : (0 : ℝ≥0∞) < ε := by simpa using hε
  have hev := (hT.eventually (gt_mem_nhds hεpos)).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨t', ht'ε, ht'1, ht'0⟩ := hev.exists
  have h := local_upper_bound_ratio hΩo hΩb u hC hgr ν σ A hxΩ hG h0 hσ hb h3 h4
    ⟨ht'1, ht'0⟩ (h5 t' ⟨ht'1, ht'0⟩)
  refine h.trans ?_
  rw [← mul_assoc, ← hc_def]
  gcongr

end Soboxmeasures


end BenBelgacemBennequin
