import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.VitaliLebesgue

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

























open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}


theorem exists_small_cube [NeZero N] {A : Set (Sp N)} (hA : IsOpen A) {x₀ : Sp N} (hx₀ : x₀ ∈ A)
    {h : Sp N → ℝ≥0∞} (hh : ∫⁻ x in A, h x ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ cube r x₀ ⊆ A ∧ ∫⁻ x in cube r x₀, h x < η := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA x₀ hx₀
  have hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ cube r x₀ ⊆ A := by
    have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 2 * ε :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hlt] with r hr hr2
    refine ⟨hr, ?_⟩
    rw [cube_eq_ball hr]
    exact (Metric.ball_subset_ball (by linarith)).trans hball
  have hvol : Tendsto (fun r => (volume.restrict A) (cube r x₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ N) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun r : ℝ => ENNReal.ofReal r ^ N :=
        (ENNReal.continuous_pow N).comp ENNReal.continuous_ofReal
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [NeZero.ne N] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ => bot_le) fun r => ?_
    calc (volume.restrict A) (cube r x₀) ≤ volume (cube r x₀) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal r ^ N := volume_cube r x₀
  have hint := tendsto_setLIntegral_zero (μ := volume.restrict A) hh hvol
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫⁻ x in cube r x₀, h x ∂(volume.restrict A) < η :=
    hint.eventually (gt_mem_nhds hη)
  obtain ⟨r, ⟨hr, hrA⟩, hrη⟩ := (hsub.and hsmall).exists
  refine ⟨r, hr, hrA, ?_⟩
  rwa [Measure.restrict_restrict (isOpen_cube r x₀).measurableSet,
    inter_eq_left.2 hrA] at hrη






theorem meps_le_add [NeZero N] {p : ℝ} {f : Sp N → Mat m N → Rl l → ℝ≥0∞}
    {A : Set (Sp N)} (hAo : IsOpen A) (hAne : A.Nonempty) (hAfin : volume A ≠ ⊤)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ x ∈ A, ∀ (ξ : Mat m N) (v : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖v‖)) ≤ f x ξ v ∧
      f x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : AEStronglyMeasurable F (volume.restrict A)) (a b : Rl l) :
    meps (ENNReal.ofReal p) f F a A ≤
      meps (ENNReal.ofReal p) f F b A + ENNReal.ofReal (C * ‖a - b‖) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun η hη hfin => ?_
  set E := meps (ENNReal.ofReal p) f F b A with hE_def
  have hEtop : E ≠ ⊤ := (lt_of_le_of_lt le_self_add hfin).ne
  have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.2 hη.ne')
  -- a nearly optimal competitor for the mass `b`
  have hlt : E < E + (η : ℝ≥0∞) / 2 := ENNReal.lt_add_right hEtop hη2.ne'
  obtain ⟨φg, hφ, g, hg, hgb, hJ⟩ : ∃ φg ∈ (W1p0 (ENNReal.ofReal p) A :
      Set ((Sp N → Tgt m) × (Sp N → Mat m N))), ∃ g : Sp N → Rl l, IntegrableOn g A ∧
      ∫ x in A, g x = b ∧ ∫⁻ x in A, f x (F x + φg.2 x) (g x) < E + (η : ℝ≥0∞) / 2 := by
    have h := hlt
    conv_lhs at h => rw [hE_def, meps]
    simp only [iInf_lt_iff] at h
    obtain ⟨φg, hφ, g, hg, hgb, hJ⟩ := h
    exact ⟨φg, hφ, g, hg, hgb, hJ⟩
  set ψ : Sp N → Mat m N := fun x => F x + φg.2 x with hψ_def
  set J := ∫⁻ x in A, f x (ψ x) (g x) with hJ_def
  have hJtop : J ≠ ⊤ := (hJ.trans (ENNReal.add_lt_top.2 ⟨hEtop.lt_top,
    ENNReal.div_lt_top ENNReal.coe_ne_top two_ne_zero⟩)).ne
  -- the dominating function `h = C (1 + |ψ|ᵖ + |g|)` has finite integral on `A`
  have hψm : AEStronglyMeasurable ψ (volume.restrict A) :=
    hF.add (hφ.2.2.1.aestronglyMeasurable.restrict)
  set h : Sp N → ℝ≥0∞ := fun x => ENNReal.ofReal (C * (1 + ‖ψ x‖ ^ p + ‖g x‖)) with hh_def
  have hpsi : ∫⁻ x in A, ENNReal.ofReal (‖ψ x‖ ^ p) ≠ ⊤ := by
    have hle : ENNReal.ofReal c * ∫⁻ x in A, ENNReal.ofReal (‖ψ x‖ ^ p) ≤ J := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hAo.measurableSet fun x hx => ?_
      rw [← ENNReal.ofReal_mul hc.le]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hgr x hx (ψ x) (g x)).1
      nlinarith [norm_nonneg (g x), Real.rpow_nonneg (norm_nonneg (ψ x)) p]
    intro htop
    rw [htop, ENNReal.mul_top (by simpa using hc)] at hle
    exact hJtop (top_le_iff.1 hle)
  have hgfin : ∫⁻ x in A, ENNReal.ofReal ‖g x‖ ≠ ⊤ := by
    simp_rw [ofReal_norm]
    exact hg.2.ne
  have hhfin : ∫⁻ x in A, h x ≠ ⊤ := by
    have hpt : ∀ x, h x = ENNReal.ofReal C *
        (1 + ENNReal.ofReal (‖ψ x‖ ^ p) + ENNReal.ofReal ‖g x‖) := by
      intro x
      change ENNReal.ofReal (C * (1 + ‖ψ x‖ ^ p + ‖g x‖)) = _
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (norm_nonneg _),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hm1 : AEMeasurable (fun x => 1 + ENNReal.ofReal (‖ψ x‖ ^ p)) (volume.restrict A) :=
      aemeasurable_const.add ((hψm.norm.aemeasurable.pow_const p).ennreal_ofReal)
    rw [lintegral_add_left' hm1, lintegral_add_left' aemeasurable_const]
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hAfin, hpsi⟩, hgfin⟩
  -- a small cube where the mass is corrected
  obtain ⟨x₀, hx₀⟩ := hAne
  obtain ⟨r, hr, hrA, hrη⟩ := exists_small_cube hAo hx₀ hhfin hη2
  set B := cube r x₀ with hB_def
  have hBm : MeasurableSet B := (isOpen_cube r x₀).measurableSet
  have hBvol : volume B = ENNReal.ofReal r ^ N := volume_cube r x₀
  have hBpos : 0 < (volume B).toReal := by
    rw [hBvol, ← ENNReal.ofReal_pow hr.le, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hBtop : volume B ≠ ⊤ := by rw [hBvol]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  set cv : Rl l := ((volume B).toReal)⁻¹ • (a - b) with hcv_def
  set g' : Sp N → Rl l := fun x => g x + B.indicator (fun _ => cv) x with hg'_def
  have hind : IntegrableOn (B.indicator fun _ => cv) A :=
    (integrable_indicator_iff hBm).2 (integrableOn_const hBtop) |>.integrableOn
  have hg' : IntegrableOn g' A := hg.add hind
  have hg'a : ∫ x in A, g' x = a := by
    rw [hg'_def, integral_add hg hind, hgb, setIntegral_indicator hBm, inter_eq_right.2 hrA,
      setIntegral_const, measureReal_def, hcv_def, smul_smul, mul_inv_cancel₀ hBpos.ne', one_smul]
    abel
  -- the energy of the corrected competitor
  have hJ' : ∫⁻ x in A, f x (ψ x) (g' x) ≤ J + (∫⁻ x in B, h x) + ENNReal.ofReal (C * ‖a - b‖) := by
    have hsplit : A = (A \ B) ∪ B := (sdiff_union_of_subset hrA).symm
    rw [hsplit, lintegral_union hBm disjoint_sdiff_left, add_assoc]
    gcongr
    · calc ∫⁻ x in A \ B, f x (ψ x) (g' x) = ∫⁻ x in A \ B, f x (ψ x) (g x) := by
            refine setLIntegral_congr_fun (hAo.measurableSet.diff hBm) fun x hx => ?_
            simp [hg'_def, indicator_of_notMem hx.2]
        _ ≤ J := lintegral_mono_set sdiff_subset
    · calc ∫⁻ x in B, f x (ψ x) (g' x)
            ≤ ∫⁻ x in B, (h x + ENNReal.ofReal (C * ‖cv‖)) := by
            refine setLIntegral_mono' hBm fun x hx => ?_
            have hg'x : g' x = g x + cv := by simp [hg'_def, indicator_of_mem hx]
            rw [hg'x, hh_def, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine (hgr x (hrA hx) (ψ x) (g x + cv)).2.trans (ENNReal.ofReal_le_ofReal ?_)
            nlinarith [norm_add_le (g x) cv]
        _ = (∫⁻ x in B, h x) + ENNReal.ofReal (C * ‖a - b‖) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            congr 1
            rw [hcv_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hBpos,
              ← ENNReal.ofReal_toReal hBtop, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [ENNReal.toReal_ofReal hBpos.le]
            field_simp
  -- conclusion
  calc meps (ENNReal.ofReal p) f F a A ≤ ∫⁻ x in A, f x (ψ x) (g' x) := by
        refine (iInf₂_le φg hφ).trans ?_
        refine (iInf_le _ g').trans ?_
        refine (iInf_le _ hg').trans ?_
        exact iInf_le _ hg'a
    _ ≤ J + (∫⁻ x in B, h x) + ENNReal.ofReal (C * ‖a - b‖) := hJ'
    _ ≤ (E + (η : ℝ≥0∞) / 2) + (η : ℝ≥0∞) / 2 + ENNReal.ofReal (C * ‖a - b‖) := by
        gcongr
    _ = E + ENNReal.ofReal (C * ‖a - b‖) + η := by
        rw [add_assoc E, ENNReal.add_halves, add_right_comm]






























































































































































theorem localization_measure [NeZero N] {p : ℝ} {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞}
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ ε > 0, ∀ x ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖v‖)) ≤ fε ε x ξ v ∧
      fε ε x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    (σ : Measure (Sp N)) (ν : VectorMeasure (Sp N) (Rl l)) (F : ℝ → Sp N → Mat m N)
    (hF : ∀ ρ, AEStronglyMeasurable (F ρ) volume) {x : Sp N} (hx : x ∈ Ω)
    (hσ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤) (d : Rl l)
    (hd : Tendsto (fun ρ => ‖d - ((σ (cube ρ x)).toReal)⁻¹ • ν (cube ρ x)‖) (𝓝[>] 0) (𝓝 0)) :
    ∃ e : ℝ → ℝ≥0∞, Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0,
      meps (ENNReal.ofReal p) (fε ε) (F ρ) ((σ (cube ρ x)).toReal • d) (cube ρ x) /
          σ (cube ρ x) ≤
        meps (ENNReal.ofReal p) (fε ε) (F ρ) (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x) + e ρ ∧
      meps (ENNReal.ofReal p) (fε ε) (F ρ) (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x) ≤
        meps (ENNReal.ofReal p) (fε ε) (F ρ) ((σ (cube ρ x)).toReal • d) (cube ρ x) /
          σ (cube ρ x) + e ρ := by
  set e : ℝ → ℝ≥0∞ := fun ρ =>
    ENNReal.ofReal (C * ‖d - ((σ (cube ρ x)).toReal)⁻¹ • ν (cube ρ x)‖) with he_def
  refine ⟨e, ?_, ?_⟩
  · have h : Tendsto (fun ρ => C * ‖d - ((σ (cube ρ x)).toReal)⁻¹ • ν (cube ρ x)‖)
        (𝓝[>] 0) (𝓝 0) := by simpa using hd.const_mul C
    simpa [he_def] using (ENNReal.tendsto_ofReal h)
  -- eventually the cube lies in `Ω`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo x hx
  have hsub : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ cube ρ x ⊆ Ω := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 2 * r :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hlt] with ρ hρ hρ2
    refine ⟨hρ, ?_⟩
    rw [cube_eq_ball hρ]
    exact (Metric.ball_subset_ball (by linarith)).trans hball
  filter_upwards [hsub, hσ] with ρ ⟨hρ, hQΩ⟩ ⟨hσpos, hσfin⟩ ε hε
  set Q := cube ρ x with hQ_def
  have hQo : IsOpen Q := isOpen_cube ρ x
  have hQne : Q.Nonempty := ⟨x, by
    change x ∈ cube ρ x
    rw [cube_eq_ball hρ]; exact Metric.mem_ball_self (by linarith)⟩
  have hQfin : volume Q ≠ ⊤ := by
    rw [hQ_def, volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hgrQ : ∀ y ∈ Q, ∀ (ξ : Mat m N) (v : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖v‖)) ≤ fε ε y ξ v ∧
      fε ε y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)) :=
    fun y hy => hgr ε hε y (hQΩ hy)
  set t := (σ Q).toReal with ht_def
  have htpos : 0 < t := ENNReal.toReal_pos hσpos.ne' hσfin
  have hσQ : σ Q = ENNReal.ofReal t := (ENNReal.ofReal_toReal hσfin).symm
  -- the error term after division by `σ(Q)`
  have herr : ∀ u v : Rl l, (u = t • d ∧ v = ν Q ∨ u = ν Q ∧ v = t • d) →
      ENNReal.ofReal (C * ‖u - v‖) / σ Q = e ρ := by
    intro u v huv
    have hnorm : ‖u - v‖ = t * ‖d - t⁻¹ • ν Q‖ := by
      have hk : t • d - ν Q = t • (d - t⁻¹ • ν Q) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      · rw [norm_sub_rev, hk, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    rw [hσQ, hnorm, ← ENNReal.ofReal_div_of_pos htpos]
    congr 1
    field_simp
    rfl
  constructor
  · calc _ ≤ (meps (ENNReal.ofReal p) (fε ε) (F ρ) (ν Q) Q +
            ENNReal.ofReal (C * ‖t • d - ν Q‖)) / σ Q := by
          gcongr
          exact meps_le_add hQo hQne hQfin hc hC hgrQ (hF ρ).restrict _ _
      _ = _ := by rw [ENNReal.add_div, herr _ _ (Or.inl ⟨rfl, rfl⟩)]
  · calc _ ≤ (meps (ENNReal.ofReal p) (fε ε) (F ρ) (t • d) Q +
            ENNReal.ofReal (C * ‖ν Q - t • d‖)) / σ Q := by
          gcongr
          exact meps_le_add hQo hQne hQfin hc hC hgrQ (hF ρ).restrict _ _
      _ = _ := by rw [ENNReal.add_div, herr _ _ (Or.inr ⟨rfl, rfl⟩)]

end Soboxmeasures


end BenBelgacemBennequin
