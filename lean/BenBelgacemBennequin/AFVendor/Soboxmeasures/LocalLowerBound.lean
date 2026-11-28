import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.LocalUpperBoundAE

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/











































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}

section Density

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

theorem enorm_pair_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] G) (a : E) (b : F) : ‖B a b‖ₑ ≤ ‖B‖ₑ * ‖a‖ₑ * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (B.le_opNorm₂ a b)

theorem ae_pair_congr {g : Sp N → Rl l} (hg : Integrable g) (B : E →L[ℝ] Rl l →L[ℝ] G)
    {f f' : Sp N → E} (h : f =ᵐ[(volume.withDensityᵥ g).variation] f') :
    (fun x => B (f x) (g x)) =ᵐ[volume] fun x => B (f' x) (g x) := by
  rw [Measure.variation_withDensityᵥ hg, Filter.EventuallyEq,
    ae_withDensity_iff' hg.aestronglyMeasurable.enorm] at h
  filter_upwards [h] with x hx
  by_cases hgx : g x = 0
  · simp [hgx]
  · rw [hx (by simpa using hgx)]

theorem integrable_pair {g : Sp N → Rl l} (hg : Integrable g) (B : E →L[ℝ] Rl l →L[ℝ] G)
    {f : Sp N → E} (hf : Integrable f (volume.withDensityᵥ g).variation) :
    Integrable (fun x => B (f x) (g x)) := by
  have hw := Measure.variation_withDensityᵥ hg
  set f' := hf.1.mk f
  have hff' := hf.1.ae_eq_mk
  refine (Integrable.congr ?_ (ae_pair_congr hg B hff').symm)
  refine ⟨(B.continuous₂.comp_aestronglyMeasurable₂
    hf.1.stronglyMeasurable_mk.aestronglyMeasurable hg.aestronglyMeasurable), ?_⟩
  have hfi : Integrable f' (volume.withDensity fun x => ‖g x‖ₑ) := by
    rw [← hw]; exact hf.congr hff'
  have h2 : ∫⁻ x, ‖f' x‖ₑ ∂(volume.withDensity fun x => ‖g x‖ₑ) =
      ∫⁻ x, ‖g x‖ₑ * ‖f' x‖ₑ := lintegral_withDensity_eq_lintegral_mul₀
    hg.aestronglyMeasurable.enorm hf.1.stronglyMeasurable_mk.aestronglyMeasurable.enorm
  calc ∫⁻ x, ‖B (f' x) (g x)‖ₑ ≤ ∫⁻ x, ‖B‖ₑ * (‖g x‖ₑ * ‖f' x‖ₑ) := by
        refine lintegral_mono fun x => ?_
        calc ‖B (f' x) (g x)‖ₑ ≤ ‖B‖ₑ * ‖f' x‖ₑ * ‖g x‖ₑ := enorm_pair_le B _ _
          _ = _ := by ring
    _ = ‖B‖ₑ * ∫⁻ x, ‖g x‖ₑ * ‖f' x‖ₑ := lintegral_const_mul' _ _ enorm_ne_top
    _ < ⊤ := by
        rw [← h2]; exact ENNReal.mul_lt_top enorm_lt_top hfi.2


theorem integral_withDensityᵥ_eq [CompleteSpace G] {g : Sp N → Rl l} (hg : Integrable g)
    (B : E →L[ℝ] Rl l →L[ℝ] G) {f : Sp N → E}
    (hf : Integrable f (volume.withDensityᵥ g).variation) :
    ∫ᵛ x, f x ∂[B; volume.withDensityᵥ g] = ∫ x, B (f x) (g x) := by
  set ν := volume.withDensityᵥ g with hν_def
  have := isFiniteMeasure_variation ν
  have hw := Measure.variation_withDensityᵥ hg
  refine Integrable.induction (μ := ν.variation)
    (fun f => ∫ᵛ x, f x ∂[B; ν] = ∫ x, B (f x) (g x)) ?_ ?_ ?_ ?_ hf
  · intro c s hs _
    rw [VectorMeasure.integral_indicator_const _ hs, hν_def, withDensityᵥ_apply hg hs,
      ← (B c).integral_comp_comm hg.integrableOn, ← integral_indicator hs]
    congr 1
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f₁ f₂ _ h₁ h₂ e₁ e₂
    rw [VectorMeasure.integral_add h₁ h₂, e₁, e₂, ← integral_add (integrable_pair hg B h₁)
      (integrable_pair hg B h₂)]
    congr 1
    ext x
    simp
  · refine isClosed_eq (VectorMeasure.continuous_integral (B := B)) ?_
    refine LipschitzWith.continuous (K := ‖B‖₊) (LipschitzWith.of_dist_le_mul fun f₁ f₂ => ?_)
    have h₁ := integrable_pair hg B (L1.integrable_coeFn f₁)
    have h₂ := integrable_pair hg B (L1.integrable_coeFn f₂)
    rw [dist_eq_norm, ← integral_sub h₁ h₂, L1.dist_def]
    have hsub := (L1.integrable_coeFn f₁).sub (L1.integrable_coeFn f₂)
    have hint := integrable_pair hg B hsub
    set d := fun x => (f₁ : Sp N → E) x - (f₂ : Sp N → E) x with hd_def
    have heq : (fun x => B ((f₁ : Sp N → E) x) (g x) - B ((f₂ : Sp N → E) x) (g x)) =
        fun x => B (d x) (g x) := by
      ext x; simp [hd_def]
    rw [heq]
    calc ‖∫ x, B (d x) (g x)‖ ≤ ∫ x, ‖B (d x) (g x)‖ := norm_integral_le_integral_norm _
      _ = (∫⁻ x, ‖B (d x) (g x)‖ₑ).toReal := integral_norm_eq_lintegral_enorm hint.1
      _ ≤ (‖B‖ₑ * ∫⁻ x, edist ((f₁ : Sp N → E) x) ((f₂ : Sp N → E) x) ∂ν.variation).toReal := by
          refine ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top ?_) ?_
          · exact (lintegral_edist_lt_top (L1.integrable_coeFn f₁) (L1.integrable_coeFn f₂)).ne
          · calc ∫⁻ x, ‖B (d x) (g x)‖ₑ
                ≤ ∫⁻ x, ‖B‖ₑ * (‖g x‖ₑ * edist ((f₁ : Sp N → E) x) ((f₂ : Sp N → E) x)) := by
                  refine lintegral_mono fun x => ?_
                  rw [edist_eq_enorm_sub]
                  calc ‖B (d x) (g x)‖ₑ ≤ ‖B‖ₑ * ‖d x‖ₑ * ‖g x‖ₑ := enorm_pair_le B _ _
                    _ = _ := by rw [hd_def]; ring
              _ = ‖B‖ₑ * ∫⁻ x, ‖g x‖ₑ * edist ((f₁ : Sp N → E) x) ((f₂ : Sp N → E) x) :=
                  lintegral_const_mul' _ _ enorm_ne_top
              _ = _ := by
                  have key : ∀ e : Sp N → ℝ≥0∞, AEMeasurable e volume →
                      ∫⁻ x, e x ∂ν.variation = ∫⁻ x, ‖g x‖ₑ * e x := fun e he => by
                    rw [hν_def, hw, lintegral_withDensity_eq_lintegral_mul₀
                      hg.aestronglyMeasurable.enorm he]
                    rfl
                  rw [key _ ((Lp.stronglyMeasurable f₁).edist
                    (Lp.stronglyMeasurable f₂)).measurable.aemeasurable]
      _ = ↑‖B‖₊ * (∫⁻ x, edist ((f₁ : Sp N → E) x) ((f₂ : Sp N → E) x) ∂ν.variation).toReal := by
          rw [ENNReal.toReal_mul]; rfl
  · intro f₁ f₂ hff h₁ e₁
    rw [← VectorMeasure.integral_congr_ae hff, e₁]
    exact integral_congr_ae (ae_pair_congr hg B hff)

end Density


theorem W1p0.mono {p : ℝ≥0∞} {U V : Set (Sp N)} (hUV : U ⊆ V)
    {φ : (Sp N → Tgt m) × (Sp N → Mat m N)} (h : φ ∈ W1p0 p U) : φ ∈ W1p0 p V :=
  ⟨fun y hy => h.1 y fun h' => hy (hUV h'), h.2⟩













theorem integrable_smul_of_abs_le_one {g : Sp N → Rl l} (hg : Integrable g) {c : Sp N → ℝ}
    (hc : Continuous c) (h : ∀ y, |c y| ≤ 1) : Integrable (fun y => c y • g y) :=
  hg.norm.mono' (hc.aestronglyMeasurable.smul hg.1) (ae_of_all _ fun y => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (h y))







theorem meps_le_cutoff_lower [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (v : W1p N m (ENNReal.ofReal p) Ω)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ y ∈ Ω, ∀ (ξ : Mat m N) (w : Rl l), f y ξ w ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖w‖)))
    {g : Sp N → Rl l} (hg : Integrable g) (a : Tgt m) (A : Mat m N) (x : Sp N) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ) (hΩx : closedBall x (ρ / 2) ⊆ Ω) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (cutoff ht (t * ρ) x) y‖ ≤ K) :
    meps (ENNReal.ofReal p) f (fun _ => A) (∫ y, cutoff ht (t * ρ) x y • g y) (cube ρ x) ≤
      (∫⁻ y in cube (t * ρ) x, f y (v.grad y) (g y)) + ENNReal.ofReal C *
        ((∫⁻ y in cube ρ x \ cube (t ^ 2 * ρ) x, (1 + 4 ^ (p - 1) * (‖A‖ₑ ^ p +
          ENNReal.ofReal K ^ p * ‖v.toFun y - affineMap a A x y‖ₑ ^ p))) +
        ∫⁻ y in cube (t * ρ) x \ cube (t ^ 2 * ρ) x, (4 ^ (p - 1) * ‖v.grad y‖ₑ ^ p + ‖g y‖ₑ)) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have hR : 0 < t * ρ := mul_pos ht.1 hρ
  have ht2 : t ^ 2 * ρ = t * (t * ρ) := by ring
  have hRρ : t * ρ < ρ := by nlinarith [ht.2]
  have hrR : t ^ 2 * ρ < t * ρ := by rw [ht2]; nlinarith [ht.2, ht.1]
  have hRsub : cube (t * ρ) x ⊆ cube ρ x := SubaddCube.cube_subset_cube hRρ.le x
  have hrsub : cube (t ^ 2 * ρ) x ⊆ cube (t * ρ) x := SubaddCube.cube_subset_cube hrR.le x
  have hρΩ : cube ρ x ⊆ Ω := by
    rw [cube_eq_ball hρ]; exact ball_subset_closedBall.trans hΩx
  set c := cutoff ht (t * ρ) x with hc_def
  set ℓ := affineMap a A x with hℓ_def
  set ann := cube ρ x \ cube (t ^ 2 * ρ) x with hann_def
  have hannm : MeasurableSet ann :=
    (isOpen_cube ρ x).measurableSet.diff (isOpen_cube _ x).measurableSet
  have hcut := cutoff_sub_affine_mem_W1p0 hΩo hΩb v a A x ht hR x
    ((closedBall_subset_closedBall (by linarith)).trans hΩx)
  have hψ := W1p0.mono hRsub hcut
  have hc0 : ∀ y, 0 ≤ c y := fun y => cutoff_nonneg ht _ x y
  have hc1 : ∀ y, c y ≤ 1 := fun y => cutoff_le_one ht _ x y
  have hcc : Continuous c := (contDiff_cutoff ht _ x).continuous
  have hcab : ∀ y, |c y| ≤ 1 := fun y => by rw [abs_of_nonneg (hc0 y)]; exact hc1 y
  have hcout : ∀ y ∉ cube (t * ρ) x, c y = 0 := fun y hy => cutoff_eq_zero ht hR x hy
  set gs : Sp N → Rl l := fun y => c y • g y with hgs_def
  have hgsi : Integrable gs := integrable_smul_of_abs_le_one hg hcc hcab
  have hgss : ∫ y in cube ρ x, gs y = ∫ y, gs y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    simp [hgs_def, hcout y fun h => hy (hRsub h)]
  set ψ : (Sp N → Tgt m) × (Sp N → Mat m N) :=
    ((fun y => c y • (v.toFun y - ℓ y)),
      (fun y => c y • (v.grad y - A) + (fderiv ℝ c y).smulRight (v.toFun y - ℓ y))) with hψ_def
  simp only [meps]
  refine (iInf₂_le ψ hψ).trans ((iInf_le _ gs).trans ((iInf_le _ hgsi.integrableOn).trans
    ((iInf_le _ hgss).trans ?_)))
  have hsplit : ∀ F : Sp N → ℝ≥0∞, ∫⁻ y in cube ρ x, F y =
      (∫⁻ y in cube (t ^ 2 * ρ) x, F y) + ∫⁻ y in ann, F y := fun F => by
    rw [← lintegral_union hannm disjoint_sdiff_right,
      union_sdiff_cancel (hrsub.trans hRsub)]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · -- on `Q_{t²ρ}(x)`: `φ = 1`, `∇φ = 0`
    refine le_trans (le_of_eq (setLIntegral_congr_fun (isOpen_cube _ x).measurableSet
      fun y hy => ?_)) (lintegral_mono_set hrsub)
    have hyR : y ∈ cube (t * (t * ρ)) x := by rwa [← ht2]
    have hc1y : c y = 1 := cutoff_eq_one ht hR x hyR
    have hev : c =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_cube _ x).mem_nhds hy] with z hz
      exact cutoff_eq_one ht hR x (by rwa [← ht2])
    have hdc : fderiv ℝ c y = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply _
    have heq : A + ψ.2 y = v.grad y := by
      simp only [hψ_def, hc1y, hdc, one_smul, ContinuousLinearMap.zero_smulRight, add_zero]
      abel
    rw [heq]
    simp only [hgs_def, hc1y, one_smul]
  · -- on the annulus `Q_ρ ∖ Q_{t²ρ}`
    set q : ℝ := p - 1 with hq_def
    set F1 : Sp N → ℝ≥0∞ := fun y => 1 + 4 ^ q * (‖A‖ₑ ^ p +
      ENNReal.ofReal K ^ p * ‖v.toFun y - ℓ y‖ₑ ^ p) with hF1_def
    set H : Sp N → ℝ≥0∞ := fun y => 4 ^ q * ‖v.grad y‖ₑ ^ p + ‖g y‖ₑ with hH_def
    have hpt : ∀ y ∈ ann, f y (A + ψ.2 y) (gs y) ≤
        ENNReal.ofReal C * (F1 y + (cube (t * ρ) x).indicator H y) := by
      intro y hy
      set w := v.toFun y - ℓ y with hw_def
      have hξ : A + ψ.2 y = c y • v.grad y + (1 - c y) • A +
          (fderiv ℝ c y).smulRight w := by
        simp only [hψ_def]
        module
      have hnorm : ‖A + ψ.2 y‖ ≤ c y * ‖v.grad y‖ + ‖A‖ + K * ‖w‖ := by
        rw [hξ]
        calc ‖c y • v.grad y + (1 - c y) • A + (fderiv ℝ c y).smulRight w‖
            ≤ ‖c y • v.grad y‖ + ‖(1 - c y) • A‖ + ‖(fderiv ℝ c y).smulRight w‖ :=
              (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ ≤ c y * ‖v.grad y‖ + ‖A‖ + K * ‖w‖ := by
              rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc0 y),
                abs_of_nonneg (by linarith [hc1 y])]
              gcongr
              · nlinarith [norm_nonneg A, hc0 y]
              · exact hK y
      have henorm : ‖A + ψ.2 y‖ₑ ≤ ENNReal.ofReal (c y) * ‖v.grad y‖ₑ + ‖A‖ₑ +
          ENNReal.ofReal K * ‖w‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (hc0 y),
          ← ENNReal.ofReal_add (mul_nonneg (hc0 y) (norm_nonneg _)) (norm_nonneg _),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hc0 y) (norm_nonneg _)) (norm_nonneg _))
            (mul_nonneg hK0 (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hnorm
      have hX : (ENNReal.ofReal (c y) * ‖v.grad y‖ₑ) ^ p ≤
          (cube (t * ρ) x).indicator (fun y => ‖v.grad y‖ₑ ^ p) y := by
        by_cases hyR : y ∈ cube (t * ρ) x
        · rw [indicator_of_mem hyR, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          refine mul_le_of_le_one_left' (ENNReal.rpow_le_one ?_ hp0.le)
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hc1 y)
        · rw [hcout y hyR, ENNReal.ofReal_zero, zero_mul, ENNReal.zero_rpow_of_pos hp0]
          exact bot_le
      have hG : ‖gs y‖ₑ ≤ (cube (t * ρ) x).indicator (fun y => ‖g y‖ₑ) y := by
        by_cases hyR : y ∈ cube (t * ρ) x
        · rw [indicator_of_mem hyR, hgs_def]
          simp only
          rw [enorm_smul]
          refine mul_le_of_le_one_left' ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact hcab y)
        · simp [hgs_def, hcout y hyR]
      have hind : 4 ^ q * (cube (t * ρ) x).indicator (fun y => ‖v.grad y‖ₑ ^ p) y +
          (cube (t * ρ) x).indicator (fun y => ‖g y‖ₑ) y = (cube (t * ρ) x).indicator H y := by
        by_cases hyR : y ∈ cube (t * ρ) x
        · simp [indicator_of_mem hyR, hH_def]
        · simp [indicator_of_notMem hyR]
      calc f y (A + ψ.2 y) (gs y)
          ≤ ENNReal.ofReal (C * (1 + ‖A + ψ.2 y‖ ^ p + ‖gs y‖)) := hgr y (hρΩ hy.1) _ _
        _ = ENNReal.ofReal C * (1 + ‖A + ψ.2 y‖ₑ ^ p + ‖gs y‖ₑ) := by
            rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (norm_nonneg _),
              ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ofReal_norm,
              ofReal_norm_rpow hp0.le]
        _ ≤ ENNReal.ofReal C * (1 + 4 ^ q * ((ENNReal.ofReal (c y) * ‖v.grad y‖ₑ) ^ p +
            ‖A‖ₑ ^ p + ENNReal.ofReal K ^ p * ‖w‖ₑ ^ p) + ‖gs y‖ₑ) := by
            gcongr
            refine (ENNReal.rpow_le_rpow henorm hp0.le).trans ?_
            refine (ENNReal.add3_rpow_le hp1 _ _ _).trans (le_of_eq ?_)
            rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal K) _ hp0.le]
        _ = ENNReal.ofReal C * (F1 y + (4 ^ q * (ENNReal.ofReal (c y) * ‖v.grad y‖ₑ) ^ p +
            ‖gs y‖ₑ)) := by
            simp only [hF1_def, ← hw_def]
            ring
        _ ≤ ENNReal.ofReal C * (F1 y + (cube (t * ρ) x).indicator H y) := by
            rw [← hind]
            gcongr
    have hannΩ : ann ⊆ Ω := sdiff_subset.trans hρΩ
    have hHm : AEMeasurable H (volume.restrict ann) :=
      ((((v.memLp_grad.1.mono_measure (Measure.restrict_mono hannΩ le_rfl)).enorm).pow_const
        p).const_mul _).add hg.1.restrict.enorm
    have hindm : AEMeasurable ((cube (t * ρ) x).indicator H) (volume.restrict ann) :=
      hHm.indicator (isOpen_cube _ x).measurableSet
    have hset : cube (t * ρ) x ∩ ann = cube (t * ρ) x \ cube (t ^ 2 * ρ) x := by
      ext y
      simp only [hann_def, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, hRsub h1, h3⟩
    calc ∫⁻ y in ann, f y (A + ψ.2 y) (gs y)
        ≤ ∫⁻ y in ann, ENNReal.ofReal C * (F1 y + (cube (t * ρ) x).indicator H y) :=
          setLIntegral_mono' hannm hpt
      _ = ENNReal.ofReal C * ((∫⁻ y in ann, F1 y) +
            ∫⁻ y in cube (t * ρ) x \ cube (t ^ 2 * ρ) x, H y) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hindm,
            lintegral_indicator (isOpen_cube _ x).measurableSet,
            Measure.restrict_restrict (isOpen_cube _ x).measurableSet, hset]


theorem ENNReal.liminf_add_le' {ι : Type*} {F : Filter ι} [NeBot F] (u v : ι → ℝ≥0∞) :
    liminf (fun i => u i + v i) F ≤ liminf u F + limsup v F := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have hv : limsup v F ≠ ⊤ := fun h => by rw [h, add_top] at hlt; exact lt_irrefl _ hlt
  have hev : ∀ᶠ i in F, v i < limsup v F + ε :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv (by simpa using hε.ne'))
  calc liminf (fun i => u i + v i) F ≤ liminf (fun i => u i + (limsup v F + ε)) F :=
        liminf_le_liminf (hev.mono fun i hi => by gcongr)
    _ = liminf u F + (limsup v F + ε) :=
        liminf_add_const F u _ (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf u F + limsup v F + ε := by ring



theorem tendsto_integral_smulPair_of {ι : Type*} {L : Filter ι} {O : Set (Sp N)}
    {Λ : ι → VectorMeasure (Sp N) (Rl l)} {ν : VectorMeasure (Sp N) (Rl l)}
    (hw : ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun i => (Λ i).integral φ (innerSL ℝ)) L (𝓝 (ν.integral φ (innerSL ℝ))))
    {φ : Sp N → ℝ} (hφc : Continuous φ) (hφO : ∀ y ∉ O, φ y = 0) {K : ℝ}
    (hK : ∀ y, |φ y| ≤ K) :
    Tendsto (fun i => (Λ i).integral φ (smulPair l)) L (𝓝 (ν.integral φ (smulPair l))) := by
  set e := EuclideanSpace.equiv (Fin l) ℝ
  have hcomp : Tendsto (fun i => e ((Λ i).integral φ (smulPair l))) L
      (𝓝 (e (ν.integral φ (smulPair l)))) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have htest : IsTestFn O (fun y => φ y • EuclideanSpace.single i (1 : ℝ)) :=
      ⟨hφc.smul continuous_const, fun y hy => by simp [hφO y hy]⟩
    have h := hw _ htest
    have hL : ∀ μ : VectorMeasure (Sp N) (Rl l),
        e (μ.integral φ (smulPair l)) i =
          μ.integral (fun y => φ y • EuclideanSpace.single i (1 : ℝ)) (innerSL ℝ) :=
      fun μ => integral_smulPair_apply μ (integrable_of_bound μ hφc hK) i
    simp only [hL]
    exact h
  have h2 := (e.symm.continuous.tendsto _).comp hcomp
  simpa [Function.comp_def] using h2


theorem HasDensity.eq_withDensityᵥ {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l}
    (h : HasDensity ν g) : ν = volume.withDensityᵥ g :=
  VectorMeasure.ext fun s hs => by rw [withDensityᵥ_apply h.1 hs, h.2 s hs]


theorem HasDensity.integral_smulPair {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l}
    (h : HasDensity ν g) {φ : Sp N → ℝ} (hφc : Continuous φ) {K : ℝ} (hK : ∀ y, |φ y| ≤ K) :
    ν.integral φ (smulPair l) = ∫ y, φ y • g y := by
  have hi := integrable_of_bound ν hφc hK
  rw [h.eq_withDensityᵥ] at hi ⊢
  rw [integral_withDensityᵥ_eq h.1 (smulPair l) hi]
  rfl


theorem Ieps_eq_of_hasDensity {p : ℝ≥0∞} {Ω : Set (Sp N)} (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    (u : W1p N m p Ω) {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} (h : HasDensity ν g)
    (O : Set (Sp N)) : Ieps f u ν O = ∫⁻ x in O, f x (u.grad x) (g x) := by
  refine le_antisymm (iInf₂_le g h) (le_iInf₂ fun g' h' => le_of_eq ?_)
  have hgg : g =ᵐ[volume] g' := by
    refine h.1.ae_eq_of_withDensityᵥ_eq h'.1 ?_
    rw [← h.eq_withDensityᵥ, ← h'.eq_withDensityᵥ]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hgg] with x hx
  rw [hx]



noncomputable def gammaL (p c : ℝ) (A : Mat m N) (Θ : Measure (Sp N))
    (ν : VectorMeasure (Sp N) (Rl l)) : Measure (Sp N) :=
  (1 + 4 ^ (p - 1) * ‖A‖ₑ ^ p) • volume + (4 ^ (p - 1) * (ENNReal.ofReal c)⁻¹) • Θ + ν.variation



theorem annulus_test [NeZero N] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Sp N) :
    Continuous (fun y => cutoff ht ρ x y - cutoff ht (t ^ 2 * ρ) x y) ∧
    (∀ y, 0 ≤ cutoff ht ρ x y - cutoff ht (t ^ 2 * ρ) x y) ∧
    (∀ y, cutoff ht ρ x y - cutoff ht (t ^ 2 * ρ) x y ≤
      (cube ρ x \ cube (t ^ 3 * ρ) x).indicator (fun _ => (1 : ℝ)) y) ∧
    (∀ y ∈ cube (t * ρ) x \ cube (t ^ 2 * ρ) x,
      cutoff ht ρ x y - cutoff ht (t ^ 2 * ρ) x y = 1) := by
  have h2 : 0 < t ^ 2 * ρ := by have := ht.1; positivity
  have hR1 : t * ρ ≤ ρ := by nlinarith [ht.2, ht.1]
  have hR2 : t ^ 2 * ρ ≤ t * ρ := by nlinarith [ht.2, ht.1]
  have hR3 : t ^ 3 * ρ = t * (t ^ 2 * ρ) := by ring
  have hsub2 : cube (t ^ 2 * ρ) x ⊆ cube (t * ρ) x := SubaddCube.cube_subset_cube hR2 x
  have hsub1 : cube (t * ρ) x ⊆ cube ρ x := SubaddCube.cube_subset_cube hR1 x
  have hsub3 : cube (t ^ 3 * ρ) x ⊆ cube (t ^ 2 * ρ) x := by
    rw [hR3]; exact SubaddCube.cube_subset_cube (by nlinarith [ht.2, ht.1]) x
  refine ⟨(contDiff_cutoff ht ρ x).continuous.sub (contDiff_cutoff ht _ x).continuous,
    fun y => ?_, fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ cube (t ^ 2 * ρ) x
    · rw [cutoff_eq_one ht hρ x (hsub2 hy)]
      linarith [cutoff_le_one ht (t ^ 2 * ρ) x y]
    · rw [cutoff_eq_zero ht h2 x hy]
      linarith [cutoff_nonneg ht ρ x y]
  · by_cases hy : y ∈ cube ρ x \ cube (t ^ 3 * ρ) x
    · rw [indicator_of_mem hy]
      linarith [cutoff_le_one ht ρ x y, cutoff_nonneg ht (t ^ 2 * ρ) x y]
    · rw [indicator_of_notMem hy]
      rw [Set.mem_sdiff, not_and_or, not_not] at hy
      rcases hy with hy | hy
      · rw [cutoff_eq_zero ht hρ x hy, cutoff_eq_zero ht h2 x fun h => hy (hsub1 (hsub2 h))]
        norm_num
      · rw [cutoff_eq_one ht hρ x (hsub2 (hsub3 hy)),
          cutoff_eq_one ht h2 x (by rwa [← hR3])]
        norm_num
  · rw [cutoff_eq_one ht hρ x hy.1, cutoff_eq_zero ht h2 x hy.2]
    norm_num






theorem liminf_meps_div_le_lower [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {O : Set (Sp N)}
    (hOΩ : O ⊆ Ω) (f : ℕ → Sp N → Mat m N → Rl l → ℝ≥0∞) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ n, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (w : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖w‖)) ≤ f n y ξ w ∧
      f n y ξ w ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖w‖)))
    (u : W1p N m (ENNReal.ofReal p) Ω) (us : ℕ → W1p N m (ENNReal.ofReal p) Ω)
    (hu : Tendsto (fun n => ∫⁻ y in Ω, ‖(us n).toFun y - u.toFun y‖ₑ ^ p) atTop (𝓝 0))
    (ν : VectorMeasure (Sp N) (Rl l)) (νs : ℕ → VectorMeasure (Sp N) (Rl l))
    (g : ℕ → Sp N → Rl l) (hg : ∀ n, HasDensity (νs n) (g n))
    (hν : ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νs n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ))))
    (Θ : Measure (Sp N))
    (hΘ : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) * f n y ((us n).grad y) (g n y)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)))
    (σ : Measure (Sp N)) (a : Tgt m) (A : Mat m N) (x : Sp N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hOx : closedBall x (ρ / 2) ⊆ O) (hσ0 : σ (cube ρ x) ≠ 0) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (cutoff ht (t * ρ) x) y‖ ≤ K) :
    liminf (fun n => meps (ENNReal.ofReal p) (f n) (fun _ => A) (ν (cube ρ x)) (cube ρ x) /
        σ (cube ρ x)) atTop ≤
      liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ (cube ρ x)) atTop +
      ENNReal.ofReal C * (gammaL p c A Θ ν (cube ρ x \ cube (t ^ 3 * ρ) x) +
        4 ^ (p - 1) * 2 ^ (p - 1) * ENNReal.ofReal K ^ p *
          ∫⁻ y in cube ρ x, ‖u.toFun y - affineMap a A x y‖ₑ ^ p) / σ (cube ρ x) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  have := isFiniteMeasure_variation ν
  set q : ℝ := p - 1 with hq_def
  set Q := cube ρ x with hQ_def
  have hR : 0 < t * ρ := mul_pos ht.1 hρ
  have hr : 0 < t ^ 2 * ρ := by have := ht.1; positivity
  have ht2 : t ^ 2 * ρ = t * (t * ρ) := by ring
  have hR1 : t * ρ ≤ ρ := by nlinarith [ht.2, ht.1]
  have hR2 : t ^ 2 * ρ ≤ t * ρ := by nlinarith [ht.2, ht.1]
  have hR3 : t ^ 3 * ρ ≤ t ^ 2 * ρ := by nlinarith [ht.2, ht.1, sq_nonneg t]
  have hsub1 : cube (t * ρ) x ⊆ Q := SubaddCube.cube_subset_cube hR1 x
  have hsub2 : cube (t ^ 2 * ρ) x ⊆ cube (t * ρ) x := SubaddCube.cube_subset_cube hR2 x
  have hsub3 : cube (t ^ 3 * ρ) x ⊆ cube (t ^ 2 * ρ) x := SubaddCube.cube_subset_cube hR3 x
  have hQO : Q ⊆ O := by rw [hQ_def, cube_eq_ball hρ]; exact ball_subset_closedBall.trans hOx
  have hQΩ : Q ⊆ Ω := hQO.trans hOΩ
  have hΩx : closedBall x (ρ / 2) ⊆ Ω := hOx.trans hOΩ
  have hQm : MeasurableSet Q := (isOpen_cube ρ x).measurableSet
  have hQ2m : MeasurableSet (cube (t ^ 2 * ρ) x) := (isOpen_cube _ x).measurableSet
  have hxQ : x ∈ Q := by rw [hQ_def, cube_eq_ball hρ]; exact mem_ball_self (by linarith)
  have hQfin : volume Q ≠ ⊤ := volume_cube_ne_top ρ x
  -- the mass cut-off
  set c₁ := cutoff ht (t * ρ) x with hc₁_def
  have hc₁c : Continuous c₁ := (contDiff_cutoff ht _ x).continuous
  have hc₁0 : ∀ y, 0 ≤ c₁ y := fun y => cutoff_nonneg ht _ x y
  have hc₁1 : ∀ y, c₁ y ≤ 1 := fun y => cutoff_le_one ht _ x y
  have hc₁ab : ∀ y, |c₁ y| ≤ 1 := fun y => by rw [abs_of_nonneg (hc₁0 y)]; exact hc₁1 y
  have hc₁Q : ∀ y ∉ Q, c₁ y = 0 := fun y hy => cutoff_eq_zero ht hR x fun h => hy (hsub1 h)
  have hc₁O : ∀ y ∉ O, c₁ y = 0 := fun y hy => hc₁Q y fun h => hy (hQO h)
  have hc₁Q2 : ∀ y ∈ cube (t ^ 2 * ρ) x, c₁ y = 1 := fun y hy =>
    cutoff_eq_one ht hR x (by rwa [← ht2])
  set bn : ℕ → Rl l := fun n => (νs n).integral c₁ (smulPair l) with hbn_def
  set B : Rl l := ν.integral c₁ (smulPair l) with hB_def
  have hbn : Tendsto bn atTop (𝓝 B) := tendsto_integral_smulPair_of hν hc₁c hc₁O hc₁ab
  have hbn_eq : ∀ n, bn n = ∫ y, c₁ y • g n y := fun n => (hg n).integral_smulPair hc₁c hc₁ab
  have hD : ‖ν Q - B‖ ≤ (ν.variation (Q \ cube (t ^ 2 * ρ) x)).toReal :=
    norm_sub_integral_le ν hQm hQ2m hc₁c hc₁0 hc₁1 hc₁Q hc₁Q2
  -- the test function of `Θ`
  obtain ⟨hψc, hψ0, hψ1, hψann⟩ := annulus_test ht hρ x
  set ψ : Sp N → ℝ := fun y => cutoff ht ρ x y - cutoff ht (t ^ 2 * ρ) x y with hψ_def
  have hψO : ∀ y ∉ O, ψ y = 0 := fun y hy => by
    have h := hψ1 y
    rw [indicator_of_notMem fun h' => hy (hQO h'.1)] at h
    exact le_antisymm h (hψ0 y)
  -- the error terms
  set ℓ := affineMap a A x with hℓ_def
  set Q₂ := cube (t ^ 2 * ρ) x with hQ₂_def
  set Q₃ := cube (t ^ 3 * ρ) x with hQ₃_def
  set J : ℝ≥0∞ := ∫⁻ y in Q, ‖u.toFun y - ℓ y‖ₑ ^ p with hJ_def
  set kK : ℝ≥0∞ := 4 ^ q * 2 ^ q * ENNReal.ofReal K ^ p with hkK_def
  set c1 : ℝ≥0∞ := 1 + 4 ^ q * ‖A‖ₑ ^ p with hc1_def
  set ci : ℝ≥0∞ := 4 ^ q * (ENNReal.ofReal c)⁻¹ with hci_def
  set Fn : ℕ → ℝ≥0∞ := fun n => ∫⁻ y in Q, ‖(us n).toFun y - u.toFun y‖ₑ ^ p with hFn_def
  set Tn : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ y in O, ENNReal.ofReal (ψ y) * f n y ((us n).grad y) (g n y) with hTn_def
  set Tinf : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (ψ y) ∂Θ with hTinf_def
  set R : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal C * (c1 * volume (Q \ Q₂) + kK * (Fn n + J) +
    ci * Tn n) + ENNReal.ofReal (C * ‖ν Q - bn n‖) with hR_def
  set Rinf : ℝ≥0∞ := ENNReal.ofReal C * (c1 * volume (Q \ Q₂) + kK * (0 + J) + ci * Tinf) +
    ENNReal.ofReal (C * ‖ν Q - B‖) with hRinf_def
  have h4q : (1 : ℝ≥0∞) ≤ 4 ^ q :=
    calc (1 : ℝ≥0∞) = 4 ^ (0 : ℝ) := (ENNReal.rpow_zero).symm
      _ ≤ 4 ^ q := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4T : (4 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have h2T : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hkKT : kK ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top h4T h2T)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  have hciT : ci ≠ ⊤ := ENNReal.mul_ne_top h4T (ENNReal.inv_ne_top.2 (by simpa using hc))
  have hstep : ∀ n, meps (ENNReal.ofReal p) (f n) (fun _ => A) (ν Q) Q ≤
      Ieps (f n) (us n) (νs n) (cube (t * ρ) x) + R n := by
    intro n
    have h1 := meps_le_add (isOpen_cube ρ x) ⟨x, hxQ⟩ hQfin hc hC
      (fun y hy ξ w => hgr n y (hQΩ hy) ξ w) (F := fun _ => A) aestronglyMeasurable_const
      (ν Q) (bn n)
    have h2 := meps_le_cutoff_lower hΩo hΩb (us n) hC (fun y hy ξ w => (hgr n y hy ξ w).2)
      (hg n).1 a A x ht hρ hΩx hK0 hK
    rw [← hbn_eq n] at h2
    rw [Ieps_eq_of_hasDensity _ _ (hg n)]
    -- the bound on the annulus `Q_ρ ∖ Q_{t²ρ}`
    have hX1 : ∫⁻ y in Q \ Q₂, (1 + 4 ^ (p - 1) * (‖A‖ₑ ^ p +
        ENNReal.ofReal K ^ p * ‖(us n).toFun y - ℓ y‖ₑ ^ p)) ≤
        c1 * volume (Q \ Q₂) + kK * (Fn n + J) := by
      have hmF : AEMeasurable (fun y => ‖(us n).toFun y - u.toFun y‖ₑ ^ p)
          (volume.restrict (Q \ Q₂)) :=
        ((((us n).memLp.1.sub u.memLp.1).mono_measure
          (Measure.restrict_mono (sdiff_subset.trans hQΩ) le_rfl)).enorm).pow_const p
      have hpt : ∀ y, 1 + 4 ^ (p - 1) * (‖A‖ₑ ^ p +
          ENNReal.ofReal K ^ p * ‖(us n).toFun y - ℓ y‖ₑ ^ p) ≤
          c1 + kK * (‖(us n).toFun y - u.toFun y‖ₑ ^ p + ‖u.toFun y - ℓ y‖ₑ ^ p) := by
        intro y
        have he : ‖(us n).toFun y - ℓ y‖ₑ ≤
            ‖(us n).toFun y - u.toFun y‖ₑ + ‖u.toFun y - ℓ y‖ₑ := by
          calc ‖(us n).toFun y - ℓ y‖ₑ = ‖((us n).toFun y - u.toFun y) + (u.toFun y - ℓ y)‖ₑ := by
                congr 1; abel
            _ ≤ _ := enorm_add_le _ _
        have hp' : ‖(us n).toFun y - ℓ y‖ₑ ^ p ≤
            2 ^ q * (‖(us n).toFun y - u.toFun y‖ₑ ^ p + ‖u.toFun y - ℓ y‖ₑ ^ p) :=
          (ENNReal.rpow_le_rpow he hp0.le).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1)
        calc 1 + 4 ^ (p - 1) * (‖A‖ₑ ^ p + ENNReal.ofReal K ^ p * ‖(us n).toFun y - ℓ y‖ₑ ^ p)
            ≤ 1 + 4 ^ q * (‖A‖ₑ ^ p + ENNReal.ofReal K ^ p * (2 ^ q *
                (‖(us n).toFun y - u.toFun y‖ₑ ^ p + ‖u.toFun y - ℓ y‖ₑ ^ p))) := by gcongr
          _ = _ := by rw [hc1_def, hkK_def]; ring
      calc _ ≤ ∫⁻ y in Q \ Q₂, (c1 + kK * (‖(us n).toFun y - u.toFun y‖ₑ ^ p +
            ‖u.toFun y - ℓ y‖ₑ ^ p)) := lintegral_mono fun y => hpt y
        _ = c1 * volume (Q \ Q₂) + kK * ((∫⁻ y in Q \ Q₂, ‖(us n).toFun y - u.toFun y‖ₑ ^ p) +
            ∫⁻ y in Q \ Q₂, ‖u.toFun y - ℓ y‖ₑ ^ p) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ hkKT, lintegral_add_left' hmF]
        _ ≤ c1 * volume (Q \ Q₂) + kK * (Fn n + J) := by
          gcongr <;> exact lintegral_mono_set sdiff_subset
    have hX2 : ∫⁻ y in cube (t * ρ) x \ Q₂, (4 ^ (p - 1) * ‖(us n).grad y‖ₑ ^ p + ‖g n y‖ₑ) ≤
        ci * Tn n := by
      have hpt : ∀ y ∈ cube (t * ρ) x \ Q₂, 4 ^ (p - 1) * ‖(us n).grad y‖ₑ ^ p + ‖g n y‖ₑ ≤
          ci * (ENNReal.ofReal (ψ y) * f n y ((us n).grad y) (g n y)) := by
        intro y hy
        have hψy : ψ y = 1 := hψann y hy
        rw [hψy, ENNReal.ofReal_one, one_mul]
        have hco := (hgr n y (hQΩ (hsub1 hy.1)) ((us n).grad y) (g n y)).1
        rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
          (norm_nonneg _), ofReal_norm_rpow hp0.le, ofReal_norm] at hco
        have hcpos : ENNReal.ofReal c ≠ 0 := by simpa using hc
        have hle : ‖(us n).grad y‖ₑ ^ p + ‖g n y‖ₑ ≤
            (ENNReal.ofReal c)⁻¹ * f n y ((us n).grad y) (g n y) := by
          rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hcpos)
            (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hco
        calc 4 ^ (p - 1) * ‖(us n).grad y‖ₑ ^ p + ‖g n y‖ₑ
            ≤ 4 ^ q * (‖(us n).grad y‖ₑ ^ p + ‖g n y‖ₑ) := by
              rw [mul_add]; gcongr; exact le_mul_of_one_le_left' h4q
          _ ≤ 4 ^ q * ((ENNReal.ofReal c)⁻¹ * f n y ((us n).grad y) (g n y)) := by gcongr
          _ = ci * f n y ((us n).grad y) (g n y) := by rw [hci_def]; ring
      have hsubO : cube (t * ρ) x \ Q₂ ⊆ O := sdiff_subset.trans (hsub1.trans hQO)
      calc _ ≤ ∫⁻ y in cube (t * ρ) x \ Q₂,
            ci * (ENNReal.ofReal (ψ y) * f n y ((us n).grad y) (g n y)) :=
            setLIntegral_mono' ((isOpen_cube _ x).measurableSet.diff hQ2m) hpt
        _ ≤ ∫⁻ y in O, ci * (ENNReal.ofReal (ψ y) * f n y ((us n).grad y) (g n y)) :=
            lintegral_mono_set hsubO
        _ = ci * Tn n := lintegral_const_mul' _ _ hciT
    calc meps (ENNReal.ofReal p) (f n) (fun _ => A) (ν Q) Q
        ≤ meps (ENNReal.ofReal p) (f n) (fun _ => A) (bn n) Q +
            ENNReal.ofReal (C * ‖ν Q - bn n‖) := h1
      _ ≤ (∫⁻ y in cube (t * ρ) x, f n y ((us n).grad y) (g n y)) + ENNReal.ofReal C *
            ((c1 * volume (Q \ Q₂) + kK * (Fn n + J)) + ci * Tn n) +
            ENNReal.ofReal (C * ‖ν Q - bn n‖) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by rw [hR_def]; ring
  -- the limit `n → ∞`
  have hFn : Tendsto Fn atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
      fun n => lintegral_mono_set hQΩ
  have hTn : Tendsto Tn atTop (𝓝 Tinf) := hΘ ψ hψc hψO
  have hRn : Tendsto R atTop (𝓝 Rinf) := by
    have hm : Tendsto (fun n => ENNReal.ofReal (C * ‖ν Q - bn n‖)) atTop
        (𝓝 (ENNReal.ofReal (C * ‖ν Q - B‖))) :=
      ENNReal.tendsto_ofReal (((tendsto_const_nhds.sub hbn).norm).const_mul C)
    refine Tendsto.add (ENNReal.Tendsto.const_mul (Tendsto.add (Tendsto.add tendsto_const_nhds
      (ENNReal.Tendsto.const_mul (hFn.add tendsto_const_nhds) (Or.inr hkKT)))
      (ENNReal.Tendsto.const_mul hTn (Or.inr hciT))) (Or.inr ENNReal.ofReal_ne_top)) hm
  have hTinf : Tinf ≤ Θ (Q \ Q₃) := by
    calc Tinf ≤ ∫⁻ y, (Q \ Q₃).indicator 1 y ∂Θ := lintegral_mono fun y => by
          have h := hψ1 y
          by_cases hy : y ∈ Q \ Q₃
          · rw [indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one]
            rw [indicator_of_mem hy] at h
            exact ENNReal.ofReal_le_ofReal h
          · rw [indicator_of_notMem hy] at h
            rw [indicator_of_notMem hy, ENNReal.ofReal_eq_zero.2 h]
      _ = Θ (Q \ Q₃) := lintegral_indicator_one (hQm.diff (isOpen_cube _ x).measurableSet)
  have hRinf : Rinf ≤ ENNReal.ofReal C * (gammaL p c A Θ ν (Q \ Q₃) + kK * J) := by
    have hQ23 : Q \ Q₂ ⊆ Q \ Q₃ := sdiff_subset_sdiff le_rfl hsub3
    have hν' : ENNReal.ofReal (C * ‖ν Q - B‖) ≤ ENNReal.ofReal C * ν.variation (Q \ Q₃) := by
      rw [ENNReal.ofReal_mul hC]
      gcongr
      calc ENNReal.ofReal ‖ν Q - B‖ ≤ ENNReal.ofReal (ν.variation (Q \ Q₂)).toReal :=
            ENNReal.ofReal_le_ofReal hD
        _ = ν.variation (Q \ Q₂) := ENNReal.ofReal_toReal (measure_ne_top _ _)
        _ ≤ _ := measure_mono hQ23
    have hΓ : gammaL p c A Θ ν (Q \ Q₃) =
        c1 * volume (Q \ Q₃) + ci * Θ (Q \ Q₃) + ν.variation (Q \ Q₃) := by
      simp only [gammaL, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hc1_def, hci_def,
        hq_def]
    rw [hΓ]
    calc Rinf ≤ ENNReal.ofReal C * (c1 * volume (Q \ Q₃) + kK * J + ci * Θ (Q \ Q₃)) +
          ENNReal.ofReal C * ν.variation (Q \ Q₃) := by
          rw [hRinf_def, zero_add]
          gcongr
      _ = _ := by ring
  have hdiv : ∀ n, meps (ENNReal.ofReal p) (f n) (fun _ => A) (ν Q) Q / σ Q ≤
      Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ Q + R n / σ Q := fun n => by
    rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right (hstep n) _
  have hRσ : Tendsto (fun n => R n / σ Q) atTop (𝓝 (Rinf / σ Q)) :=
    ENNReal.Tendsto.div_const hRn (Or.inr hσ0)
  calc liminf (fun n => meps (ENNReal.ofReal p) (f n) (fun _ => A) (ν Q) Q / σ Q) atTop
      ≤ liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ Q + R n / σ Q) atTop :=
        liminf_le_liminf (Eventually.of_forall hdiv)
    _ ≤ liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ Q) atTop +
          limsup (fun n => R n / σ Q) atTop := ENNReal.liminf_add_le' _ _
    _ = liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ Q) atTop +
          Rinf / σ Q := by rw [hRσ.limsup_eq]
    _ ≤ _ := by gcongr

theorem tendsto_const_mul_nhdsGT {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ => s * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((continuous_const_mul s).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_Ioi.2 (mul_pos hs (mem_Ioi.1 hr))

theorem gammaL_cube_ne_top {p c : ℝ} (A : Mat m N) (Θ : Measure (Sp N)) [IsFiniteMeasure Θ]
    (ν : VectorMeasure (Sp N) (Rl l)) (hp : 1 ≤ p) (hc : 0 < c) (r : ℝ) (x : Sp N) :
    gammaL p c A Θ ν (cube r x) ≠ ⊤ := by
  have := isFiniteMeasure_variation ν
  simp only [gammaL, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_
    (volume_cube_ne_top r x), ENNReal.mul_ne_top ?_ (measure_ne_top _ _)⟩, measure_ne_top _ _⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) enorm_ne_top)⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.inv_ne_top.2 (by simpa using hc))


theorem ENNReal.sub_mul_le_three {a a' b r : ℝ≥0∞} (hr : r ≤ 1) :
    a - a' * r ≤ (a - b) + (b - a') + (b - b * r) := by
  rw [tsub_le_iff_right]
  have h1 : a ≤ (a - b) + b := le_tsub_add
  have h2 : b ≤ (b - b * r) + b * r := le_tsub_add
  have h3 : b * r ≤ (b - a') + a' * r := by
    calc b * r ≤ ((b - a') + a') * r := by gcongr; exact le_tsub_add
      _ = (b - a') * r + a' * r := by ring
      _ ≤ (b - a') + a' * r := by gcongr; exact mul_le_of_le_one_right' hr
  calc a ≤ (a - b) + ((b - b * r) + ((b - a') + a' * r)) :=
        h1.trans (by gcongr; exact h2.trans (by gcongr))
    _ = _ := by ring





theorem local_lower_bound_ratio [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (f : ℕ → Sp N → Mat m N → Rl l → ℝ≥0∞) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ n, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (w : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖w‖)) ≤ f n y ξ w ∧
      f n y ξ w ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖w‖)))
    (u : W1p N m (ENNReal.ofReal p) Ω) (us : ℕ → W1p N m (ENNReal.ofReal p) Ω)
    (hu : Tendsto (fun n => ∫⁻ y in Ω, ‖(us n).toFun y - u.toFun y‖ₑ ^ p) atTop (𝓝 0))
    (ν : VectorMeasure (Sp N) (Rl l)) (νs : ℕ → VectorMeasure (Sp N) (Rl l))
    (g : ℕ → Sp N → Rl l) (hg : ∀ n, HasDensity (νs n) (g n))
    (hν : ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νs n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ))))
    (Θ : Measure (Sp N)) [IsFiniteMeasure Θ]
    (hΘ : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) * f n y ((us n).grad y) (g n y)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)))
    (σ : Measure (Sp N)) (A : Mat m N) {x : Sp N} (hxO : x ∈ O)
    (hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤) {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h3 : Tendsto (fun ρ => gammaL p c A Θ ν (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 b))
    (h4 : Tendsto (fun s => (∫⁻ z in cube s x,
      ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) A x z‖ₑ ^ p) /
        (ENNReal.ofReal (s ^ p) * σ (cube s x))) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ E : ℝ → ℝ≥0∞, Tendsto E (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      liminf (fun n => meps (ENNReal.ofReal p) (f n) (fun _ => A) (ν (cube ρ x)) (cube ρ x) /
        σ (cube ρ x)) atTop ≤
      liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ (cube ρ x)) atTop + E ρ +
        ENNReal.ofReal C * (b - b * (σ (cube (t ^ 3 * ρ) x) / σ (cube ρ x))) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  set q : ℝ := p - 1 with hq_def
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cutoff_fderiv_bound (N := N) ht
  set Γ := gammaL p c A Θ ν with hΓ_def
  set a : ℝ → ℝ≥0∞ := fun ρ => Γ (cube ρ x) / σ (cube ρ x) with ha_def
  set e : ℝ → ℝ≥0∞ := fun ρ => (a ρ - b) + (b - a (t ^ 3 * ρ)) with he_def
  set Ej : ℝ → ℝ≥0∞ := fun s => (∫⁻ z in cube s x,
      ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) A x z‖ₑ ^ p) /
        (ENNReal.ofReal (s ^ p) * σ (cube s x)) with hEj_def
  set k : ℝ≥0∞ := ENNReal.ofReal C * (4 ^ q * 2 ^ q * ENNReal.ofReal (Kc / t) ^ p) with hk_def
  have hkT : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)))
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))
  have ht3 : 0 < t ^ 3 := pow_pos ht.1 3
  refine ⟨fun ρ => ENNReal.ofReal C * e ρ + k * Ej ρ, ?_, ?_⟩
  · -- `E(ρ) → 0`
    have ha' : Tendsto (fun ρ => a (t ^ 3 * ρ)) (𝓝[>] 0) (𝓝 b) :=
      h3.comp (tendsto_const_mul_nhdsGT ht3)
    have he1 : Tendsto (fun ρ => a ρ - b) (𝓝[>] 0) (𝓝 (b - b)) :=
      ENNReal.Tendsto.sub h3 tendsto_const_nhds (Or.inl hb)
    have he2 : Tendsto (fun ρ => b - a (t ^ 3 * ρ)) (𝓝[>] 0) (𝓝 (b - b)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds ha' (Or.inl hb)
    rw [tsub_self] at he1 he2
    have h : Tendsto (fun ρ => ENNReal.ofReal C * e ρ + k * Ej ρ) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal C * (0 + 0) + k * 0)) :=
      (ENNReal.Tendsto.const_mul (he1.add he2) (Or.inr ENNReal.ofReal_ne_top)).add
        (ENNReal.Tendsto.const_mul h4 (Or.inr hkT))
    simpa using h
  -- for small `ρ`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOo x hxO
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hr)] with ρ h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hev] with ρ ⟨hρ, hρr⟩
  have hOx : closedBall x (ρ / 2) ⊆ O := (closedBall_subset_ball (by linarith)).trans hball
  have hσρ := hσ ρ hρ
  have hσ3 := hσ (t ^ 3 * ρ) (mul_pos ht3 hρ)
  have hR : 0 < t * ρ := mul_pos ht.1 hρ
  have hK0 : 0 ≤ Kc / (t * ρ) := div_nonneg hKc0 hR.le
  have h := liminf_meps_div_le_lower hΩo hΩb hOΩ f hc hC hgr u us hu ν νs g hg hν Θ hΘ σ
    (⨍ y in cube ρ x, u.toFun y) A x ht hρ hOx hσρ.1.ne' hK0 (fun y => hKc _ x y hR)
  refine h.trans ?_
  rw [add_assoc]
  gcongr
  -- the error terms
  set Q := cube ρ x with hQ_def
  set Q₃ := cube (t ^ 3 * ρ) x with hQ₃_def
  have hQ3 : Q₃ ⊆ Q := SubaddCube.cube_subset_cube (by
    have : t ^ 3 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    nlinarith) x
  have hΓ3 : Γ Q₃ ≠ ⊤ := gammaL_cube_ne_top A Θ ν hp1 hc _ x
  have hann : Γ (Q \ Q₃) / σ Q = a ρ - a (t ^ 3 * ρ) * (σ Q₃ / σ Q) := by
    rw [measure_sdiff hQ3 (isOpen_cube _ x).measurableSet.nullMeasurableSet hΓ3,
      ENNReal.sub_div (fun _ _ => hσρ.1.ne')]
    congr 1
    simp only [ha_def, div_eq_mul_inv]
    rw [mul_assoc, ← mul_assoc (σ Q₃)⁻¹, ENNReal.inv_mul_cancel hσ3.1.ne' hσ3.2, one_mul]
  have hr1 : σ Q₃ / σ Q ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono hQ3)
  have hJ : ENNReal.ofReal C * (4 ^ (p - 1) * 2 ^ (p - 1) * ENNReal.ofReal (Kc / (t * ρ)) ^ p *
      ∫⁻ y in Q, ‖u.toFun y - affineMap (⨍ y in Q, u.toFun y) A x y‖ₑ ^ p) / σ Q ≤ k * Ej ρ := by
    set I := ∫⁻ y in Q, ‖u.toFun y - affineMap (⨍ y in Q, u.toFun y) A x y‖ₑ ^ p with hI_def
    have hsp0 : ENNReal.ofReal (ρ ^ p) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; exact Real.rpow_pos_of_pos hρ p
    have hIσ : I / σ Q = ENNReal.ofReal (ρ ^ p) * Ej ρ := by
      simp only [hEj_def]
      rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hsp0 ENNReal.ofReal_ne_top]
    have hKs : ENNReal.ofReal (Kc / (t * ρ)) ^ p * ENNReal.ofReal (ρ ^ p) =
        ENNReal.ofReal (Kc / t) ^ p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hρ.le hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.ofReal_mul hK0]
      congr 2
      field_simp
    refine le_of_eq ?_
    calc ENNReal.ofReal C * (4 ^ (p - 1) * 2 ^ (p - 1) * ENNReal.ofReal (Kc / (t * ρ)) ^ p * I) /
          σ Q = ENNReal.ofReal C * (4 ^ (p - 1) * 2 ^ (p - 1) * ENNReal.ofReal (Kc / (t * ρ)) ^ p *
            (I / σ Q)) := by rw [mul_div_assoc, mul_div_assoc]
      _ = k * Ej ρ := by
          rw [hIσ, hk_def, ← hKs, hq_def]
          ring
  calc ENNReal.ofReal C * (Γ (Q \ Q₃) + 4 ^ (p - 1) * 2 ^ (p - 1) *
        ENNReal.ofReal (Kc / (t * ρ)) ^ p *
          ∫⁻ y in Q, ‖u.toFun y - affineMap (⨍ y in Q, u.toFun y) A x y‖ₑ ^ p) / σ Q
      = ENNReal.ofReal C * (Γ (Q \ Q₃) / σ Q) + ENNReal.ofReal C * (4 ^ (p - 1) * 2 ^ (p - 1) *
        ENNReal.ofReal (Kc / (t * ρ)) ^ p *
          ∫⁻ y in Q, ‖u.toFun y - affineMap (⨍ y in Q, u.toFun y) A x y‖ₑ ^ p) / σ Q := by
        rw [mul_add, ENNReal.add_div, mul_div_assoc]
    _ ≤ ENNReal.ofReal C * (e ρ + (b - b * (σ Q₃ / σ Q))) + k * Ej ρ := by
        gcongr
        rw [hann]
        exact ENNReal.sub_mul_le_three hr1
    _ = _ := by ring



theorem le_limsup_nhdsLT_of_le_add {G δ : ℝ → ℝ≥0∞} {L : ℝ≥0∞}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, L ≤ G t + δ t) (hδ : Tendsto δ (𝓝[<] 1) (𝓝 0)) :
    L ≤ limsup G (𝓝[<] 1) := by
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), L ≤ G t + δ t :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) fun t ht => h t ht
  calc L = limsup (fun _ => L) (𝓝[<] (1 : ℝ)) := (limsup_const L).symm
    _ ≤ limsup (fun t => G t + δ t) (𝓝[<] 1) := limsup_le_limsup hev
    _ ≤ limsup G (𝓝[<] 1) + limsup δ (𝓝[<] 1) := ENNReal.limsup_add_le' _ _
    _ = limsup G (𝓝[<] 1) := by rw [hδ.limsup_eq, add_zero]


theorem tendsto_lower_error {N : ℕ} {C : ℝ} {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    Tendsto (fun t : ℝ => ENNReal.ofReal C * (b - b * ENNReal.ofReal ((t ^ 3) ^ N - (1 - t))))
      (𝓝[<] 1) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => (t ^ 3) ^ N - (1 - t)) (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => (t ^ 3) ^ N - (1 - t)) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h1 := ENNReal.tendsto_ofReal h0
  rw [ENNReal.ofReal_one] at h1
  have h2 : Tendsto (fun t : ℝ => b * ENNReal.ofReal ((t ^ 3) ^ N - (1 - t))) (𝓝[<] 1)
      (𝓝 (b * 1)) := ENNReal.Tendsto.const_mul h1 (Or.inr hb)
  have h3 : Tendsto (fun t : ℝ => b - b * ENNReal.ofReal ((t ^ 3) ^ N - (1 - t))) (𝓝[<] 1)
      (𝓝 (b - b * 1)) := ENNReal.Tendsto.sub tendsto_const_nhds h2 (Or.inl hb)
  rw [mul_one, tsub_self] at h3
  have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rwa [mul_zero] at h4

theorem lower_error_lt {N : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ((t ^ 3) ^ N - (1 - t)) < ENNReal.ofReal ((t ^ 3) ^ N) :=
  (ENNReal.ofReal_lt_ofReal_iff (pow_pos (pow_pos ht.1 3) N)).2 (by linarith [ht.2])





theorem local_lower_bound_at_limsup [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (f : ℕ → Sp N → Mat m N → Rl l → ℝ≥0∞) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ n, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (w : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖w‖)) ≤ f n y ξ w ∧
      f n y ξ w ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖w‖)))
    (u : W1p N m (ENNReal.ofReal p) Ω) (us : ℕ → W1p N m (ENNReal.ofReal p) Ω)
    (hu : Tendsto (fun n => ∫⁻ y in Ω, ‖(us n).toFun y - u.toFun y‖ₑ ^ p) atTop (𝓝 0))
    (ν : VectorMeasure (Sp N) (Rl l)) (νs : ℕ → VectorMeasure (Sp N) (Rl l))
    (g : ℕ → Sp N → Rl l) (hg : ∀ n, HasDensity (νs n) (g n))
    (hν : ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νs n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ))))
    (Θ : Measure (Sp N)) [IsFiniteMeasure Θ]
    (hΘ : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) * f n y ((us n).grad y) (g n y)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)))
    (σ : Measure (Sp N)) (A : Mat m N) {x : Sp N} (hxO : x ∈ O)
    (hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤) {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h3 : Tendsto (fun ρ => gammaL p c A Θ ν (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 b))
    (h4 : Tendsto (fun s => (∫⁻ z in cube s x,
      ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) A x z‖ₑ ^ p) /
        (ENNReal.ofReal (s ^ p) * σ (cube s x))) (𝓝[>] 0) (𝓝 0))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (s ^ N) ≤ σ (cube (s * ρ) x) / σ (cube ρ x)) :
    limsup (fun ρ => liminf (fun n => meps (ENNReal.ofReal p) (f n) (fun _ => A)
      (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x)) atTop) (𝓝[>] 0) ≤
      limsup (fun t => limsup (fun ρ => liminf (fun n =>
        Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ (cube ρ x)) atTop) (𝓝[>] 0)) (𝓝[<] 1) := by
  refine le_limsup_nhdsLT_of_le_add (fun t ht => ?_) (tendsto_lower_error (N := N) (C := C) hb)
  obtain ⟨E, hE, hle⟩ := local_lower_bound_ratio hΩo hΩb hOo hOΩ f hc hC hgr u us hu ν νs g hg hν
    Θ hΘ σ A hxO hσ hb h3 h4 ht
  have ht3 : t ^ 3 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos ht.1 3, pow_lt_one₀ ht.1.le ht.2 (by norm_num)⟩
  have hK : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal C * (b - b * (σ (cube (t ^ 3 * ρ) x) /
      σ (cube ρ x))) ≤ ENNReal.ofReal C * (b - b * ENNReal.ofReal ((t ^ 3) ^ N - (1 - t))) := by
    filter_upwards [hreg _ ht3] with ρ hρ
    gcongr
    exact (lower_error_lt ht).le.trans hρ
  calc _ ≤ limsup (fun ρ => (liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) /
        σ (cube ρ x)) atTop + E ρ) + ENNReal.ofReal C * (b - b * (σ (cube (t ^ 3 * ρ) x) /
          σ (cube ρ x)))) (𝓝[>] 0) := limsup_le_limsup hle
    _ ≤ (limsup (fun ρ => liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) /
          σ (cube ρ x)) atTop) (𝓝[>] 0) + limsup E (𝓝[>] 0)) +
          ENNReal.ofReal C * (b - b * ENNReal.ofReal ((t ^ 3) ^ N - (1 - t))) := by
        refine (ENNReal.limsup_add_le' _ _).trans (add_le_add (ENNReal.limsup_add_le' _ _) ?_)
        exact limsup_le_of_le (by isBoundedDefault) hK
    _ = _ := by rw [hE.limsup_eq, add_zero]





theorem local_lower_bound_at_liminf [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (f : ℕ → Sp N → Mat m N → Rl l → ℝ≥0∞) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ n, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (w : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖w‖)) ≤ f n y ξ w ∧
      f n y ξ w ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖w‖)))
    (u : W1p N m (ENNReal.ofReal p) Ω) (us : ℕ → W1p N m (ENNReal.ofReal p) Ω)
    (hu : Tendsto (fun n => ∫⁻ y in Ω, ‖(us n).toFun y - u.toFun y‖ₑ ^ p) atTop (𝓝 0))
    (ν : VectorMeasure (Sp N) (Rl l)) (νs : ℕ → VectorMeasure (Sp N) (Rl l))
    (g : ℕ → Sp N → Rl l) (hg : ∀ n, HasDensity (νs n) (g n))
    (hν : ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νs n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ))))
    (Θ : Measure (Sp N)) [IsFiniteMeasure Θ]
    (hΘ : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) * f n y ((us n).grad y) (g n y)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)))
    (σ : Measure (Sp N)) (A : Mat m N) {x : Sp N} (hxO : x ∈ O)
    (hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤) {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h3 : Tendsto (fun ρ => gammaL p c A Θ ν (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 b))
    (h4 : Tendsto (fun s => (∫⁻ z in cube s x,
      ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) A x z‖ₑ ^ p) /
        (ENNReal.ofReal (s ^ p) * σ (cube s x))) (𝓝[>] 0) (𝓝 0))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ N) ≤
      limsup (fun ρ => σ (cube (s * ρ) x) / σ (cube ρ x)) (𝓝[>] 0)) :
    liminf (fun ρ => liminf (fun n => meps (ENNReal.ofReal p) (f n) (fun _ => A)
      (ν (cube ρ x)) (cube ρ x) / σ (cube ρ x)) atTop) (𝓝[>] 0) ≤
      limsup (fun t => limsup (fun ρ => liminf (fun n =>
        Ieps (f n) (us n) (νs n) (cube (t * ρ) x) / σ (cube ρ x)) atTop) (𝓝[>] 0)) (𝓝[<] 1) := by
  refine le_limsup_nhdsLT_of_le_add (fun t ht => ?_) (tendsto_lower_error (N := N) (C := C) hb)
  obtain ⟨E, hE, hle⟩ := local_lower_bound_ratio hΩo hΩb hOo hOΩ f hc hC hgr u us hu ν νs g hg hν
    Θ hΘ σ A hxO hσ hb h3 h4 ht
  have ht3 : t ^ 3 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos ht.1 3, pow_lt_one₀ ht.1.le ht.2 (by norm_num)⟩
  have hfreq : ∃ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal C * (b - b * (σ (cube (t ^ 3 * ρ) x) /
      σ (cube ρ x))) ≤ ENNReal.ofReal C * (b - b * ENNReal.ofReal ((t ^ 3) ^ N - (1 - t))) := by
    have h := frequently_lt_of_lt_limsup (by isBoundedDefault)
      ((lower_error_lt (N := N) ht).trans_le (hreg _ ht3))
    refine h.mono fun ρ hρ => ?_
    gcongr
  calc _ ≤ liminf (fun ρ => ENNReal.ofReal C * (b - b * (σ (cube (t ^ 3 * ρ) x) /
        σ (cube ρ x))) + (liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) /
          σ (cube ρ x)) atTop + E ρ)) (𝓝[>] 0) :=
        liminf_le_liminf (hle.mono fun ρ h => h.trans (le_of_eq (add_comm _ _)))
    _ ≤ ENNReal.ofReal C * (b - b * ENNReal.ofReal ((t ^ 3) ^ N - (1 - t))) +
          (limsup (fun ρ => liminf (fun n => Ieps (f n) (us n) (νs n) (cube (t * ρ) x) /
            σ (cube ρ x)) atTop) (𝓝[>] 0) + limsup E (𝓝[>] 0)) := by
        refine (ENNReal.liminf_add_le' _ _).trans (add_le_add ?_ (ENNReal.limsup_add_le' _ _))
        exact liminf_le_of_frequently_le' hfreq
    _ = _ := by rw [hE.limsup_eq, add_zero, add_comm]



noncomputable def hSigma {p : ℝ≥0∞} {Ω : Set (Sp N)} (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞)
    (εs : ℕ → ℝ) (us : ℕ → W1p N m p Ω) (νn : ℕ → VectorMeasure (Sp N) (Rl l))
    (σ : Measure (Sp N)) (x : Sp N) : ℝ≥0∞ :=
  limsup (fun t => limsup (fun ρ => liminf (fun n =>
    Ieps (fε (εs n)) (us n) (νn n) (cube (t * ρ) x) / σ (cube ρ x)) atTop) (𝓝[>] 0)) (𝓝[<] 1)

theorem gammaL_apply {p c : ℝ} (A : Mat m N) (Θ : Measure (Sp N))
    (ν : VectorMeasure (Sp N) (Rl l)) (s : Set (Sp N)) :
    gammaL p c A Θ ν s = (1 + 4 ^ (p - 1) * ‖A‖ₑ ^ p) * volume s +
      ((4 ^ (p - 1) * (ENNReal.ofReal c)⁻¹) • Θ + ν.variation) s := by
  simp only [gammaL, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_assoc]


theorem volume_cube_ratio {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (x : Sp N) :
    volume (cube (s * ρ) x) / volume (cube ρ x) = ENNReal.ofReal (s ^ N) := by
  rw [volume_cube, volume_cube, ENNReal.ofReal_mul hs.le, mul_pow, ENNReal.ofReal_pow hs.le]
  refine ENNReal.mul_div_cancel_right ?_ ?_
  · exact pow_ne_zero _ (by simpa using hρ)
  · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top


theorem tendsto_lintegral_of_eLpNorm {p : ℝ} (hp : 0 < p) {Ω : Set (Sp N)}
    {v : ℕ → Sp N → Tgt m} {w : Sp N → Tgt m}
    (h : Tendsto (fun n => eLpNorm (v n - w) (ENNReal.ofReal p) (volume.restrict Ω)) atTop
      (𝓝 0)) :
    Tendsto (fun n => ∫⁻ y in Ω, ‖v n y - w y‖ₑ ^ p) atTop (𝓝 0) := by
  have h' := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos hp] at h'
  refine h'.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← lintegral_ofReal_norm_rpow_eq hp]
  exact lintegral_congr fun y => by rw [ofReal_norm_rpow hp.le]; rfl





theorem liminf_localization [NeZero N] {p : ℝ} {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞}
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hgr : ∀ ε > 0, ∀ x ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖v‖)) ≤ fε ε x ξ v ∧
      fε ε x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    (σ : Measure (Sp N)) (ν : VectorMeasure (Sp N) (Rl l)) {x : Sp N} (hx : x ∈ Ω)
    (hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤) (A : Mat m N) (d : Rl l)
    (hd : Tendsto (fun ρ => ‖d - ((σ (cube ρ x)).toReal)⁻¹ • ν (cube ρ x)‖) (𝓝[>] 0) (𝓝 0))
    {εs : ℕ → ℝ} (hεs : Tendsto εs atTop (𝓝[>] 0)) :
    ∃ e : ℝ → ℝ≥0∞, Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      liminf (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A)
        ((σ (cube ρ x)).toReal • d) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) ≤
      liminf (fun n => meps (ENNReal.ofReal p) (fε (εs n)) (fun _ => A) (ν (cube ρ x))
        (cube ρ x) / σ (cube ρ x)) atTop + e ρ := by
  obtain ⟨e, he, hev⟩ := localization_measure hΩo hc hC hgr σ ν (fun _ _ => A)
    (fun _ => aestronglyMeasurable_const) hx
    (eventually_nhdsWithin_of_forall fun ρ hρ => hσ ρ hρ) d hd
  refine ⟨e, he, hev.mono fun ρ hρ => ?_⟩
  have hεpos : ∀ᶠ n in atTop, εs n ∈ Ioi (0 : ℝ) := hεs.eventually self_mem_nhdsWithin
  calc liminf (fun ε => meps (ENNReal.ofReal p) (fε ε) (fun _ => A)
        ((σ (cube ρ x)).toReal • d) (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0)
      ≤ liminf (fun n => meps (ENNReal.ofReal p) (fε (εs n)) (fun _ => A)
        ((σ (cube ρ x)).toReal • d) (cube ρ x) / σ (cube ρ x)) atTop :=
        liminf_le_liminf_of_le hεs (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ liminf (fun n => meps (ENNReal.ofReal p) (fε (εs n)) (fun _ => A) (ν (cube ρ x))
        (cube ρ x) / σ (cube ρ x) + e ρ) atTop :=
        liminf_le_liminf (hεpos.mono fun n hn => (hρ (εs n) hn).1)
    _ = _ := liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)



theorem ae_lower_conditions [NeZero N] {p : ℝ} (hp : 1 ≤ p) {O : Set (Sp N)} (hOo : IsOpen O)
    {c : ℝ} (hc : 0 < c) (Θ : Measure (Sp N)) [IsFiniteMeasure Θ]
    (ν : VectorMeasure (Sp N) (Rl l)) (σ : Measure (Sp N)) [IsLocallyFiniteMeasure σ]
    (A : Sp N → Mat m N) :
    ∀ᵐ x ∂(σ.restrict O), x ∈ O ∧ (∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤) ∧
      ∃ b : ℝ≥0∞, b ≠ ⊤ ∧
        Tendsto (fun ρ => gammaL p c (A x) Θ ν (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 b) := by
  have := isFiniteMeasure_variation ν
  set k : ℝ≥0∞ := 4 ^ (p - 1) * (ENNReal.ofReal c)⁻¹ with hk_def
  have hkT : k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (ENNReal.inv_ne_top.2 (by simpa using hc))
  set Γ₀ : Measure (Sp N) := k • Θ + ν.variation with hΓ₀_def
  have hΓ₀ : IsFiniteMeasure Γ₀ := ⟨by
    rw [hΓ₀_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hkT.lt_top (measure_lt_top _ _),
      measure_lt_top _ _⟩⟩
  filter_upwards [ae_restrict_mem hOo.measurableSet, ae_restrict_of_ae σ.support_mem_ae,
    ae_restrict_of_ae (ae_tendsto_rnDeriv_cube σ volume),
    ae_restrict_of_ae (ae_tendsto_rnDeriv_cube σ Γ₀),
    ae_restrict_of_ae (Measure.rnDeriv_lt_top volume σ),
    ae_restrict_of_ae (Measure.rnDeriv_lt_top Γ₀ σ)] with x hxO hxs hv hΓ hvT hΓT
  refine ⟨hxO, fun ρ hρ => ⟨(Measure.mem_support_iff_forall x).1 hxs _
    ((isOpen_cube ρ x).mem_nhds (by rw [cube_eq_ball hρ]; exact mem_ball_self (by linarith))),
    (isBounded_cube ρ x).measure_lt_top.ne⟩, ?_⟩
  set c1 : ℝ≥0∞ := 1 + 4 ^ (p - 1) * ‖A x‖ₑ ^ p with hc1_def
  have hc1T : c1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) enorm_ne_top)⟩
  refine ⟨c1 * volume.rnDeriv σ x + Γ₀.rnDeriv σ x,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc1T hvT.ne, hΓT.ne⟩, ?_⟩
  have heq : (fun ρ => gammaL p c (A x) Θ ν (cube ρ x) / σ (cube ρ x)) =
      fun ρ => c1 * (volume (cube ρ x) / σ (cube ρ x)) + Γ₀ (cube ρ x) / σ (cube ρ x) := by
    funext ρ
    rw [gammaL_apply, ENNReal.add_div, mul_div_assoc]
  rw [heq]
  exact (ENNReal.Tendsto.const_mul hv (Or.inr hc1T)).add hΓ











theorem local_bound_lower_hSigma [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞}
    (hgrowth : GrowthC1 p Ω fε) {O : Set (Sp N)} (hOo : IsOpen O) (hOΩ : O ⊆ Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w)
    (εs : ℕ → ℝ) (hεpos : ∀ n, 0 < εs n) (hεs : Tendsto εs atTop (𝓝 0))
    (us : ℕ → W1p N m (ENNReal.ofReal p) Ω) (νn : ℕ → VectorMeasure (Sp N) (Rl l))
    (gn : ℕ → Sp N → Rl l) (hgn : ∀ n, HasDensity (νn n) (gn n))
    (hu : Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hν : ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νn n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ))))
    (Θ : Measure (Sp N)) [IsFiniteMeasure Θ]
    (hΘ : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) * fε (εs n) y ((us n).grad y) (gn n y))
        atTop (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ))) :
    (∀ᵐ x ∂(volume.restrict O),
      limsup (fun ρ => liminf (fun ε => ratioReg (ENNReal.ofReal p) (fε ε) x (u.grad x) (g x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0) ≤ hSigma fε εs us νn volume x) ∧
    (∀ᵐ x ∂(νs.variation.restrict O),
      liminf (fun ρ => liminf (fun ε => ratioSing (ENNReal.ofReal p) (fε ε) νs.variation x (w x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0) ≤ hSigma fε εs us νn νs.variation x) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  have hp0 : 0 < p := by linarith
  obtain ⟨-, c, C, hc, hC, hgr⟩ := hgrowth
  have hgrn : ∀ n, ∀ y ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖v‖)) ≤ fε (εs n) y ξ v ∧
      fε (εs n) y ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)) :=
    fun n => hgr (εs n) (hεpos n)
  have hu' := tendsto_lintegral_of_eLpNorm hp0 (v := fun n => (us n).toFun) hu
  have hεs' : Tendsto εs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hεs, Eventually.of_forall hεpos⟩
  obtain ⟨hgi, -, hsing, hνd, hwi, hνs, -⟩ := hdec
  have := isFiniteMeasure_variation νs
  constructor
  · -- `σ = 𝓛_N`: `A = ∇u(x)`, `d = g`
    have h4 : ∀ᵐ x ∂(volume.restrict O), Tendsto (fun s => (∫⁻ z in cube s x,
        ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) (u.grad x) x z‖ₑ ^ p) /
          (ENNReal.ofReal (s ^ p) * volume (cube s x))) (𝓝[>] 0) (𝓝 0) := by
      refine ae_restrict_of_ae_restrict_of_subset hOΩ ?_
      filter_upwards [ae_tendsto_affine_mean hΩo u] with x hx
      refine hx.congr fun s => ?_
      congr 1
      refine lintegral_congr fun z => ?_
      rw [ofReal_norm_rpow hp0.le, enorm_sub_rev]
      simp [affineMap]
    have hd := ae_restrict_of_ae_restrict_of_subset hOΩ
      (ae_tendsto_density volume νs.variation hsing hΩo hgi ν fun ρ x => by
        rw [hνd _ (isOpen_cube ρ x).measurableSet, add_sub_cancel_left, ← toReal_enorm]
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (VectorMeasure.enorm_measure_le_variation _ _))
    filter_upwards [ae_lower_conditions hp1 hOo hc Θ ν volume (fun x => u.grad x), h4, hd]
      with x ⟨hxO, hσ, b, hb, h3⟩ hx4 hxd
    have hmain := local_lower_bound_at_limsup hΩo hΩb hOo hOΩ (fun n => fε (εs n)) hc hC.le hgrn
      u us hu' ν νn gn hgn hν Θ hΘ volume (u.grad x) hxO hσ hb h3 hx4
      (fun s hs => eventually_nhdsWithin_of_forall fun ρ hρ =>
        (volume_cube_ratio hs.1 hρ x).ge)
    obtain ⟨e, he, hev⟩ := liminf_localization hΩo hc hC.le hgr volume ν (hOΩ hxO) hσ
      (u.grad x) (g x) hxd hεs'
    simp only [ratioReg]
    calc _ ≤ limsup (fun ρ => liminf (fun n => meps (ENNReal.ofReal p) (fε (εs n))
          (fun _ => u.grad x) (ν (cube ρ x)) (cube ρ x) / volume (cube ρ x)) atTop + e ρ)
          (𝓝[>] 0) := limsup_le_limsup hev
      _ ≤ _ := (ENNReal.limsup_add_le' _ _).trans (by rw [he.limsup_eq, add_zero]; exact hmain)
  · -- `σ = |νˢ|`: `A = 0`, `d = w`
    have h4 : ∀ᵐ x ∂(νs.variation.restrict O), Tendsto (fun s => (∫⁻ z in cube s x,
        ‖u.toFun z - affineMap (⨍ y in cube s x, u.toFun y) 0 x z‖ₑ ^ p) /
          (ENNReal.ofReal (s ^ p) * νs.variation (cube s x))) (𝓝[>] 0) (𝓝 0) := by
      refine ae_restrict_of_ae_restrict_of_subset hOΩ ?_
      filter_upwards [lemme_mesure_singuliere hp1 hΩo u νs.variation
        (fun K hK _ => hK.measure_lt_top) hsing] with x hx
      refine hx.congr fun s => ?_
      congr 1
      refine lintegral_congr fun z => ?_
      rw [ofReal_norm_rpow hp0.le, enorm_sub_rev]
      simp [affineMap]
    set lam : Measure (Sp N) := volume.withDensity fun y => ‖g y‖ₑ with hlam_def
    have hlamfin : IsFiniteMeasure lam := by
      refine ⟨?_⟩
      rw [hlam_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hgi.2
    have hls : lam ⟂ₘ νs.variation :=
      hsing.symm.mono_ac (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl
    have hd := ae_restrict_of_ae_restrict_of_subset hOΩ
      (ae_tendsto_density νs.variation lam hls hΩo hwi ν fun ρ x => by
        rw [hνd _ (isOpen_cube ρ x).measurableSet, hνs _ (isOpen_cube ρ x).measurableSet,
          add_sub_cancel_right, hlam_def, withDensity_apply _ (isOpen_cube ρ x).measurableSet]
        exact (norm_integral_le_lintegral_norm _).trans (le_of_eq (by
          congr 1; exact lintegral_congr fun y => ofReal_norm _)))
    filter_upwards [ae_lower_conditions hp1 hOo hc Θ ν νs.variation (fun _ => (0 : Mat m N)),
      h4, hd,
      measure_regular_of_isOpen hOo νs.variation (fun K hK _ => hK.measure_lt_top)]
      with x ⟨hxO, hσ, b, hb, h3⟩ hx4 hxd hreg
    have hmain := local_lower_bound_at_liminf hΩo hΩb hOo hOΩ (fun n => fε (εs n)) hc hC.le hgrn
      u us hu' ν νn gn hgn hν Θ hΘ νs.variation 0 hxO hσ hb h3 hx4 hreg
    obtain ⟨e, he, hev⟩ := liminf_localization hΩo hc hC.le hgr νs.variation ν (hOΩ hxO) hσ
      0 (w x) hxd hεs'
    simp only [ratioSing]
    calc _ ≤ liminf (fun ρ => liminf (fun n => meps (ENNReal.ofReal p) (fε (εs n))
          (fun _ => 0) (ν (cube ρ x)) (cube ρ x) / νs.variation (cube ρ x)) atTop + e ρ)
          (𝓝[>] 0) := liminf_le_liminf hev
      _ ≤ _ := (ENNReal.liminf_add_le' _ _).trans (by rw [he.limsup_eq, add_zero]; exact hmain)



theorem aemeasurable_integrand {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞}
    (hf : Measurable fun z : Ω × Mat m N × Rl l => f z.1 z.2.1 z.2.2)
    {A : Sp N → Mat m N} {B : Sp N → Rl l} (hA : AEMeasurable A (volume.restrict Ω))
    (hB : AEMeasurable B (volume.restrict Ω)) :
    AEMeasurable (fun y => f y (A y) (B y)) (volume.restrict Ω) := by
  have he := MeasurableEmbedding.subtype_coe hΩ
  rw [← map_comap_subtype_coe hΩ] at hA hB ⊢
  rw [he.aemeasurable_map_iff] at hA hB ⊢
  exact hf.comp_aemeasurable (aemeasurable_id.prodMk (hA.prodMk hB))


theorem ENNReal.mul_le_limsup_mul {ι : Type*} {F : Filter ι} {a r : ι → ℝ≥0∞} {D c : ℝ≥0∞}
    (ha : Tendsto a F (𝓝 D)) (hc : c ≤ limsup r F) (hcT : c ≠ ⊤) :
    D * c ≤ limsup (fun i => a i * r i) F := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  have key : ∀ d < D, d * c ≤ limsup (fun i => a i * r i) F := by
    intro d hd
    have hev : ∀ᶠ i in F, d ≤ a i := (ha.eventually (lt_mem_nhds hd)).mono fun _ h => h.le
    calc d * c ≤ d * limsup r F := by gcongr
      _ ≤ limsup (fun i => d * r i) F := by
          rcases eq_or_ne d ⊤ with rfl | hdT
          · exact (lt_irrefl _ (hd.trans_le le_top)).elim
          · rw [ENNReal.limsup_const_mul_of_ne_top hdT]
      _ ≤ _ := limsup_le_limsup (hev.mono fun i h => mul_le_mul' h le_rfl)
  have hlim : Tendsto (fun d => d * c) (𝓝[<] D) (𝓝 (D * c)) :=
    (ENNReal.Tendsto.mul_const tendsto_id (Or.inr hcT)).mono_left nhdsWithin_le_nhds
  have : NeBot (𝓝[<] D) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio' ⟨0, pos_iff_ne_zero.2 hD⟩]
    exact Set.mem_Iic.2 le_rfl
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun d hd => key d hd)



theorem cutoff_lintegral_bounds [NeZero N] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Sp N) (μ : Measure (Sp N)) :
    μ (cube (t * ρ) x) ≤ ∫⁻ y, ENNReal.ofReal (cutoff ht ρ x y) ∂μ ∧
      ∫⁻ y, ENNReal.ofReal (cutoff ht ρ x y) ∂μ ≤ μ (cube ρ x) := by
  constructor
  · rw [← lintegral_indicator_one (isOpen_cube _ x).measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ cube (t * ρ) x
    · rw [indicator_of_mem hy, cutoff_eq_one ht hρ x hy, ENNReal.ofReal_one]; rfl
    · rw [indicator_of_notMem hy]; exact bot_le
  · rw [← lintegral_indicator_one (isOpen_cube _ x).measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ cube ρ x
    · rw [indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (cutoff_le_one ht ρ x y)
    · rw [indicator_of_notMem hy, cutoff_eq_zero ht hρ x hy, ENNReal.ofReal_zero]








theorem hSigma_eq_at [NeZero N] {p : ℝ≥0∞} {Ω O : Set (Sp N)} (hOo : IsOpen O)
    (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (εs : ℕ → ℝ) (us : ℕ → W1p N m p Ω)
    (νn : ℕ → VectorMeasure (Sp N) (Rl l)) (Θs : ℕ → Measure (Sp N)) (Θ : Measure (Sp N))
    (hI : ∀ n r x, cube r x ⊆ O →
      Ieps (fε (εs n)) (us n) (νn n) (cube r x) = Θs n (cube r x))
    (hconv : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (φ y) ∂Θs n) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)))
    (σ : Measure (Sp N)) {x : Sp N} (hxO : x ∈ O)
    (hσ : ∀ ρ > 0, 0 < σ (cube ρ x) ∧ σ (cube ρ x) ≠ ⊤) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hlim : Tendsto (fun ρ => Θ (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 D))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ N) ≤
      limsup (fun ρ => σ (cube (s * ρ) x) / σ (cube ρ x)) (𝓝[>] 0)) :
    hSigma fε εs us νn σ x = D := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOo x hxO
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ cube ρ x ⊆ O := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (eventually_lt_nhds (show (0 : ℝ) < 2 * r by linarith))] with ρ hρ hρr
    refine ⟨hρ, ?_⟩
    rw [cube_eq_ball hρ]; exact (ball_subset_ball (by linarith)).trans hball
  have hcutO : ∀ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {R : ℝ}, 0 < R → cube R x ⊆ O →
      ∀ y ∉ O, cutoff ht R x y = 0 := fun ht R hR hRO y hy =>
    cutoff_eq_zero ht hR x fun h => hy (hRO h)
  set H : ℝ → ℝ → ℝ≥0∞ := fun t ρ => liminf (fun n =>
    Ieps (fε (εs n)) (us n) (νn n) (cube (t * ρ) x) / σ (cube ρ x)) atTop with hH_def
  change limsup (fun t => limsup (fun ρ => H t ρ) (𝓝[>] 0)) (𝓝[<] 1) = D
  refine le_antisymm ?_ ?_
  · -- `h_σ ≤ dΘ/dσ`
    refine limsup_le_of_le (by isBoundedDefault) (Filter.eventually_of_mem
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) fun t ht => ?_)
    rw [← hlim.limsup_eq]
    refine limsup_le_limsup (hev.mono fun ρ ⟨hρ, hρO⟩ => ?_)
    have hφ := cutoff_lintegral_bounds ht hρ x
    have hc := hconv _ (contDiff_cutoff ht ρ x).continuous (hcutO ht hρ hρO)
    have htρ : cube (t * ρ) x ⊆ cube ρ x :=
      SubaddCube.cube_subset_cube (by nlinarith [ht.2]) x
    calc H t ρ ≤ liminf (fun n => (∫⁻ y, ENNReal.ofReal (cutoff ht ρ x y) ∂Θs n) /
          σ (cube ρ x)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [hI n _ x (htρ.trans hρO)]
          exact ENNReal.div_le_div_right (hφ (Θs n)).1 _
      _ = (∫⁻ y, ENNReal.ofReal (cutoff ht ρ x y) ∂Θ) / σ (cube ρ x) :=
          (ENNReal.Tendsto.div_const hc (Or.inr (hσ ρ hρ).1.ne')).liminf_eq
      _ ≤ Θ (cube ρ x) / σ (cube ρ x) := ENNReal.div_le_div_right (hφ Θ).2 _
  · -- `dΘ/dσ ≤ h_σ`
    set δ : ℝ → ℝ≥0∞ := fun t => D - D * ENNReal.ofReal ((t * t) ^ N) with hδ_def
    have hδ : Tendsto δ (𝓝[<] 1) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => (t * t) ^ N) (𝓝[<] 1) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ => (t * t) ^ N) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have h1 := ENNReal.tendsto_ofReal h0
      rw [ENNReal.ofReal_one] at h1
      have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := D))
        (ENNReal.Tendsto.const_mul h1 (Or.inr hD)) (Or.inl hD)
      rwa [mul_one, tsub_self] at h2
    refine le_limsup_nhdsLT_of_le_add (fun t ht => ?_) hδ
    have htt : t * t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos ht.1 ht.1, by nlinarith [ht.1, ht.2]⟩
    have hlow : D * ENNReal.ofReal ((t * t) ^ N) ≤ limsup (fun ρ => H t ρ) (𝓝[>] 0) := by
      refine (ENNReal.mul_le_limsup_mul (hlim.comp (tendsto_const_mul_nhdsGT htt.1))
        (hreg _ htt) ENNReal.ofReal_ne_top).trans (limsup_le_limsup (hev.mono
          fun ρ ⟨hρ, hρO⟩ => ?_))
      have htρ : 0 < t * ρ := mul_pos ht.1 hρ
      have hsub : cube (t * ρ) x ⊆ cube ρ x :=
        SubaddCube.cube_subset_cube (by nlinarith [ht.2]) x
      have hφ := cutoff_lintegral_bounds ht htρ x
      have hc := hconv _ (contDiff_cutoff ht (t * ρ) x).continuous
        (hcutO ht htρ (hsub.trans hρO))
      have heq : cube (t * (t * ρ)) x = cube (t * t * ρ) x := by rw [mul_assoc]
      have hσ3 := hσ (t * t * ρ) (mul_pos htt.1 hρ)
      calc (fun ρ => Θ (cube ρ x) / σ (cube ρ x)) (t * t * ρ) *
            (σ (cube (t * t * ρ) x) / σ (cube ρ x))
          = Θ (cube (t * t * ρ) x) / σ (cube ρ x) := by
            simp only [div_eq_mul_inv]
            rw [mul_assoc, ← mul_assoc (σ (cube (t * t * ρ) x))⁻¹,
              ENNReal.inv_mul_cancel hσ3.1.ne' hσ3.2, one_mul]
        _ ≤ (∫⁻ y, ENNReal.ofReal (cutoff ht (t * ρ) x y) ∂Θ) / σ (cube ρ x) := by
            rw [← heq]; exact ENNReal.div_le_div_right (hφ Θ).1 _
        _ = liminf (fun n => (∫⁻ y, ENNReal.ofReal (cutoff ht (t * ρ) x y) ∂Θs n) /
              σ (cube ρ x)) atTop :=
            ((ENNReal.Tendsto.div_const hc (Or.inr (hσ ρ hρ).1.ne')).liminf_eq).symm
        _ ≤ H t ρ := by
            refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
            rw [hI n _ x (hsub.trans hρO)]
            exact ENNReal.div_le_div_right (hφ (Θs n)).2 _
    calc D ≤ D * ENNReal.ofReal ((t * t) ^ N) + δ t := by
          rw [hδ_def, add_comm]; exact le_tsub_add
      _ ≤ limsup (fun ρ => H t ρ) (𝓝[>] 0) + δ t := by gcongr



theorem local_bound_lower [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞}
    (hgrowth : GrowthC1 p Ω fε) {O : Set (Sp N)} (hOo : IsOpen O) (hOΩ : O ⊆ Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w)
    (εs : ℕ → ℝ) (hεpos : ∀ n, 0 < εs n) (hεs : Tendsto εs atTop (𝓝 0))
    (us : ℕ → W1p N m (ENNReal.ofReal p) Ω) (νn : ℕ → VectorMeasure (Sp N) (Rl l))
    (gn : ℕ → Sp N → Rl l) (hgn : ∀ n, HasDensity (νn n) (gn n))
    (hu : Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hν : ∀ φ : Sp N → Rl l, IsTestFn O φ →
      Tendsto (fun n => (νn n).integral φ (innerSL ℝ)) atTop (𝓝 (ν.integral φ (innerSL ℝ))))
    (Θ : Measure (Sp N)) [IsFiniteMeasure Θ]
    (hΘ : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y in O, ENNReal.ofReal (φ y) * fε (εs n) y ((us n).grad y) (gn n y))
        atTop (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ))) :
    (∀ᵐ x ∂(volume.restrict O),
      limsup (fun ρ => liminf (fun ε => ratioReg (ENNReal.ofReal p) (fε ε) x (u.grad x) (g x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0) ≤ Θ.rnDeriv volume x) ∧
    (∀ᵐ x ∂(νs.variation.restrict O),
      liminf (fun ρ => liminf (fun ε => ratioSing (ENNReal.ofReal p) (fε ε) νs.variation x (w x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0) ≤ Θ.rnDeriv νs.variation x) := by
  have hlow := local_bound_lower_hSigma hΩo hΩb hgrowth hOo hOΩ u hdec
    εs hεpos hεs us νn gn hgn hu hν Θ hΘ
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  obtain ⟨hmeas, c, C, hc, hC, hgr⟩ := hgrowth
  let Θs : ℕ → Measure (Sp N) := fun n => (volume.restrict O).withDensity
    (fun y => fε (εs n) y ((us n).grad y) (gn n y))
  have hI : ∀ n r x, cube r x ⊆ O →
      Ieps (fε (εs n)) (us n) (νn n) (cube r x) = Θs n (cube r x) := by
    intro n r x hsub
    rw [Ieps_eq_of_hasDensity _ _ (hgn n)]
    simp only [Θs, withDensity_apply _ (isOpen_cube r x).measurableSet,
      Measure.restrict_restrict (isOpen_cube r x).measurableSet, inter_eq_left.2 hsub]
  have hconv : ∀ φ : Sp N → ℝ, Continuous φ → (∀ y ∉ O, φ y = 0) →
      Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (φ y) ∂Θs n) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (φ y) ∂Θ)) := by
    intro φ hφ hφO
    convert hΘ φ hφ hφO using 1
    funext n
    dsimp only [Θs]
    rw [lintegral_withDensity_eq_lintegral_mul₀
      ((aemeasurable_integrand hΩo.measurableSet (hmeas _ (hεpos n))
        (us n).memLp_grad.1.aemeasurable (hgn n).1.1.aemeasurable.restrict).mono_measure
          (Measure.restrict_mono hOΩ le_rfl))
      (ENNReal.measurable_ofReal.comp hφ.measurable).aemeasurable
      (g := fun y => ENNReal.ofReal (φ y))]
    exact lintegral_congr fun y => mul_comm _ _
  have hae : ∀ (σ : Measure (Sp N)) [IsLocallyFiniteMeasure σ],
      (∀ᵐ x ∂(σ.restrict O), ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ N) ≤
        limsup (fun ρ => σ (cube (s * ρ) x) / σ (cube ρ x)) (𝓝[>] 0)) →
      ∀ᵐ x ∂(σ.restrict O), hSigma fε εs us νn σ x ≤ Θ.rnDeriv σ x := by
    intro σ _ hreg
    filter_upwards [ae_lower_conditions hp1 hOo hc Θ ν σ (fun _ => (0 : Mat m N)), hreg,
      ae_restrict_of_ae (ae_tendsto_rnDeriv_cube σ Θ),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top Θ σ)] with x hx hxreg hxlim hxT
    obtain ⟨hxO, hσ, _⟩ := hx
    exact (hSigma_eq_at hOo fε εs us νn Θs Θ hI hconv σ hxO hσ hxT.ne hxlim hxreg).le
  have haev := hae volume (ae_of_all _ fun x s hs =>
    le_limsup_of_frequently_le (Eventually.frequently (eventually_nhdsWithin_of_forall
      fun ρ hρ => (volume_cube_ratio hs.1 hρ x).ge)) (by isBoundedDefault))
  have := isFiniteMeasure_variation νs
  have haes := hae νs.variation
    (measure_regular_of_isOpen hOo νs.variation fun K hK _ => hK.measure_lt_top)
  constructor
  · filter_upwards [hlow.1, haev] with x h1 h2 using h1.trans h2
  · filter_upwards [hlow.2, haes] with x h1 h2 using h1.trans h2

end Soboxmeasures


end BenBelgacemBennequin
