import BenBelgacemBennequin.GEImmersion

/-!
# Lemma `capacite`

For a compact null set `Z` and a `C¹` function `α` vanishing on `Z`, there are
smooth cutoffs `ω`, equal to `1` near `Z` and supported near `Z`, with
`‖ω α‖_{W^{1,p}}` as small as desired (`1 ≤ p < ∞`).

The article derives this from Hedberg–Wolff spectral synthesis; for `C¹`
functions vanishing on a null compact set a direct cutoff argument suffices.
`exists_smooth_cutoff` builds the cutoff with gradient at most `1 / r` by
mollifying a Lipschitz cutoff of the distance to `Z`.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Convolution

noncomputable section

/-- The Lipschitz cutoff `max 0 (min 1 (2 - d(x, Z) / r))`. -/
def lipCutoff (Z : Set E2) (r : ℝ) (x : E2) : ℝ :=
  max 0 (min 1 (2 - infDist x Z / r))

theorem lipCutoff_mem (Z : Set E2) (r : ℝ) (x : E2) :
    0 ≤ lipCutoff Z r x ∧ lipCutoff Z r x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem abs_lipCutoff_sub_le (Z : Set E2) {r : ℝ} (hr : 0 < r) (x y : E2) :
    |lipCutoff Z r x - lipCutoff Z r y| ≤ dist x y / r := by
  unfold lipCutoff
  have h1 : |max 0 (min 1 (2 - infDist x Z / r)) - max 0 (min 1 (2 - infDist y Z / r))| ≤
      |min 1 (2 - infDist x Z / r) - min 1 (2 - infDist y Z / r)| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min 1 (2 - infDist x Z / r) - min 1 (2 - infDist y Z / r)| ≤
      |(2 - infDist x Z / r) - (2 - infDist y Z / r)| := by
    have := abs_min_sub_min_le_max 1 (2 - infDist x Z / r) 1 (2 - infDist y Z / r)
    simpa using this
  have h3 : |(2 - infDist x Z / r) - (2 - infDist y Z / r)| ≤ dist x y / r := by
    rw [show (2 - infDist x Z / r) - (2 - infDist y Z / r) =
      (infDist y Z - infDist x Z) / r by ring, abs_div, abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    rw [abs_le]
    constructor
    · linarith [infDist_le_infDist_add_dist (s := Z) (x := x) (y := y)]
    · linarith [infDist_le_infDist_add_dist (s := Z) (x := y) (y := x), dist_comm x y]
  linarith

theorem continuous_lipCutoff (Z : Set E2) (r : ℝ) :
    Continuous (lipCutoff Z r) := by
  unfold lipCutoff
  fun_prop

theorem lipCutoff_eq_one {Z : Set E2} {r : ℝ} (hr : 0 < r) {x : E2}
    (hx : infDist x Z ≤ r) : lipCutoff Z r x = 1 := by
  unfold lipCutoff
  have : 1 ≤ 2 - infDist x Z / r := by
    have : infDist x Z / r ≤ 1 := (div_le_one hr).mpr hx
    linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem lipCutoff_eq_zero {Z : Set E2} {r : ℝ} (hr : 0 < r) {x : E2}
    (hx : 2 * r ≤ infDist x Z) : lipCutoff Z r x = 0 := by
  unfold lipCutoff
  have : 2 - infDist x Z / r ≤ 0 := by
    have : 2 ≤ infDist x Z / r := (le_div_iff₀ hr).mpr (by linarith)
    linarith
  rw [max_eq_left (le_trans (min_le_right _ _) this)]

/-- **Smooth cutoff with gradient bound.** -/
theorem exists_smooth_cutoff {Z : Set E2} (hZ : IsCompact Z) {r : ℝ} (hr : 0 < r) :
    ∃ ω : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ω ∧ (∀ x, 0 ≤ ω x ∧ ω x ≤ 1) ∧
      (∀ x ∈ thickening (r / 2) Z, ω x = 1) ∧
      (∀ x, ω x ≠ 0 → x ∈ cthickening (3 * r) Z) ∧
      ∀ x, ‖fderiv ℝ ω x‖ ≤ 1 / r := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, contDiff_const, fun x => by simp, fun x hx => by simp at hx,
      fun x hx => by simp at hx, fun x => ?_⟩
    simp only [Pi.zero_def, fderiv_const_apply, norm_zero]; positivity
  let b : ContDiffBump (0 : E2) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set φ : E2 → ℝ := b.normed volume
  set lf : E2 → ℝ := lipCutoff Z r
  set ω : E2 → ℝ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] lf
  have hlc : Continuous lf := continuous_lipCutoff Z r
  have hωdef : ∀ x, ω x = ∫ t, φ t * lf (x - t) := fun x => by
    simp [ω, convolution_def, smul_eq_mul]
  have hint : ∀ x, Integrable (fun t => φ t * lf (x - t)) := fun x =>
    b.integrable_normed.mul_bdd (c := 1) ((hlc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        have := lipCutoff_mem Z r (x - t)
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  have hφ0 : ∀ t, 0 ≤ φ t := b.nonneg_normed
  have hφ1 : ∫ t, φ t = 1 := b.integral_normed
  have hsupp : ∀ t, φ t ≠ 0 → ‖t‖ < r / 2 := by
    intro t ht
    have : t ∈ Function.support φ := ht
    rw [b.support_normed_eq] at this
    simpa using this
  refine ⟨ω, ?_, ?_, ?_, ?_, ?_⟩
  · exact b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
      hlc.locallyIntegrable
  · intro x
    rw [hωdef]
    constructor
    · exact integral_nonneg fun t => mul_nonneg (hφ0 t) (lipCutoff_mem Z r _).1
    · calc ∫ t, φ t * lf (x - t) ≤ ∫ t, φ t :=
            integral_mono (hint x) b.integrable_normed fun t =>
              mul_le_of_le_one_right (hφ0 t) (lipCutoff_mem Z r _).2
        _ = 1 := hφ1
  · intro x hx
    rw [mem_thickening_iff_infDist_lt hne] at hx
    rw [hωdef, ← hφ1]
    congr 1; funext t
    by_cases ht : φ t = 0
    · simp [ht]
    · have := hsupp t ht
      have hd : infDist (x - t) Z ≤ r := by
        have := infDist_le_infDist_add_dist (s := Z) (x := x - t) (y := x)
        rw [dist_eq_norm, show x - t - x = -t by abel, norm_neg] at this
        linarith
      rw [show lf (x - t) = 1 from lipCutoff_eq_one hr hd, mul_one]
  · intro x hx
    by_contra hxc
    apply hx
    rw [hωdef]
    have : ∀ t, φ t * lf (x - t) = 0 := by
      intro t
      by_cases ht : φ t = 0
      · simp [ht]
      · have hts := hsupp t ht
        obtain ⟨z, hz, hzd⟩ := hZ.exists_infDist_eq_dist hne x
        have hfar : 3 * r < infDist x Z := by
          by_contra hle; push Not at hle
          exact hxc (mem_cthickening_of_dist_le x z _ Z hz (hzd ▸ hle))
        have hd : 2 * r ≤ infDist (x - t) Z := by
          have := infDist_le_infDist_add_dist (s := Z) (x := x) (y := x - t)
          rw [dist_eq_norm, show x - (x - t) = t by abel] at this
          linarith
        rw [show lf (x - t) = 0 from lipCutoff_eq_zero hr hd, mul_zero]
    simp [this]
  · intro x
    have hlip : LipschitzWith (Real.toNNReal (1 / r)) ω := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, hωdef, hωdef, ← integral_sub (hint x) (hint y),
        Real.coe_toNNReal _ (by positivity)]
      calc |∫ t, (φ t * lf (x - t) - φ t * lf (y - t))|
          ≤ ∫ t, |φ t * lf (x - t) - φ t * lf (y - t)| := abs_integral_le_integral_abs
        _ ≤ ∫ t, φ t * (dist x y / r) := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _)
              (b.integrable_normed.mul_const _)
            refine Eventually.of_forall fun t => ?_
            show |φ t * lf (x - t) - φ t * lf (y - t)| ≤ φ t * (dist x y / r)
            rw [← mul_sub, abs_mul, abs_of_nonneg (hφ0 t)]
            apply mul_le_mul_of_nonneg_left _ (hφ0 t)
            have := abs_lipCutoff_sub_le Z hr (x - t) (y - t)
            rwa [dist_sub_right] at this
        _ = 1 / r * dist x y := by
            rw [integral_mul_const, hφ1]; ring
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
    rwa [Real.coe_toNNReal _ (by positivity)] at this

/-- A point of the closed `δ`-thickening of a compact set is within `δ` of it. -/
theorem exists_near_of_mem_cthickening {Z : Set E2} (hZ : IsCompact Z) {δ : ℝ} (hδ : 0 ≤ δ)
    {x : E2} (hx : x ∈ cthickening δ Z) : ∃ z ∈ Z, dist x z ≤ δ := by
  rw [hZ.cthickening_eq_biUnion_closedBall hδ] at hx
  simp only [mem_iUnion, mem_closedBall, exists_prop] at hx
  exact hx

/-- **Lemma `capacite`.** For a compact null set `Z` and a `C¹` function `α`
vanishing on `Z`, there is a smooth cutoff `ω`, equal to `1` near `Z` and supported
in `cthickening ρ Z`, with `ω α` small in `W^{1,p}`. -/
theorem exists_capacity_cutoff {Z : Set E2} (hZ : IsCompact Z) (hZ0 : volume Z = 0)
    {α : E2 → ℝ} (hα : ContDiff ℝ 1 α) (hαZ : ∀ z ∈ Z, α z = 0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ω : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ω ∧ (∀ x, 0 ≤ ω x ∧ ω x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x ∈ thickening s Z, ω x = 1) ∧
      (∀ x, ω x ≠ 0 → x ∈ cthickening ρ Z) ∧
      eLpNorm (fun x => ω x * α x) p volume ≤ η ∧
      eLpNorm (fun x => fderiv ℝ (fun y => ω y * α y) x) p volume ≤ η := by
  -- derivative bound near `Z`
  have hC1 : IsCompact (cthickening 1 Z) := hZ.cthickening
  obtain ⟨D₀, hD₀⟩ := hC1.exists_bound_of_continuousOn
    (hα.continuous_fderiv one_ne_zero).continuousOn
  set D : ℝ := max D₀ 0
  have hD : ∀ x ∈ cthickening 1 Z, ‖fderiv ℝ α x‖ ≤ D := fun x hx =>
    (hD₀ x hx).trans (le_max_left _ _)
  have hD0 : 0 ≤ D := le_max_right _ _
  have hαd : Differentiable ℝ α := hα.differentiable one_ne_zero
  -- choose the scale
  have hlim : Tendsto (fun s => ‖(4 * D : ℝ)‖ₑ * volume (cthickening s Z) ^ (1 / p.toReal))
      (𝓝 0) (𝓝 0) := by
    have hp' : 0 < 1 / p.toReal := one_div_pos.mpr (ENNReal.toReal_pos hp0 hp)
    have h1 := tendsto_measure_cthickening_of_isCompact (μ := volume) hZ
    rw [hZ0] at h1
    have h2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp h1
    rw [ENNReal.zero_rpow_of_pos hp'] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ‖(4 * D : ℝ)‖ₑ) h2 (Or.inr enorm_ne_top)
    rwa [mul_zero] at h3
  obtain ⟨s, hsη, hs0, hs1⟩ : ∃ s, ‖(4 * D : ℝ)‖ₑ * volume (cthickening s Z) ^ (1 / p.toReal) < η ∧
      0 < s ∧ s < min 1 ρ := by
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖(4 * D : ℝ)‖ₑ * volume (cthickening s Z) ^ (1 / p.toReal) < η :=
      nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds hη))
    obtain ⟨s, hs, hs'⟩ := (hev.and (Ioo_mem_nhdsGT (lt_min one_pos hρ))).exists
    exact ⟨s, hs, hs'.1, hs'.2⟩
  set r := s / 3
  have hr : 0 < r := by positivity
  obtain ⟨ω, hωs, hω01, hω1, hωsupp, hωd⟩ := exists_smooth_cutoff hZ hr
  have hA : 3 * r = s := by simp only [r]; ring
  rw [hA] at hωsupp
  -- pointwise bounds on the thickening
  have hαbound : ∀ x ∈ cthickening s Z, |α x| ≤ 3 * r * D := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := exists_near_of_mem_cthickening hZ hs0.le hx
    have hball : closedBall z s ⊆ cthickening 1 Z := fun y hy =>
      mem_cthickening_of_dist_le y z 1 Z hz ((mem_closedBall.mp hy).trans (min_le_left _ _ |>.trans' hs1.le))
    have := (convex_closedBall z s).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hαd y) (fun y hy => hD y (hball hy)) (mem_closedBall_self hs0.le)
      (mem_closedBall.mpr hxz)
    rw [hαZ z hz, sub_zero, ← dist_eq_norm] at this
    rw [← Real.norm_eq_abs, hA]
    calc ‖α x‖ ≤ D * dist x z := this
      _ ≤ D * s := mul_le_mul_of_nonneg_left hxz hD0
      _ = s * D := mul_comm _ _
  have hzero : ∀ x, x ∉ cthickening s Z → ω x = 0 := fun x hx => by
    by_contra h; exact hx (hωsupp x h)
  have hval : ∀ x, ‖ω x * α x‖ ≤ ‖(cthickening s Z).indicator (fun _ => (4 * D : ℝ)) x‖ := by
    intro x
    by_cases hx : x ∈ cthickening s Z
    · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (4 * D),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * D), abs_of_nonneg (hω01 x).1]
      have h1 := hαbound x hx
      have h2 : 3 * r ≤ 1 := by rw [hA]; exact hs1.le.trans (min_le_left _ _)
      calc ω x * ‖α x‖ ≤ 1 * (3 * r * D) := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul (hω01 x).2 h1 (abs_nonneg _) zero_le_one
        _ ≤ 4 * D := by nlinarith
    · rw [hzero x hx, zero_mul, norm_zero]; exact norm_nonneg _
  have hgrad : ∀ x, ‖fderiv ℝ (fun y => ω y * α y) x‖ ≤
      ‖(cthickening s Z).indicator (fun _ => (4 * D : ℝ)) x‖ := by
    intro x
    by_cases hx : x ∈ cthickening s Z
    · rw [indicator_of_mem hx, Real.norm_eq_abs (4 * D),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * D)]
      have hfd : fderiv ℝ (fun y => ω y * α y) x = ω x • fderiv ℝ α x + α x • fderiv ℝ ω x :=
        fderiv_mul (hωs.differentiable (by simp) x) (hαd x)
      rw [hfd]
      have hx1 : x ∈ cthickening 1 Z := cthickening_mono (hs1.le.trans (min_le_left _ _)) Z hx
      calc ‖ω x • fderiv ℝ α x + α x • fderiv ℝ ω x‖
          ≤ ‖ω x • fderiv ℝ α x‖ + ‖α x • fderiv ℝ ω x‖ := norm_add_le _ _
        _ = |ω x| * ‖fderiv ℝ α x‖ + |α x| * ‖fderiv ℝ ω x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * D + (3 * r * D) * (1 / r) := by
            rw [abs_of_nonneg (hω01 x).1]
            gcongr
            · exact (hω01 x).2
            · exact hD x hx1
            · exact hαbound x hx
            · exact hωd x
        _ = 4 * D := by field_simp; ring
    · have hev : (fun y => ω y * α y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hx] with y hy
        rw [hzero y hy, zero_mul]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact norm_nonneg _
  have hind : eLpNorm ((cthickening s Z).indicator (fun _ => (4 * D : ℝ))) p volume < η := by
    rw [eLpNorm_indicator_const isClosed_cthickening.measurableSet hp0 hp]
    exact hsη
  refine ⟨ω, hωs, hω01, ⟨r / 2, by positivity, hω1⟩, fun x hx =>
    cthickening_mono (hs1.le.trans (min_le_right _ _)) Z (hωsupp x hx), ?_, ?_⟩
  · exact ((eLpNorm_mono hval).trans_lt hind).le
  · exact ((eLpNorm_mono hgrad).trans_lt hind).le

end

end BenBelgacemBennequin
