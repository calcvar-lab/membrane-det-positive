import BenBelgacemBennequin.TemporalSmoothingTheorem
import BenBelgacemBennequin.AngleIndex

/-!
# Whitney–Graustein theorem

Two closed regular C¹ plane curves with the same nonzero rotation index are
connected by a jointly C¹ regular homotopy of closed curves, stationary near
both ends. The homotopy is assembled from three families (centering of the
first curve, angle interpolation of the centered curves with a translation of
the base point, centering of the second curve reversed), concatenated by a
telescoping formula, and then smoothed in time by `exists_temporal_smoothing`.
-/

namespace BenBelgacemBennequin

open Set

/-- A family of closed regular curves on the time interval `[0,1]`, with C¹
slices and spatial derivative continuous in both variables. -/
def IsRegularLoopFamily (P : ℝ) (X : ℝ → ℝ → E2) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ 1 (X s)) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (X p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
  (∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (X s) P) ∧
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (X s) θ ≠ 0)

/-- Clamp to `[0,1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, hx.1, hx.2]

theorem clamp01_of_nonpos {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  simp [clamp01, min_eq_left (hx.trans zero_le_one), hx]

theorem clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  simp [clamp01, min_eq_right hx]

/-- Reversing time. -/
theorem IsRegularLoopFamily.reverse {P : ℝ} {X : ℝ → ℝ → E2}
    (hX : IsRegularLoopFamily P X) : IsRegularLoopFamily P (fun s => X (1 - s)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hX
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s hs => h1 _ (hm s hs), ?_, fun s hs => h3 _ (hm s hs),
    fun s hs => h4 _ (hm s hs)⟩
  exact h2.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    (fun p hp => ⟨hm p.1 hp.1, trivial⟩)

/-- Concatenation of two families with matching ends. -/
noncomputable def loopConcat (X Y : ℝ → ℝ → E2) (s : ℝ) : ℝ → E2 :=
  fun θ => X (clamp01 (2 * s)) θ + Y (clamp01 (2 * s - 1)) θ - Y 0 θ

theorem loopConcat_zero (X Y : ℝ → ℝ → E2) : loopConcat X Y 0 = X 0 := by
  funext θ
  simp only [loopConcat]
  rw [clamp01_of_nonpos (show (2 : ℝ) * 0 ≤ 0 by norm_num),
    clamp01_of_nonpos (show (2 : ℝ) * 0 - 1 ≤ 0 by norm_num)]
  abel

theorem loopConcat_one {X Y : ℝ → ℝ → E2} (hXY : X 1 = Y 0) :
    loopConcat X Y 1 = Y 1 := by
  funext θ
  simp only [loopConcat]
  rw [clamp01_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num),
    clamp01_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num), hXY]
  abel

theorem IsRegularLoopFamily.concat {P : ℝ} {X Y : ℝ → ℝ → E2}
    (hX : IsRegularLoopFamily P X) (hY : IsRegularLoopFamily P Y) (hXY : X 1 = Y 0) :
    IsRegularLoopFamily P (loopConcat X Y) := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd : ∀ s θ, deriv (loopConcat X Y s) θ =
      deriv (X (clamp01 (2 * s))) θ + deriv (Y (clamp01 (2 * s - 1))) θ - deriv (Y 0) θ := by
    intro s θ
    have da := ((hX1 (clamp01 (2 * s)) (clamp01_mem _)).differentiable one_ne_zero θ).hasDerivAt
    have db := ((hY1 (clamp01 (2 * s - 1)) (clamp01_mem _)).differentiable
      one_ne_zero θ).hasDerivAt
    have dc := ((hY1 0 h0).differentiable one_ne_zero θ).hasDerivAt
    exact ((da.add db).sub dc).deriv
  refine ⟨fun s _ => ((hX1 _ (clamp01_mem _)).add (hY1 _ (clamp01_mem _))).sub (hY1 0 h0),
    ?_, fun s _ θ => ?_, fun s hs θ => ?_⟩
  · simp_rw [hd]
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => deriv (X (clamp01 (2 * p.1))) p.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      hX2.comp ((continuous_clamp01.comp (continuous_const.mul continuous_fst)).prodMk
        continuous_snd).continuousOn (fun p _ => ⟨clamp01_mem _, trivial⟩)
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => deriv (Y (clamp01 (2 * p.1 - 1))) p.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      hY2.comp ((continuous_clamp01.comp
        ((continuous_const.mul continuous_fst).sub continuous_const)).prodMk
        continuous_snd).continuousOn (fun p _ => ⟨clamp01_mem _, trivial⟩)
    have hc3 : ContinuousOn (fun p : ℝ × ℝ => deriv (Y 0) p.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      hY2.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun p _ => ⟨h0, trivial⟩)
    exact (hc1.add hc2).sub hc3
  · simp only [loopConcat, hX3 _ (clamp01_mem _) θ, hY3 _ (clamp01_mem _) θ, hY3 0 h0 θ]
  · rw [hd]
    rcases le_total (2 * s) 1 with h | h
    · rw [clamp01_of_nonpos (by linarith : 2 * s - 1 ≤ 0), add_sub_cancel_right]
      exact hX4 _ (clamp01_mem _) θ
    · rw [clamp01_of_one_le h, hXY, add_sub_cancel_left]
      exact hY4 _ (clamp01_mem _) θ

/-- Smoothing a regular loop family in time. -/
theorem IsRegularLoopFamily.exists_smoothing {P : ℝ} (hP : 0 < P) {X : ℝ → ℝ → E2}
    (hX : IsRegularLoopFamily P X) :
    ∃ G : ℝ × ℝ → E2, ∃ η > 0,
      ContDiff ℝ 1 G ∧
      (∀ s ≤ η, ∀ θ, G (s, θ) = X 0 θ) ∧
      (∀ s, 1 - η ≤ s → ∀ θ, G (s, θ) = X 1 θ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (fun t => G (s, t)) θ ≠ 0) ∧
      (∀ s, Function.Periodic (fun θ => G (s, θ)) P) := by
  obtain ⟨h1, h2, h3, h4⟩ := hX
  have h00 : clamp01 0 = 0 := clamp01_of_nonpos le_rfl
  have h11 : clamp01 1 = 1 := clamp01_of_one_le le_rfl
  have hD : Continuous (fun p : ℝ × ℝ => deriv (X (clamp01 p.1)) p.2) :=
    h2.comp_continuous ((continuous_clamp01.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨clamp01_mem _, trivial⟩)
  obtain ⟨G, η, hη, hG, hstart, hend, hreg, hper⟩ :=
    exists_temporal_smoothing (H := fun s => X (clamp01 s))
      (fun s _ => h1 _ (clamp01_mem _)) hD hP (fun s => h3 _ (clamp01_mem _))
      (fun s _ θ => h4 _ (clamp01_mem _) θ)
  refine ⟨G, η, hη, hG, fun s hs θ => ?_, fun s hs θ => ?_, hreg, hper⟩
  · rw [hstart s hs θ, h00]
  · rw [hend s hs θ, h11]

variable {f g : ℝ → E2} {P : ℝ}

/-- The centering homotopy of a closed regular curve is a regular loop family. -/
theorem isRegularLoopFamily_centering (hf : ContDiff ℝ 1 f) (hreg : ∀ θ, deriv f θ ≠ 0)
    (hP : 0 < P) (hp : Function.Periodic f P) :
    IsRegularLoopFamily P (fun s θ => translatedCurveCentering f P (s, θ)) := by
  have hC := contDiff_translatedCurveCentering hf hreg P
  refine ⟨fun s _ => hC.comp (contDiff_const.prodMk contDiff_id), ?_,
    fun s _ => periodic_translatedCurveCentering hf hreg hP hp s,
    fun s hs θ => translatedCurveCentering_regular hf hreg hP hp hs θ⟩
  apply Continuous.continuousOn
  simp_rw [deriv_translatedCurveCentering hf hreg]
  have hd := hf.continuous_deriv_one
  have hn := continuous_normalizedVelocity hf hreg
  exact ((continuous_const.sub continuous_fst).smul (hd.comp continuous_snd)).add
    (continuous_fst.smul ((hn.comp continuous_snd).sub continuous_const))

/-- **Whitney–Graustein.** Two closed regular C¹ plane curves of period `P`
with the same nonzero rotation index are joined by a jointly C¹ regular
homotopy of closed curves, stationary near both ends. -/
theorem whitney_graustein (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfreg : ∀ θ, deriv f θ ≠ 0) (hgreg : ∀ θ, deriv g θ ≠ 0)
    (hP : 0 < P) (hfp : Function.Periodic f P) (hgp : Function.Periodic g P)
    {k : ℤ} (hk : k ≠ 0)
    (hfk : HasAngleIncrement (normalizedVelocity f) P k)
    (hgk : HasAngleIncrement (normalizedVelocity g) P k) :
    ∃ G : ℝ × ℝ → E2, ∃ η > 0,
      ContDiff ℝ 1 G ∧
      (∀ s ≤ η, ∀ θ, G (s, θ) = f θ) ∧
      (∀ s, 1 - η ≤ s → ∀ θ, G (s, θ) = g θ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (fun t => G (s, t)) θ ≠ 0) ∧
      (∀ s, Function.Periodic (fun θ => G (s, θ)) P) := by
  -- stage A: centering of `f`
  set A : ℝ → ℝ → E2 := fun s θ => translatedCurveCentering f P (s, θ) with hA
  have hAf := isRegularLoopFamily_centering hf hfreg hP hfp
  -- stage C: centering of `g`, reversed
  set C : ℝ → ℝ → E2 := fun s θ => translatedCurveCentering g P (1 - s, θ) with hC
  have hCf : IsRegularLoopFamily P C :=
    (isRegularLoopFamily_centering hg hgreg hP hgp).reverse
  -- stage B: interpolation of the centered curves, moving the base point
  obtain ⟨HB, -, hBd, hBc, hBp, hBr, hB0, hB1⟩ :=
    exists_centered_family_of_common_angle_increment hP hk hfk hgk
  set B : ℝ → ℝ → E2 := fun s θ => HB (s, θ) + ((1 - s) • f 0 + s • g 0) with hBdef
  have hBderiv : ∀ s θ, deriv (B s) θ = deriv (fun t => HB (s, t)) θ := by
    intro s θ
    exact deriv_add_const (c := (1 - s) • f 0 + s • g 0)
  have hBf : IsRegularLoopFamily P B := by
    refine ⟨fun s _ => (hBc s).add contDiff_const, ?_, fun s _ θ => ?_,
      fun s _ θ => ?_⟩
    · apply Continuous.continuousOn
      simp_rw [hBderiv]
      exact hBd
    · simp only [hBdef, hBp s θ]
    · rw [hBderiv]; exact hBr s θ
  -- matching ends
  have hAB : A 1 = B 0 := by
    funext θ
    simp [hA, hBdef, translatedCurveCentering_end, hB0]
  have hBC : B 1 = C 0 := by
    funext θ
    simp [hC, hBdef, translatedCurveCentering_end, hB1]
  have hABC : loopConcat A B 1 = C 0 := by rw [loopConcat_one hAB, hBC]
  obtain ⟨G, η, hη, hG, hstart, hend, hreg, hper⟩ :=
    ((hAf.concat hBf hAB).concat hCf hABC).exists_smoothing hP
  refine ⟨G, η, hη, hG, fun s hs θ => ?_, fun s hs θ => ?_, hreg, hper⟩
  · rw [hstart s hs θ, loopConcat_zero, loopConcat_zero]
    simp [hA, translatedCurveCentering_start]
  · rw [hend s hs θ, loopConcat_one hABC]
    simp [hC, translatedCurveCentering_start]

end BenBelgacemBennequin
