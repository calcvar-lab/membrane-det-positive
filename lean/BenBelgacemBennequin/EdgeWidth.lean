import BenBelgacemBennequin.EdgeProfile

/-!
# The longitudinal width of the edge band

`widthMu σ = σ - ½(σ-1)₊² + ½(σ-2)₊²` is C¹, equals `σ` for `σ ≤ 1`, is
constant (`= 3/2`) for `σ ≥ 2`, has derivative in `[0,1]`, and satisfies
`min σ 1 ≤ widthMu σ ≤ σ` for `σ ≥ 0`. The width of the band along an edge
of length `ℓ` is `edgeWidth c ε ℓ x = c ε widthMu (min x (ℓ - x) / ε)`: it is
C¹ for `ε < ℓ/4`, positive on the open edge, bounded by `c · dist(x, ends)`
and by `(3/2) c ε`, has derivative bounded by `c`, and equals
`c · dist(x, ends)` within `ε` of the ends.
-/

namespace BenBelgacemBennequin

open Filter
open scoped Topology

noncomputable section

def widthMu (σ : ℝ) : ℝ := σ - sqPos (σ - 1) / 2 + sqPos (σ - 2) / 2

def widthMuDeriv (σ : ℝ) : ℝ := 1 - max 0 (σ - 1) + max 0 (σ - 2)

theorem hasDerivAt_widthMu (σ : ℝ) : HasDerivAt widthMu (widthMuDeriv σ) σ := by
  have h1 := (hasDerivAt_sqPos (σ - 1)).comp σ ((hasDerivAt_id σ).sub_const 1)
  have h2 := (hasDerivAt_sqPos (σ - 2)).comp σ ((hasDerivAt_id σ).sub_const 2)
  have := ((hasDerivAt_id σ).sub (h1.div_const 2)).add (h2.div_const 2)
  unfold widthMu
  convert this using 1 <;> first | rfl | (unfold widthMuDeriv; simp; done) |
    (unfold widthMuDeriv; simp; ring)

theorem continuous_widthMuDeriv : Continuous widthMuDeriv := by
  unfold widthMuDeriv; fun_prop

theorem contDiff_widthMu : ContDiff ℝ 1 widthMu := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_widthMu t).differentiableAt, ?_⟩
  rw [show deriv widthMu = widthMuDeriv from funext fun t => (hasDerivAt_widthMu t).deriv]
  exact continuous_widthMuDeriv

theorem widthMu_of_le {σ : ℝ} (h : σ ≤ 1) : widthMu σ = σ := by
  simp [widthMu, sqPos, max_eq_left (by linarith : σ - 1 ≤ 0),
    max_eq_left (by linarith : σ - 2 ≤ 0)]

theorem widthMu_of_ge {σ : ℝ} (h : 2 ≤ σ) : widthMu σ = 3 / 2 := by
  simp only [widthMu, sqPos, max_eq_right (by linarith : (0 : ℝ) ≤ σ - 1),
    max_eq_right (by linarith : (0 : ℝ) ≤ σ - 2)]
  ring

theorem widthMuDeriv_nonneg (σ : ℝ) : 0 ≤ widthMuDeriv σ := by
  unfold widthMuDeriv
  rcases le_total σ 1 with h | h
  · rw [max_eq_left (by linarith : σ - 1 ≤ 0)]; have := le_max_left 0 (σ - 2); linarith
  rcases le_total σ 2 with h' | h'
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ σ - 1), max_eq_left (by linarith : σ - 2 ≤ 0)]
    linarith
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ σ - 1), max_eq_right (by linarith : (0:ℝ) ≤ σ - 2)]
    linarith

theorem widthMuDeriv_le_one (σ : ℝ) : widthMuDeriv σ ≤ 1 := by
  unfold widthMuDeriv
  have : max 0 (σ - 2) ≤ max 0 (σ - 1) := max_le_max le_rfl (by linarith)
  linarith

theorem widthMu_le {σ : ℝ} (h : 0 ≤ σ) : widthMu σ ≤ σ := by
  unfold widthMu sqPos
  have : max 0 (σ - 2) ≤ max 0 (σ - 1) := max_le_max le_rfl (by linarith)
  have h0 : 0 ≤ max 0 (σ - 2) := le_max_left _ _
  nlinarith

theorem widthMu_le_three_halves (σ : ℝ) : widthMu σ ≤ 3 / 2 := by
  rcases le_total σ 1 with h | h
  · rw [widthMu_of_le h]; linarith
  rcases le_total σ 2 with h' | h'
  · simp only [widthMu, sqPos, max_eq_right (by linarith : (0 : ℝ) ≤ σ - 1),
      max_eq_left (by linarith : σ - 2 ≤ 0)]
    nlinarith
  · rw [widthMu_of_ge h']

theorem min_le_widthMu {σ : ℝ} (h : 0 ≤ σ) : min σ 1 ≤ widthMu σ := by
  rcases le_total σ 1 with h1 | h1
  · rw [widthMu_of_le h1, min_eq_left h1]
  rcases le_total σ 2 with h2 | h2
  · rw [min_eq_right h1]
    simp only [widthMu, sqPos, max_eq_right (by linarith : (0 : ℝ) ≤ σ - 1),
      max_eq_left (by linarith : σ - 2 ≤ 0)]
    nlinarith
  · rw [min_eq_right h1, widthMu_of_ge h2]; norm_num

/-- The width of the band along an edge of length `ℓ`. -/
def edgeWidth (c ε ℓ x : ℝ) : ℝ := c * ε * widthMu (min x (ℓ - x) / ε)

theorem edgeWidth_pos {c ε ℓ x : ℝ} (hc : 0 < c) (hε : 0 < ε) (hx : 0 < x) (hxl : x < ℓ) :
    0 < edgeWidth c ε ℓ x := by
  have hd : 0 < min x (ℓ - x) / ε := div_pos (lt_min hx (by linarith)) hε
  have := min_le_widthMu hd.le
  unfold edgeWidth
  have : 0 < widthMu (min x (ℓ - x) / ε) := lt_of_lt_of_le (lt_min hd one_pos) this
  positivity

theorem edgeWidth_le_dist {c ε ℓ x : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hx : 0 ≤ x) (hxl : x ≤ ℓ) :
    edgeWidth c ε ℓ x ≤ c * min x (ℓ - x) := by
  have hd : 0 ≤ min x (ℓ - x) / ε := div_nonneg (le_min hx (by linarith)) hε.le
  have h := widthMu_le hd
  unfold edgeWidth
  calc c * ε * widthMu (min x (ℓ - x) / ε) ≤ c * ε * (min x (ℓ - x) / ε) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = c * min x (ℓ - x) := by field_simp

theorem edgeWidth_le {c ε ℓ x : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    edgeWidth c ε ℓ x ≤ 3 / 2 * c * ε := by
  unfold edgeWidth
  have := widthMu_le_three_halves (min x (ℓ - x) / ε)
  nlinarith [mul_nonneg hc hε.le]

theorem edgeWidth_of_near_end {c ε ℓ x : ℝ} (hε : 0 < ε) (h : min x (ℓ - x) ≤ ε) :
    edgeWidth c ε ℓ x = c * min x (ℓ - x) := by
  unfold edgeWidth
  rw [widthMu_of_le ((div_le_one hε).mpr h)]
  field_simp

/-- Local derivative of the width, with the bound `|f'| ≤ c`. -/
theorem exists_hasDerivAt_edgeWidth {c ε ℓ : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hεℓ : 4 * ε < ℓ) (x : ℝ) :
    ∃ f', HasDerivAt (edgeWidth c ε ℓ) f' x ∧ |f'| ≤ c ∧
      ContDiffAt ℝ 1 (edgeWidth c ε ℓ) x := by
  have hμ : ContDiff ℝ 1 widthMu := contDiff_widthMu
  rcases lt_trichotomy x (ℓ / 2) with hx | hx | hx
  · -- left half: the distance is `x`
    have heq : edgeWidth c ε ℓ =ᶠ[𝓝 x] fun y => c * ε * widthMu (y / ε) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [edgeWidth, min_eq_left (by linarith [show y < ℓ / 2 from hy] : y ≤ ℓ - y)]
    have hd := ((hasDerivAt_widthMu (x / ε)).comp x
      ((hasDerivAt_id x).div_const ε)).const_mul (c * ε)
    refine ⟨c * ε * (widthMuDeriv (x / ε) * (1 / ε)),
      (hd.congr_of_eventuallyEq heq), ?_, ?_⟩
    · rw [show c * ε * (widthMuDeriv (x / ε) * (1 / ε)) = c * widthMuDeriv (x / ε) by
        field_simp]
      rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg (widthMuDeriv_nonneg _)]
      exact mul_le_of_le_one_right hc (widthMuDeriv_le_one _)
    · exact (contDiffAt_const.mul ((hμ.comp (contDiff_id.div_const ε)).contDiffAt)
        ).congr_of_eventuallyEq heq
  · -- midpoint: the width is locally constant
    have heq : edgeWidth c ε ℓ =ᶠ[𝓝 x] fun _ => c * ε * (3 / 2) := by
      have hopen : ∀ᶠ y in 𝓝 x, 2 * ε < y ∧ 2 * ε < ℓ - y := by
        have h1 : ∀ᶠ y in 𝓝 x, 2 * ε < y := Ioi_mem_nhds (by linarith)
        have h2 : ∀ᶠ y in 𝓝 x, y < ℓ - 2 * ε := Iio_mem_nhds (by linarith)
        filter_upwards [h1, h2] with y hy1 hy2
        exact ⟨hy1, by linarith⟩
      filter_upwards [hopen] with y hy
      simp only [edgeWidth]
      rw [widthMu_of_ge ((le_div_iff₀ hε).mpr (by
        have := lt_min hy.1 hy.2; linarith))]
    refine ⟨0, (hasDerivAt_const x _).congr_of_eventuallyEq heq, by simpa using hc,
      contDiffAt_const.congr_of_eventuallyEq heq⟩
  · -- right half: the distance is `ℓ - x`
    have heq : edgeWidth c ε ℓ =ᶠ[𝓝 x] fun y => c * ε * widthMu ((ℓ - y) / ε) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp only [edgeWidth, min_eq_right (by linarith [show ℓ / 2 < y from hy] : ℓ - y ≤ y)]
    have hd := ((hasDerivAt_widthMu ((ℓ - x) / ε)).comp x
      (((hasDerivAt_const x ℓ).sub (hasDerivAt_id x)).div_const ε)).const_mul (c * ε)
    refine ⟨c * ε * (widthMuDeriv ((ℓ - x) / ε) * ((0 - 1) / ε)),
      (hd.congr_of_eventuallyEq heq), ?_, ?_⟩
    · rw [show c * ε * (widthMuDeriv ((ℓ - x) / ε) * ((0 - 1) / ε)) =
        -(c * widthMuDeriv ((ℓ - x) / ε)) by field_simp; ring]
      rw [abs_neg, abs_mul, abs_of_nonneg hc, abs_of_nonneg (widthMuDeriv_nonneg _)]
      exact mul_le_of_le_one_right hc (widthMuDeriv_le_one _)
    · exact (contDiffAt_const.mul ((hμ.comp ((contDiff_const.sub contDiff_id).div_const ε)
        ).contDiffAt)).congr_of_eventuallyEq heq

theorem contDiff_edgeWidth {c ε ℓ : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hεℓ : 4 * ε < ℓ) :
    ContDiff ℝ 1 (edgeWidth c ε ℓ) :=
  contDiff_iff_contDiffAt.mpr fun x => by
    obtain ⟨_, _, _, h⟩ := exists_hasDerivAt_edgeWidth hc hε hεℓ x
    exact h

end

end BenBelgacemBennequin
