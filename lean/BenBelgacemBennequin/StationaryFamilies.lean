import BenBelgacemBennequin.WhitneyGraustein

/-!
# Concatenating C¹ homotopies stationary near their ends

A jointly C¹ family `G : ℝ × ℝ → E` is *stationary* if it is constant in time
for `s ≤ η` and for `s ≥ 1 - η`. Such families can be concatenated and
reversed without losing joint C¹ regularity, and every slice of the result is
a slice of one of the pieces, so pointwise properties of slices (values on a
sphere, regularity, periodicity) are preserved. Any C¹ path in time becomes
stationary after the reparametrization `s ↦ σ(3s - 1)`.
-/

namespace BenBelgacemBennequin

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stationary jointly C¹ homotopy from `a` to `b` whose slices at times in
`[0,1]` satisfy `S`. -/
def IsStationaryHomotopy (S : (ℝ → E) → Prop) (G : ℝ × ℝ → E) (a b : ℝ → E) : Prop :=
  ContDiff ℝ 1 G ∧ (∃ η > 0, (∀ s ≤ η, ∀ θ, G (s, θ) = a θ) ∧
    (∀ s, 1 - η ≤ s → ∀ θ, G (s, θ) = b θ)) ∧
  ∀ s ∈ Icc (0 : ℝ) 1, S (fun θ => G (s, θ))

/-- Every slice of a stationary homotopy, at any time, is a slice at a time
in `[0,1]`. -/
theorem IsStationaryHomotopy.slice_mem {S : (ℝ → E) → Prop} {G : ℝ × ℝ → E} {a b : ℝ → E}
    (h : IsStationaryHomotopy S G a b) (s : ℝ) :
    ∃ s' ∈ Icc (0 : ℝ) 1, (fun θ => G (s, θ)) = fun θ => G (s', θ) := by
  obtain ⟨-, ⟨η, hη, h0, h1⟩, -⟩ := h
  by_cases hs0 : s < 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, funext fun θ => ?_⟩
    rw [h0 s (by linarith) θ, h0 0 hη.le θ]
  by_cases hs1 : 1 < s
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, funext fun θ => ?_⟩
    rw [h1 s (by linarith) θ, h1 1 (by linarith) θ]
  exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩

theorem IsStationaryHomotopy.start {S : (ℝ → E) → Prop} {G : ℝ × ℝ → E} {a b : ℝ → E}
    (h : IsStationaryHomotopy S G a b) : S a := by
  obtain ⟨-, ⟨η, hη, h0, -⟩, hS⟩ := h
  have := hS 0 ⟨le_rfl, zero_le_one⟩
  rwa [show (fun θ => G (0, θ)) = a from funext (h0 0 hη.le)] at this

/-- Reverse a stationary homotopy. -/
theorem IsStationaryHomotopy.reverse {S : (ℝ → E) → Prop} {G : ℝ × ℝ → E} {a b : ℝ → E}
    (h : IsStationaryHomotopy S G a b) :
    IsStationaryHomotopy S (fun p => G (1 - p.1, p.2)) b a := by
  obtain ⟨hG, ⟨η, hη, h0, h1⟩, hS⟩ := h
  refine ⟨hG.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    ⟨η, hη, fun s hs θ => h1 _ (by linarith) θ, fun s hs θ => h0 _ (by linarith) θ⟩,
    fun s hs => hS (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

/-- Concatenation of two stationary homotopies `a → b` and `b → c`. -/
noncomputable def stationaryConcat (G H : ℝ × ℝ → E) (b : ℝ → E) (p : ℝ × ℝ) : E :=
  G (clamp01 (2 * p.1), p.2) + H (clamp01 (2 * p.1 - 1), p.2) - b p.2

/-- A stationary C¹ family composed with the clamp to `[0,1]` stays C¹, and
equals the family itself. -/
theorem stationary_comp_clamp {G : ℝ × ℝ → E} {a b : ℝ → E} {η : ℝ} (hη : 0 < η)
    (h0 : ∀ s ≤ η, ∀ θ, G (s, θ) = a θ) (h1 : ∀ s, 1 - η ≤ s → ∀ θ, G (s, θ) = b θ) :
    (fun p : ℝ × ℝ => G (clamp01 p.1, p.2)) = G := by
  funext p
  obtain ⟨s, θ⟩ := p
  simp only
  by_cases hs0 : s ≤ 0
  · rw [clamp01_of_nonpos hs0, h0 0 hη.le, h0 s (by linarith)]
  by_cases hs1 : 1 ≤ s
  · rw [clamp01_of_one_le hs1, h1 1 (by linarith), h1 s (by linarith)]
  rw [clamp01_of_mem ⟨by linarith, by linarith⟩]

theorem IsStationaryHomotopy.concat {S : (ℝ → E) → Prop} {G H : ℝ × ℝ → E}
    {a b c : ℝ → E}
    (hG : IsStationaryHomotopy S G a b) (hH : IsStationaryHomotopy S H b c) :
    IsStationaryHomotopy S (stationaryConcat G H b) a c := by
  obtain ⟨hGc, ⟨η, hη, hG0, hG1⟩, hGS⟩ := hG
  obtain ⟨hHc, ⟨μ, hμ, hH0, hH1⟩, hHS⟩ := hH
  have hGcl := stationary_comp_clamp hη hG0 hG1
  have hHcl := stationary_comp_clamp hμ hH0 hH1
  -- smoothness: rewrite the clamped compositions as plain compositions
  have hsmooth : ContDiff ℝ 1 (stationaryConcat G H b) := by
    have e1 : (fun p : ℝ × ℝ => G (clamp01 (2 * p.1), p.2)) =
        fun p => G (2 * p.1, p.2) := by
      funext p
      exact congrFun hGcl (2 * p.1, p.2)
    have e2 : (fun p : ℝ × ℝ => H (clamp01 (2 * p.1 - 1), p.2)) =
        fun p => H (2 * p.1 - 1, p.2) := by
      funext p
      exact congrFun hHcl (2 * p.1 - 1, p.2)
    have hb : ContDiff ℝ 1 b := by
      have : b = fun θ => H (0, θ) := funext fun θ => (hH0 0 hμ.le θ).symm
      rw [this]; exact hHc.comp (contDiff_const.prodMk contDiff_id)
    unfold stationaryConcat
    rw [show (fun p : ℝ × ℝ => G (clamp01 (2 * p.1), p.2) + H (clamp01 (2 * p.1 - 1), p.2)
        - b p.2) = fun p => (fun p : ℝ × ℝ => G (clamp01 (2 * p.1), p.2)) p +
          (fun p : ℝ × ℝ => H (clamp01 (2 * p.1 - 1), p.2)) p - b p.2 from rfl, e1, e2]
    exact ((hGc.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).add
      (hHc.comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk
        contDiff_snd))).sub (hb.comp contDiff_snd)
  -- slices: on each half the formula reduces to one piece
  have hleft : ∀ s, 2 * s ≤ 1 → ∀ θ, stationaryConcat G H b (s, θ) = G (clamp01 (2 * s), θ) := by
    intro s hs θ
    simp only [stationaryConcat]
    rw [clamp01_of_nonpos (x := 2 * s - 1) (by linarith), hH0 0 hμ.le]
    abel
  have hright : ∀ s, 1 ≤ 2 * s → ∀ θ, stationaryConcat G H b (s, θ) =
      H (clamp01 (2 * s - 1), θ) := by
    intro s hs θ
    simp only [stationaryConcat]
    rw [clamp01_of_one_le (x := 2 * s) hs, hG1 1 (by linarith)]
    abel
  refine ⟨hsmooth, ⟨min (min (η / 2) (μ / 2)) (1 / 4), by positivity, fun s hs θ => ?_, fun s hs θ => ?_⟩,
    fun s hs => ?_⟩
  · have hm1 := min_le_left (min (η / 2) (μ / 2)) (1 / 4)
    have hm2 := min_le_right (min (η / 2) (μ / 2)) (1 / 4)
    have hm3 := min_le_left (η / 2) (μ / 2)
    have h2 : 2 * s ≤ η := by linarith
    rw [hleft s (by linarith) θ]
    by_cases h0 : 2 * s ≤ 0
    · rw [clamp01_of_nonpos h0, hG0 0 hη.le]
    · rw [clamp01_of_mem ⟨by linarith, by linarith⟩, hG0 _ h2]
  · have hm1 := min_le_left (min (η / 2) (μ / 2)) (1 / 4)
    have hm2 := min_le_right (min (η / 2) (μ / 2)) (1 / 4)
    have hm3 := min_le_right (η / 2) (μ / 2)
    have h2 : 1 - μ ≤ 2 * s - 1 := by linarith
    rw [hright s (by linarith) θ]
    by_cases h1 : 1 ≤ 2 * s - 1
    · rw [clamp01_of_one_le h1, hH1 1 (by linarith)]
    · rw [clamp01_of_mem ⟨by linarith, by linarith⟩, hH1 _ h2]
  · rcases le_total (2 * s) 1 with h | h
    · rw [show (fun θ => stationaryConcat G H b (s, θ)) = fun θ => G (clamp01 (2 * s), θ)
        from funext (hleft s h)]
      exact hGS _ (clamp01_mem _)
    · rw [show (fun θ => stationaryConcat G H b (s, θ)) = fun θ => H (clamp01 (2 * s - 1), θ)
        from funext (hright s h)]
      exact hHS _ (clamp01_mem _)

/-- A C¹ path of curves, reparametrized in time by `σ(3s - 1)`, becomes a
stationary homotopy. -/
theorem isStationaryHomotopy_of_reparam {S : (ℝ → E) → Prop} {K : ℝ × ℝ → E}
    (hK : ContDiff ℝ 1 K) (hS : ∀ s ∈ Icc (0 : ℝ) 1, S (fun θ => K (s, θ))) :
    IsStationaryHomotopy S (fun p => K (Real.smoothTransition (3 * p.1 - 1), p.2))
      (fun θ => K (0, θ)) (fun θ => K (1, θ)) := by
  have hσ : ContDiff ℝ 1 (fun s : ℝ => Real.smoothTransition (3 * s - 1)) :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨hK.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd),
    ⟨1 / 3, by norm_num, fun s hs θ => ?_, fun s hs θ => ?_⟩, fun s _ => ?_⟩
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  · simp only
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
  · exact hS (Real.smoothTransition (3 * s - 1))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end BenBelgacemBennequin
