import BenBelgacemBennequin.PlaneAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Angle increments of paths in a closed half-plane

A continuous angle function whose sine stays nonnegative on an interval is
trapped in a single interval `[2πk, 2πk + π]`. Consequently, going from the
direction `e₁` to `-e₁` (or back) inside the closed upper half-plane changes
the angle by exactly `±π`. This is the boundary computation in Hopf's proof.
-/

namespace BenBelgacemBennequin

open Set Real

theorem sin_neg_of_mem_lower_arc {x : ℝ} {k : ℤ}
    (h1 : 2 * π * k + π < x) (h2 : x < 2 * π * k + 2 * π) : sin x < 0 := by
  have hy : sin (x - ((k + 1 : ℤ) : ℝ) * (2 * π)) < 0 := by
    apply sin_neg_of_neg_of_neg_pi_lt
    · push_cast; nlinarith [pi_pos]
    · push_cast; nlinarith [pi_pos]
  rwa [sin_sub_int_mul_two_pi] at hy

/-- A continuous angle with nonnegative sine stays in the arc of its start. -/
theorem angle_trapped_upper {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hsin : ∀ t ∈ Icc a b, 0 ≤ sin (φ t))
    {k : ℤ} (ha : φ a ∈ Icc (2 * π * k) (2 * π * k + π)) :
    ∀ t ∈ Icc a b, φ t ∈ Icc (2 * π * k) (2 * π * k + π) := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hcont : ContinuousOn φ (Icc a t) := hφ.mono hsub
  have hat : a ≤ t := ht.1
  by_contra hout
  rcases not_and_or.mp hout with hlo | hhi
  · -- below the arc: find a time with angle in `[2πk - π/2, 2πk)`
    push Not at hlo
    set v := max (φ t) (2 * π * k - π / 2) with hv
    have hvmem : v ∈ Icc (φ t) (φ a) := ⟨le_max_left _ _, max_le (by linarith [ha.1])
      (by linarith [ha.1, pi_pos])⟩
    obtain ⟨t', ht', hφt'⟩ := intermediate_value_Icc' hat hcont hvmem
    have hneg : sin v < 0 := by
      have := sin_neg_of_mem_lower_arc (x := v) (k := k - 1)
        (by push_cast; nlinarith [le_max_right (φ t) (2 * π * k - π / 2), pi_pos])
        (by push_cast; nlinarith [max_lt hlo (by linarith [pi_pos] :
          2 * π * k - π / 2 < 2 * π * k)])
      exact this
    have := hsin t' (hsub ht')
    rw [hφt'] at this
    linarith
  · -- above the arc: find a time with angle in `(2πk + π, 2πk + 3π/2]`
    push Not at hhi
    set v := min (φ t) (2 * π * k + 3 * π / 2) with hv
    have hvmem : v ∈ Icc (φ a) (φ t) := ⟨le_min (by linarith [ha.2])
      (by linarith [ha.2, pi_pos]), min_le_left _ _⟩
    obtain ⟨t', ht', hφt'⟩ := intermediate_value_Icc hat hcont hvmem
    have hneg : sin v < 0 :=
      sin_neg_of_mem_lower_arc (k := k)
        (lt_min hhi (by linarith [pi_pos]))
        (by nlinarith [min_le_right (φ t) (2 * π * k + 3 * π / 2), pi_pos])
    have := hsin t' (hsub ht')
    rw [hφt'] at this
    linarith

/-- Reduce the cosine modulo `2π`. -/
theorem cos_sub_two_pi_mul_int (x : ℝ) (k : ℤ) : cos (x - 2 * π * k) = cos x := by
  have := cos_sub_int_mul_two_pi x k
  rwa [show (k : ℝ) * (2 * π) = 2 * π * k by ring] at this

/-- Half-turn computation in the closed upper half-plane. -/
theorem angle_increment_upper {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hsin : ∀ t ∈ Icc a b, 0 ≤ sin (φ t))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ha : cos (φ a) = ε) (hb : cos (φ b) = -ε) :
    φ b - φ a = ε * π := by
  have hbmem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases hε with rfl | rfl
  · obtain ⟨k, hk⟩ := (cos_eq_one_iff (φ a)).mp ha
    have hka : φ a ∈ Icc (2 * π * k) (2 * π * k + π) :=
      ⟨by rw [← hk]; linarith, by rw [← hk]; linarith [pi_pos]⟩
    have htrap := angle_trapped_upper hφ hsin hka b hbmem
    have hrange : φ b - 2 * π * k ∈ Icc 0 π :=
      ⟨by linarith [htrap.1], by linarith [htrap.2]⟩
    have hcos : cos (φ b - 2 * π * k) = cos π := by
      rw [cos_sub_two_pi_mul_int, hb, cos_pi]
    have := injOn_cos hrange ⟨pi_pos.le, le_rfl⟩ hcos
    have hk' : φ a = 2 * π * k := by rw [← hk]; ring
    linarith
  · obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp ha
    have hka : φ a ∈ Icc (2 * π * k) (2 * π * k + π) :=
      ⟨by rw [← hk]; linarith [pi_pos], by rw [← hk]; linarith⟩
    have htrap := angle_trapped_upper hφ hsin hka b hbmem
    have hrange : φ b - 2 * π * k ∈ Icc 0 π :=
      ⟨by linarith [htrap.1], by linarith [htrap.2]⟩
    have hcos : cos (φ b - 2 * π * k) = cos 0 := by
      rw [cos_sub_two_pi_mul_int, hb, cos_zero]; norm_num
    have := injOn_cos hrange ⟨le_rfl, pi_pos.le⟩ hcos
    have hk' : φ a = π + 2 * π * k := by rw [← hk]; ring
    linarith

/-- Half-turn computation in the closed lower half-plane. -/
theorem angle_increment_lower {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hsin : ∀ t ∈ Icc a b, sin (φ t) ≤ 0)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ha : cos (φ a) = -ε) (hb : cos (φ b) = ε) :
    φ b - φ a = ε * π := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  have h := angle_increment_upper (φ := fun t => -φ t) hab hφ.neg
    (fun t ht => by simpa [sin_neg] using hsin t ht) hε'
    (by simpa [cos_neg] using ha) (by simpa [cos_neg] using hb)
  ring_nf at h ⊢
  linarith

end BenBelgacemBennequin
