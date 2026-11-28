import BenBelgacemBennequin.TemporalSmoothing

/-!
# Gluing time transitions into one C¹ regular homotopy

Given slices `c 0, …, c n` of a regular homotopy at the times `j / n`, the
family

  `G (s, θ) = c 0 θ + ∑_{j<n} σ(3(n s - j) - 1) • (c (j+1) θ - c j θ)`

(with `σ = Real.smoothTransition`) is a single explicit C¹ function of
`(s, θ)`. On `[j/n, (j+1)/n]` all weights before `j` equal `1` and all weights
after `j` vanish, so the sum telescopes to the transition from `c j` to
`c (j+1)`. Hence `G` is stationary near `s = 0` and `s = 1`, regular when
neighboring slices have close derivatives, and periodic when the slices are.
-/

namespace BenBelgacemBennequin

open Set Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weight of the `j`-th increment at time `s` for a mesh of `n` intervals. -/
noncomputable def glueWeight (n j : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * ((n : ℝ) * s - j) - 1)

/-- The glued time-smoothed family. -/
noncomputable def temporalGlue (n : ℕ) (c : ℕ → ℝ → E) (p : ℝ × ℝ) : E :=
  c 0 p.2 + ∑ j ∈ range n, glueWeight n j p.1 • (c (j + 1) p.2 - c j p.2)

theorem glueWeight_eq_one {n j : ℕ} {s : ℝ} (h : (j : ℝ) + 1 ≤ n * s) :
    glueWeight n j s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem glueWeight_eq_zero {n j : ℕ} {s : ℝ} (h : (n : ℝ) * s ≤ j) :
    glueWeight n j s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Telescoping with weights equal to `1` before `j₀` and `0` after `j₀`. -/
theorem telescope_weights {F : Type*} [AddCommGroup F] [Module ℝ F]
    (a : ℕ → F) (w : ℕ → ℝ) {j₀ : ℕ} :
    ∀ n, j₀ < n → (∀ j < j₀, w j = 1) → (∀ j, j₀ < j → w j = 0) →
      a 0 + ∑ j ∈ range n, w j • (a (j + 1) - a j) =
        a j₀ + w j₀ • (a (j₀ + 1) - a j₀) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hlt h1 h0
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
    · rw [h0 n hlt', zero_smul, add_zero]
      exact ih hlt' h1 h0
    · subst heq
      have hsum : ∑ j ∈ range j₀, w j • (a (j + 1) - a j) =
          ∑ j ∈ range j₀, (a (j + 1) - a j) :=
        sum_congr rfl (fun j hj => by rw [h1 j (mem_range.mp hj), one_smul])
      rw [hsum, sum_range_sub, ← add_assoc]
      abel

/-- With all weights equal to `1`, the sum telescopes to the last slice. -/
theorem telescope_all_one {F : Type*} [AddCommGroup F] [Module ℝ F]
    (a : ℕ → F) (w : ℕ → ℝ) (n : ℕ) (h1 : ∀ j < n, w j = 1) :
    a 0 + ∑ j ∈ range n, w j • (a (j + 1) - a j) = a n := by
  have hsum : ∑ j ∈ range n, w j • (a (j + 1) - a j) =
      ∑ j ∈ range n, (a (j + 1) - a j) :=
    sum_congr rfl (fun j hj => by rw [h1 j (mem_range.mp hj), one_smul])
  rw [hsum, sum_range_sub]
  abel

/-- Every time in `[0,1]` lies in some mesh interval `[j₀/n, (j₀+1)/n]`. -/
theorem exists_mesh_index {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ j₀ < n, (j₀ : ℝ) ≤ n * s ∧ (n : ℝ) * s ≤ j₀ + 1 := by
  have hns0 : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs.1
  have hns1 : (n : ℝ) * s ≤ n := by
    have := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg n (α := ℝ))
    simpa using this
  by_cases hfl : ⌊(n : ℝ) * s⌋₊ < n
  · refine ⟨⌊(n : ℝ) * s⌋₊, hfl, Nat.floor_le hns0, (Nat.lt_floor_add_one _).le⟩
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have hle : ((n - 1 : ℕ) : ℝ) ≤ ⌊(n : ℝ) * s⌋₊ := by
        exact_mod_cast (by omega : n - 1 ≤ ⌊(n : ℝ) * s⌋₊)
      exact hle.trans (Nat.floor_le hns0)
    · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      rw [this]; exact hns1

theorem contDiff_temporalGlue {n : ℕ} {c : ℕ → ℝ → E}
    (hc : ∀ j ≤ n, ContDiff ℝ 1 (c j)) :
    ContDiff ℝ 1 (temporalGlue n c) := by
  have hw : ∀ j : ℕ, ContDiff ℝ 1 (fun p : ℝ × ℝ => glueWeight n j p.1) := by
    intro j
    unfold glueWeight
    exact (Real.smoothTransition.contDiff (n := 1)).comp
      (((contDiff_const.mul contDiff_fst).sub contDiff_const).const_smul (3 : ℝ)
        |>.sub contDiff_const)
  unfold temporalGlue
  refine ((hc 0 (Nat.zero_le n)).comp contDiff_snd).add ?_
  refine ContDiff.sum (fun j hj => ?_)
  have hj' := mem_range.mp hj
  exact (hw j).smul (((hc (j + 1) hj').comp contDiff_snd).sub
    ((hc j hj'.le).comp contDiff_snd))

/-- The glued family coincides with the initial slice near `s = 0`. -/
theorem temporalGlue_eq_start {n : ℕ} {c : ℕ → ℝ → E} {s : ℝ}
    (hs : 3 * ((n : ℝ) * s) ≤ 1) (θ : ℝ) :
    temporalGlue n c (s, θ) = c 0 θ := by
  unfold temporalGlue
  have hzero : ∀ j ∈ range n, glueWeight n j s • (c (j + 1) θ - c j θ) = 0 := by
    intro j _
    have : glueWeight n j s = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith)
    rw [this, zero_smul]
  rw [sum_eq_zero hzero, add_zero]

/-- The glued family coincides with the final slice near `s = 1`. -/
theorem temporalGlue_eq_end {n : ℕ} {c : ℕ → ℝ → E} {s : ℝ}
    (hs : 3 * (n : ℝ) - 1 ≤ 3 * ((n : ℝ) * s)) (θ : ℝ) :
    temporalGlue n c (s, θ) = c n θ := by
  unfold temporalGlue
  apply telescope_all_one (fun j => c j θ) (fun j => glueWeight n j s) n
  intro j hj
  apply Real.smoothTransition.one_of_one_le
  have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  linarith

theorem hasDerivAt_temporalGlue {n : ℕ} {c : ℕ → ℝ → E}
    (hc : ∀ j ≤ n, ContDiff ℝ 1 (c j)) (s θ : ℝ) :
    HasDerivAt (fun t => temporalGlue n c (s, t))
      (deriv (c 0) θ + ∑ j ∈ range n,
        glueWeight n j s • (deriv (c (j + 1)) θ - deriv (c j) θ)) θ := by
  have hd : ∀ j ≤ n, HasDerivAt (c j) (deriv (c j) θ) θ :=
    fun j hj => ((hc j hj).differentiable one_ne_zero θ).hasDerivAt
  unfold temporalGlue
  refine (hd 0 (Nat.zero_le n)).add (HasDerivAt.fun_sum (fun j hj => ?_))
  have hj' := mem_range.mp hj
  exact ((hd (j + 1) hj').sub (hd j hj'.le)).const_smul (glueWeight n j s)

/-- A convex step away from a vector of norm at least `m` by less than `m/2`
cannot vanish. -/
theorem add_smul_sub_ne_zero {x y : E} {m w : ℝ} (hx : m ≤ ‖x‖)
    (hxy : ‖y - x‖ < m / 2) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    x + w • (y - x) ≠ 0 := by
  intro h
  have hsmall : ‖w • (y - x)‖ < m / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    have := norm_nonneg (y - x)
    nlinarith
  have hx' : x = -(w • (y - x)) := eq_neg_of_add_eq_zero_left h
  have : ‖x‖ < m / 2 := by rw [hx', norm_neg]; exact hsmall
  have hm : 0 ≤ m := by linarith [norm_nonneg (y - x)]
  linarith

/-- Regularity of the glued family: each spatial slice at a time in `[0,1]`
has nonvanishing derivative. -/
theorem temporalGlue_regular {n : ℕ} (hn : 0 < n) {c : ℕ → ℝ → E}
    (hc : ∀ j ≤ n, ContDiff ℝ 1 (c j)) {m : ℝ}
    (hmin : ∀ j ≤ n, ∀ θ, m ≤ ‖deriv (c j) θ‖)
    (hclose : ∀ j < n, ∀ θ, ‖deriv (c (j + 1)) θ - deriv (c j) θ‖ < m / 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    deriv (fun t => temporalGlue n c (s, t)) θ ≠ 0 := by
  rw [(hasDerivAt_temporalGlue hc s θ).deriv]
  obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_mesh_index hn hs
  rw [telescope_weights (fun j => deriv (c j) θ) (fun j => glueWeight n j s) n hj₀
    (fun j hj => glueWeight_eq_one (by
      have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hj
      linarith))
    (fun j hj => glueWeight_eq_zero (by
      have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hj
      linarith))]
  exact add_smul_sub_ne_zero (hmin j₀ hj₀.le θ) (hclose j₀ hj₀ θ)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- Periodic slices give periodic glued slices. -/
theorem temporalGlue_periodic {n : ℕ} {c : ℕ → ℝ → E} {P : ℝ}
    (hc : ∀ j, Function.Periodic (c j) P) (s : ℝ) :
    Function.Periodic (fun θ => temporalGlue n c (s, θ)) P := by
  intro θ
  simp only [temporalGlue, hc _ θ]

end BenBelgacemBennequin
