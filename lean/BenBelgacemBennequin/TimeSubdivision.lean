import Mathlib.Topology.UniformSpace.HeineCantor
import BenBelgacemBennequin.TemporalSmoothing

/-!
# Uniform subdivision for a continuous derivative field

Heine--Cantor on the compact parameter rectangle gives a uniform time mesh
whose neighboring spatial derivative slices are close.
-/

namespace BenBelgacemBennequin

open Set

/-- A continuous field on `[0,1] × [0,P]` has a uniform subdivision in time
on which neighboring slices differ by less than `m/2`, uniformly in space. -/
theorem exists_nat_subdivision_of_continuous_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℝ × ℝ → E) (hD : Continuous D) {P m : ℝ}
    (_hP : 0 < P) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ ∀ k < n, ∀ θ ∈ Icc (0 : ℝ) P,
      ‖D ((k : ℝ) / n, θ) - D ((k + 1 : ℝ) / n, θ)‖ < m / 2 := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hUC : UniformContinuousOn D K := hK.uniformContinuousOn_of_continuous hD.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuousOn_iff.mp hUC)
    (m / 2) (half_pos hm)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 1 / δ) hn)
  have hnNat : 0 < n := Nat.cast_pos.mp hnpos
  have hmesh : (1 : ℝ) / n < δ := by
    rw [div_lt_iff₀ hnpos]
    have hmul := mul_lt_mul_of_pos_left hn hδ
    have hcancel : δ * (1 / δ) = 1 := by field_simp
    nlinarith
  refine ⟨n, hnNat, ?_⟩
  intro k hk θ hθ
  let u : ℝ := (k : ℝ) / n
  let v : ℝ := (k + 1 : ℕ) / n
  have hnReal : (0 : ℝ) < n := hnpos
  have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt hk
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_iff₀ hnReal]
    norm_num
    exact_mod_cast Nat.le_of_lt hk
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv1 : v ≤ 1 := by
    dsimp [v]
    rw [div_le_iff₀ hnReal]
    norm_num
    exact_mod_cast hk1
  have hp : (u, θ) ∈ K := ⟨⟨hu0, hu1⟩, hθ⟩
  have hq : (v, θ) ∈ K := ⟨⟨hv0, hv1⟩, hθ⟩
  have hdist : dist (u, θ) (v, θ) < δ := by
    rw [dist_prod_same_right, Real.dist_eq]
    have hdiff : u - v = -(1 / n) := by
      dsimp [u, v]
      push_cast
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hnReal)]
    exact hmesh
  have hDclose := hclose (u, θ) hp (v, θ) hq hdist
  have hnorm : ‖D (u, θ) - D (v, θ)‖ < m / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hDclose
  simpa only [u, v, Nat.cast_add, Nat.cast_one] using hnorm

end BenBelgacemBennequin
