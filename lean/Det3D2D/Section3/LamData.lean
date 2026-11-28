/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Lemme 3.12, choix des données de lamination.

* `upperSemicontinuous_Rseq` : les `R_i W₀` (Kohn–Strang) sont s.c.s. ;
* `exists_lam_data` : pour `ξ` de rang 2 et `R_{i+1} W₀(ξ) < ∞`, ou bien `R_i W₀(ξ)` est déjà
  presque optimal, ou bien il existe `(a, b, t)` presque optimal pour `R_{i+1} W₀(ξ)` avec
  `a ≠ 0`, `(ξ₁ ∧ ξ₂) · b ≠ 0` et valeurs finies aux deux extrémités.
-/
import Det3D2D.Section3.LamEnergy

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Semi-continuité supérieure -/

lemma upperSemicontinuous_W0 {W : M33 → ℝ≥0∞} (hW : Continuous W) :
    UpperSemicontinuous (W0 W) :=
  upperSemicontinuous_iInf fun _ =>
    (hW.comp (continuous_aug.comp (continuous_id.prodMk continuous_const))).upperSemicontinuous

lemma upperSemicontinuous_const_mul_comp {h : M32 → ℝ≥0∞} (hh : UpperSemicontinuous h)
    (c : ℝ) (A : M32) : UpperSemicontinuous fun F => ENNReal.ofReal c * h (F + A) := by
  have h1 : UpperSemicontinuous fun F => h (F + A) :=
    hh.comp (continuous_id.add continuous_const)
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_upperSemicontinuous h1
    fun _ _ hxy => mul_le_mul_right hxy _

lemma upperSemicontinuous_KSstep {h : M32 → ℝ≥0∞} (hh : UpperSemicontinuous h) :
    UpperSemicontinuous (KSstep h) := by
  unfold KSstep
  refine upperSemicontinuous_iInf fun a => upperSemicontinuous_iInf fun b =>
    upperSemicontinuous_iInf fun t => ?_
  have h1 := upperSemicontinuous_const_mul_comp hh (1 - t) (-((t : ℝ) • rankOne b a))
  have h2 := upperSemicontinuous_const_mul_comp hh t ((1 - (t : ℝ)) • rankOne b a)
  simpa only [← sub_eq_add_neg] using h1.add h2

lemma upperSemicontinuous_Rseq {W : M33 → ℝ≥0∞} (hW : Continuous W) (i : ℕ) :
    UpperSemicontinuous (Rseq (W0 W) i) := by
  induction i with
  | zero => exact upperSemicontinuous_W0 hW
  | succ i ih => exact upperSemicontinuous_KSstep ih

/-! ### Choix des données -/

lemma continuous_rankOne_left (a : Sp 2) : Continuous fun b : V3 => rankOne b a := by
  unfold rankOne
  exact (matCoordEquiv 3 2).symm.continuous.comp
    (continuous_pi fun ij => (continuous_apply ij.1).mul continuous_const)

/-- La valeur de l'étape de Kohn–Strang quand elle est triviale. -/
lemma ks_value_trivial (f : M32 → ℝ≥0∞) (ξ : M32) (a : Sp 2) (b : V3) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (h : a = 0 ∨ b = 0 ∨ t = 0 ∨ t = 1) :
    ENNReal.ofReal (1 - t) * f (ξ - t • rankOne b a) + ENNReal.ofReal t * f (ξ + (1 - t) • rankOne b a) =
      f ξ := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [rankOne_zero_right, smul_zero, smul_zero, sub_zero, add_zero, ← add_mul,
      ← ENNReal.ofReal_add (by linarith) ht0]
    simp
  · rw [rankOne_zero_left, smul_zero, smul_zero, sub_zero, add_zero, ← add_mul,
      ← ENNReal.ofReal_add (by linarith) ht0]
    simp
  · simp
  · simp

/-- **Choix des données de lamination.** -/
theorem exists_lam_data {f : M32 → ℝ≥0∞} (hf : UpperSemicontinuous f) {ξ : M32}
    (hξ : wedge ξ ≠ 0) (hfin : KSstep f ξ ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    f ξ ≤ KSstep f ξ + ε ∨
      ∃ (a : Sp 2) (b : V3) (t : ℝ), a ≠ 0 ∧ wedge ξ ⬝ᵥ b ≠ 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        f (ξ - t • rankOne b a) ≠ ∞ ∧ f (ξ + (1 - t) • rankOne b a) ≠ ∞ ∧
        ENNReal.ofReal (1 - t) * f (ξ - t • rankOne b a) +
          ENNReal.ofReal t * f (ξ + (1 - t) • rankOne b a) ≤ KSstep f ξ + ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hlt : KSstep f ξ < KSstep f ξ + ε / 2 := ENNReal.lt_add_right hfin hε2.ne'
  unfold KSstep at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨a, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨b, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨⟨t, ht0, ht1⟩, hlt⟩ := hlt
  simp only at hlt
  have hKS : KSstep f ξ + ε / 2 ≤ KSstep f ξ + ε := by
    gcongr; exact ENNReal.half_le_self
  by_cases htriv : a = 0 ∨ b = 0 ∨ t = 0 ∨ t = 1
  · left
    rw [ks_value_trivial f ξ a b ht0 ht1 htriv] at hlt
    exact hlt.le.trans hKS
  right
  push Not at htriv
  obtain ⟨ha, -, ht0', ht1'⟩ := htriv
  have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have htq : t < 1 := lt_of_le_of_ne ht1 ht1'
  have hval : ENNReal.ofReal (1 - t) * f (ξ - t • rankOne b a) +
      ENNReal.ofReal t * f (ξ + (1 - t) • rankOne b a) ≠ ∞ := ne_top_of_lt hlt
  have hfA : f (ξ - t • rankOne b a) ≠ ∞ := by
    intro h; apply hval
    rw [h, ENNReal.mul_top (by simp; linarith), top_add]
  have hfB : f (ξ + (1 - t) • rankOne b a) ≠ ∞ := by
    intro h; apply hval
    rw [h, ENNReal.mul_top (by simpa using htp), add_top]
  -- perturbation de `b`
  set n := wedge ξ
  have hnn : 0 < n ⬝ᵥ n := dotProduct_self_pos hξ
  have hcA : Continuous fun b' : V3 => ξ - t • rankOne b' a :=
    continuous_const.sub ((continuous_rankOne_left a).const_smul t)
  have hcB : Continuous fun b' : V3 => ξ + (1 - t) • rankOne b' a :=
    continuous_const.add ((continuous_rankOne_left a).const_smul (1 - t))
  have hevA : ∀ᶠ b' in 𝓝 b, f (ξ - t • rankOne b' a) < f (ξ - t • rankOne b a) + ε / 2 :=
    hcA.continuousAt.eventually (hf _ _ (ENNReal.lt_add_right hfA hε2.ne'))
  have hevB : ∀ᶠ b' in 𝓝 b, f (ξ + (1 - t) • rankOne b' a) <
      f (ξ + (1 - t) • rankOne b a) + ε / 2 :=
    hcB.continuousAt.eventually (hf _ _ (ENNReal.lt_add_right hfB hε2.ne'))
  have hpath : Tendsto (fun s : ℝ => b + s • n) (𝓝[≠] 0) (𝓝 b) := by
    have : Tendsto (fun s : ℝ => b + s • n) (𝓝 0) (𝓝 (b + (0 : ℝ) • n)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), n ⬝ᵥ (b + s • n) ≠ 0 := by
    by_cases hb0 : n ⬝ᵥ b = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [dotProduct_add, hb0, zero_add, dotProduct_smul, smul_eq_mul]
      exact mul_ne_zero hs hnn.ne'
    · have hc : ContinuousAt (fun s : ℝ => n ⬝ᵥ (b + s • n)) 0 := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      have := hc.eventually (isOpen_ne.mem_nhds (by simpa using hb0))
      exact this.filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs⟩ := ((hpath.eventually (hevA.and hevB)).and hne).exists
  set b' := b + s • n
  refine ⟨a, b', t, ha, hs.2, ht0, ht1, ne_top_of_lt hs.1.1, ne_top_of_lt hs.1.2, ?_⟩
  have hsum : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) ht0]; simp
  calc ENNReal.ofReal (1 - t) * f (ξ - t • rankOne b' a) +
        ENNReal.ofReal t * f (ξ + (1 - t) • rankOne b' a)
      ≤ ENNReal.ofReal (1 - t) * (f (ξ - t • rankOne b a) + ε / 2) +
          ENNReal.ofReal t * (f (ξ + (1 - t) • rankOne b a) + ε / 2) := by
        gcongr
        · exact hs.1.1.le
        · exact hs.1.2.le
    _ = (ENNReal.ofReal (1 - t) * f (ξ - t • rankOne b a) +
          ENNReal.ofReal t * f (ξ + (1 - t) • rankOne b a)) +
          (ENNReal.ofReal (1 - t) + ENNReal.ofReal t) * (ε / 2) := by ring
    _ ≤ (KSstep f ξ + ε / 2) + ε / 2 := by
        rw [hsum, one_mul]
        exact add_le_add_left (hlt.le : _ ≤ KSstep f ξ + ε / 2) _
    _ = KSstep f ξ + ε := by rw [add_assoc, ENNReal.add_halves]

end Sec3

end Det3D2D
