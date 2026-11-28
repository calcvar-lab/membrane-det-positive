/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§2.1 — Formule de Kohn–Strang (`Kohn-StrangFormula`) : `𝓡W = inf_{i ≥ 0} 𝓡_i W`, avec
`𝓡₀W = W` et
`𝓡_{i+1}W(F) = inf_{a, b, t ∈ [0,1]} (1-t) 𝓡_iW(F - t a⊗b) + t 𝓡_iW(F + (1-t) a⊗b)`.

L'article cite ce résultat (Kohn–Strang 1986) ; il est démontré ici :
* `Rseq_succ_le` : la suite `𝓡_i W` est décroissante ;
* `le_Rseq` : toute fonction rang-un convexe `g ≤ W` vérifie `g ≤ 𝓡_i W` pour tout `i` ;
* `rankOneConvexOn_iInf_Rseq` : `inf_i 𝓡_i W` est rang-un convexe ;
* `Renv_eq_iInf_Rseq` : `𝓡W = inf_i 𝓡_i W`.

Convention : `a ⊗ b` (`(a⊗b)x = ⟨a, x⟩ b`) est `rankOne b a` de `Homogenization`.
-/
import Det3D2D.Section3.RankOneEnvelope

open Set Filter Topology Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {m N : ℕ}

/-- Une étape de la formule de Kohn–Strang. -/
noncomputable def KSstep (h : Mat m N → ℝ≥0∞) (F : Mat m N) : ℝ≥0∞ :=
  ⨅ (a : Sp N) (b : Tgt m) (t : Icc (0 : ℝ) 1),
    ENNReal.ofReal (1 - t) * h (F - (t : ℝ) • rankOne b a) +
      ENNReal.ofReal t * h (F + (1 - (t : ℝ)) • rankOne b a)

/-- La suite de Kohn–Strang `𝓡_i W`. -/
noncomputable def Rseq (W : Mat m N → ℝ≥0∞) : ℕ → Mat m N → ℝ≥0∞
  | 0 => W
  | i + 1 => KSstep (Rseq W i)

@[simp] lemma Rseq_zero (W : Mat m N → ℝ≥0∞) : Rseq W 0 = W := rfl

@[simp] lemma Rseq_succ (W : Mat m N → ℝ≥0∞) (i : ℕ) : Rseq W (i + 1) = KSstep (Rseq W i) := rfl

/-- `𝓡_{i+1} W ≤ 𝓡_i W` (prendre `t = 0`). -/
lemma KSstep_le (h : Mat m N → ℝ≥0∞) : KSstep h ≤ h := fun F => by
  unfold KSstep
  refine iInf_le_of_le (0 : Sp N) (iInf_le_of_le (0 : Tgt m)
    (iInf_le_of_le (⟨0, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ?_))
  simp

lemma Rseq_succ_le (W : Mat m N → ℝ≥0∞) (i : ℕ) : Rseq W (i + 1) ≤ Rseq W i := KSstep_le _

lemma Rseq_antitone (W : Mat m N → ℝ≥0∞) : Antitone (Rseq W) :=
  antitone_nat_of_succ_le (Rseq_succ_le W)

/-- `rankOne d (c • ν) = c • rankOne d ν`. -/
lemma rankOne_smul_right (d : Tgt m) (c : ℝ) (ν : Sp N) :
    rankOne d (c • ν) = c • rankOne d ν := by
  apply (matCoordEquiv m N).injective
  funext ⟨i, j⟩
  simp only [matCoordEquiv_rankOne, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma rankOne_zero_left (ν : Sp N) : rankOne (0 : Tgt m) ν = 0 := by
  apply (matCoordEquiv m N).injective
  funext ⟨i, j⟩
  simp [matCoordEquiv_rankOne]

lemma rankOne_zero_right (d : Tgt m) : rankOne d (0 : Sp N) = 0 := by
  apply (matCoordEquiv m N).injective
  funext ⟨i, j⟩
  simp [matCoordEquiv_rankOne]

/-- Inégalité de rang-un convexité sous la forme de Kohn–Strang, pour `g` rang-un convexe. -/
lemma RankOneConvexOn.le_KS {g : Mat m N → ℝ≥0∞} (hg : RankOneConvexOn univ g) (F : Mat m N)
    (a : Sp N) (b : Tgt m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g F ≤ ENNReal.ofReal (1 - t) * g (F - t • rankOne b a) +
      ENNReal.ofReal t * g (F + (1 - t) • rankOne b a) := by
  -- Cas dégénérés.
  have triv : ∀ X : Mat m N, X = 0 →
      g F ≤ ENNReal.ofReal (1 - t) * g (F - t • X) + ENNReal.ofReal t * g (F + (1 - t) • X) := by
    intro X hX
    subst hX
    simp only [smul_zero, sub_zero, add_zero]
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith [ht.2]) ht.1]
    simp
  by_cases hb : b = 0
  · exact triv _ (by rw [hb, rankOne_zero_left])
  by_cases ha : a = 0
  · exact triv _ (by rw [ha, rankOne_zero_right])
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0; simp
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1; simp
  -- Cas général : `ν = a / ‖a‖`, `s = ‖a‖`.
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  set ν : Sp N := ‖a‖⁻¹ • a
  have hν : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hna.ne'
  have hrk : rankOne b a = ‖a‖ • rankOne b ν := by
    rw [← rankOne_smul_right]; simp only [ν, smul_smul, mul_inv_cancel₀ hna.ne', one_smul]
  have h := hg F (mem_univ _) b hb ν hν ‖a‖ t ⟨h0, h1⟩
  rw [hrk, smul_smul, smul_smul, add_comm]
  exact h

/-- Toute fonction rang-un convexe `g ≤ W` est majorée par chaque `𝓡_i W`. -/
lemma le_Rseq {W g : Mat m N → ℝ≥0∞} (hg : RankOneConvexOn univ g) (hgW : g ≤ W) :
    ∀ i, g ≤ Rseq W i
  | 0 => hgW
  | i + 1 => fun F => by
      have ih := le_Rseq hg hgW i
      refine le_iInf fun a => le_iInf fun b => le_iInf fun t => ?_
      exact (RankOneConvexOn.le_KS hg F a b t.2).trans (by gcongr <;> exact ih _)

/-- `inf_i 𝓡_i W` est rang-un convexe. -/
lemma rankOneConvexOn_iInf_Rseq (W : Mat m N → ℝ≥0∞) :
    RankOneConvexOn univ (fun F => ⨅ i, Rseq W i F) := by
  intro A _ d _ ν _ s t ht
  set X := A + ((1 - t) * s) • rankOne d ν
  set Y := A - (t * s) • rankOne d ν
  -- Chaque étape de Kohn–Strang réalise la lamination `(t, a = s ν, b = d)`.
  have hstep : ∀ i, Rseq W (i + 1) A ≤ ENNReal.ofReal t * Rseq W i X +
      ENNReal.ofReal (1 - t) * Rseq W i Y := by
    intro i
    rw [Rseq_succ]
    unfold KSstep
    refine iInf_le_of_le ((-s) • ν) (iInf_le_of_le d (iInf_le_of_le
      (⟨1 - t, by linarith [ht.2], by linarith [ht.1]⟩ : Icc (0 : ℝ) 1) (le_of_eq ?_)))
    show ENNReal.ofReal (1 - (1 - t)) * Rseq W i (A - (1 - t) • rankOne d ((-s) • ν)) +
        ENNReal.ofReal (1 - t) * Rseq W i (A + (1 - (1 - t)) • rankOne d ((-s) • ν)) = _
    have e1 : A - (1 - t) • rankOne d ((-s) • ν) = X := by
      simp only [X, rankOne_smul_right, smul_smul]; module
    have e2 : A + (1 - (1 - t)) • rankOne d ((-s) • ν) = Y := by
      simp only [Y, rankOne_smul_right, smul_smul]; module
    rw [e1, e2, show (1 : ℝ) - (1 - t) = t by ring]
  have hanti := Rseq_antitone W
  calc (⨅ i, Rseq W i A) ≤ ⨅ i, Rseq W (i + 1) A := le_iInf fun i => iInf_le _ _
    _ ≤ ⨅ i, (ENNReal.ofReal t * Rseq W i X + ENNReal.ofReal (1 - t) * Rseq W i Y) :=
        iInf_mono hstep
    _ = ENNReal.ofReal t * (⨅ i, Rseq W i X) + ENNReal.ofReal (1 - t) * (⨅ i, Rseq W i Y) := by
        rw [ENNReal.mul_iInf (fun h => absurd h ENNReal.ofReal_ne_top),
          ENNReal.mul_iInf (fun h => absurd h ENNReal.ofReal_ne_top)]
        refine (ENNReal.iInf_add_iInf fun i j => ⟨max i j, ?_⟩).symm
        gcongr
        · exact hanti (le_max_left i j) X
        · exact hanti (le_max_right i j) Y

/-- **Formule de Kohn–Strang** : `𝓡W = inf_i 𝓡_i W`. -/
theorem Renv_eq_iInf_Rseq (W : Mat m N → ℝ≥0∞) : Renv W = fun F => ⨅ i, Rseq W i F := by
  funext F
  apply le_antisymm
  · exact le_iInf fun i => le_Rseq (rankOneConvexOn_Renv W) (Renv_le W) i F
  · exact le_Renv (rankOneConvexOn_iInf_Rseq W) (fun G => iInf_le _ 0) F

end Sec3

end Det3D2D
