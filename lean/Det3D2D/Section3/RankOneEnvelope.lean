/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.3.7 — Lemme 3.13 (`BenBelgacemLemma2`) : l'enveloppe rang-un convexe `𝓡W₀` est à croissance
d'ordre `p` et continue.

* `Renv f` : l'enveloppe rang-un convexe (la plus grande fonction rang-un convexe `≤ f`), avec la
  définition `RankOneConvexOn` de `Homogenization` ;
* `Renv_growth` : si `f` vérifie `Adj-Infty2`, alors `𝓡f(ξ) ≤ C(1 + |ξ|ᵖ)` ;
* `continuous_Renv` : `𝓡f` finie, donc continue (Dacorogna, Th. 2.31, démontré dans
  `Homogenization.SepConvex`).

La preuve de la croissance diffère de celle de l'article (Théorème `RWaCCbyBB`, valeurs
singulières) : dans le cas `3 × 2` deux laminations suffisent. Pour `ξ = (ξ₁ | ξ₂)`, on choisit
`n` unitaire orthogonal à `ξ₁, ξ₂`, puis, pour `a = ξ₁ ± n`, `n'` unitaire orthogonal à `a, ξ₂` :
les quatre matrices `(ξ₁ ± n | ξ₂ ± n')` sont obtenues par deux laminations rang-un de `ξ`, ont
`|a ∧ (ξ₂ ± n')|² = |a ∧ ξ₂|² + |a|² ≥ |ξ₁|² + 1 ≥ 1` (Binet–Cauchy) et `|·| ≤ 2(|ξ| + 1)`.
-/
import Det3D2D.Section3.Equality37
import Homogenization.SepConvex

open Set Filter Topology Homogenization
open scoped ENNReal NNReal Matrix

namespace Det3D2D

namespace Sec3

/-! ### L'enveloppe rang-un convexe -/

/-- **`𝓡f`** : la plus grande fonction rang-un convexe inférieure ou égale à `f`. -/
noncomputable def Renv {m N : ℕ} (f : Mat m N → ℝ≥0∞) : Mat m N → ℝ≥0∞ :=
  ⨆ (g : Mat m N → ℝ≥0∞) (_ : RankOneConvexOn univ g ∧ g ≤ f), g

lemma Renv_le {m N : ℕ} (f : Mat m N → ℝ≥0∞) : Renv f ≤ f := fun ξ => by
  simp only [Renv, iSup_apply]
  exact iSup₂_le fun g hg => hg.2 ξ

lemma le_Renv {m N : ℕ} {f g : Mat m N → ℝ≥0∞} (hg : RankOneConvexOn univ g) (hgf : g ≤ f) :
    g ≤ Renv f := fun ξ => by
  simp only [Renv, iSup_apply]
  exact le_iSup₂_of_le g ⟨hg, hgf⟩ le_rfl

/-- `𝓡f` est rang-un convexe. -/
lemma rankOneConvexOn_Renv {m N : ℕ} (f : Mat m N → ℝ≥0∞) : RankOneConvexOn univ (Renv f) := by
  intro A _ d hd ν hν s t ht
  simp only [Renv, iSup_apply]
  refine iSup₂_le fun g hg => (hg.1 A (mem_univ _) d hd ν hν s t ht).trans ?_
  gcongr
  · exact le_iSup₂_of_le g hg le_rfl
  · exact le_iSup₂_of_le g hg le_rfl

/-! ### Outils en dimension 3 -/

/-- Colonnes d'une matrice rang-un : `(d ⊗ ν) e_j = ν_j d`. -/
lemma col_rankOne (d : V3) (ν : Sp 2) (j : Fin 2) : col (rankOne d ν) j = ν j • d := by
  funext i
  have := matCoordEquiv_rankOne d ν i j
  rw [matCoordEquiv_apply] at this
  simp only [col, this, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma col_add (A B : M32) (j : Fin 2) : col (A + B) j = col A j + col B j := rfl

lemma col_sub (A B : M32) (j : Fin 2) : col (A - B) j = col A j - col B j := rfl

lemma col_smul (c : ℝ) (A : M32) (j : Fin 2) : col (c • A) j = c • col A j := rfl

lemma norm_col_le (A : M32) (j : Fin 2) : ‖col A j‖ ≤ ‖A‖ := by
  refine (A.le_opNorm _).trans ?_
  have : ‖(Pi.single j (1 : ℝ) : Sp 2)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      by_cases h : i = j <;> simp [h]
  simpa using mul_le_mul_of_nonneg_left this (norm_nonneg A)

/-- `‖A‖ ≤ ‖A e₁‖ + ‖A e₂‖`. -/
lemma norm_le_col_add (A : M32) : ‖A‖ ≤ ‖col A 0‖ + ‖col A 1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : x = x 0 • (Pi.single 0 1 : Sp 2) + x 1 • (Pi.single 1 1 : Sp 2) := by
    funext i; fin_cases i <;> simp
  have h0 : |x 0| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 1
  have hAx : A x = x 0 • A (Pi.single 0 1) + x 1 • A (Pi.single 1 1) := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  rw [hAx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right h0 (norm_nonneg (col A 0))
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (col A 1))
  simp only [col] at *
  nlinarith

/-- Vecteur unitaire orthogonal à deux vecteurs de `ℝ³`. -/
lemma exists_unit_orth (a b : V3) : ∃ n : V3, n ⬝ᵥ n = 1 ∧ a ⬝ᵥ n = 0 ∧ b ⬝ᵥ n = 0 := by
  let M : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![a, b]
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have ha : a ⬝ᵥ v = 0 := by
    have := congrFun hv 0; simpa [M, Matrix.mulVec] using this
  have hb : b ⬝ᵥ v = 0 := by
    have := congrFun hv 1; simpa [M, Matrix.mulVec] using this
  have hpos := dotProduct_self_pos hv0
  refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹ • v, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [dotProduct_smul, ha, smul_zero]
  · rw [dotProduct_smul, hb, smul_zero]

lemma norm_le_one_of_dot_self {n : V3} (hn : n ⬝ᵥ n = 1) : ‖n‖ ≤ 1 := by
  have := norm_sq_le_dotProduct_self n
  rw [hn] at this
  nlinarith [norm_nonneg n]

/-- `v · v ≤ 3 ‖v‖²` (norme sup). -/
lemma dotProduct_self_le (v : V3) : v ⬝ᵥ v ≤ 3 * ‖v‖ ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three]
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (v i), abs_mul_abs_self (v i)]
  linarith [h 0, h 1, h 2]

/-- Matrice de colonnes `a, b`. -/
noncomputable def mk2 (a b : V3) : M32 := rankOne a (Pi.single 0 1) + rankOne b (Pi.single 1 1)

lemma col_mk2_zero (a b : V3) : col (mk2 a b) 0 = a := by
  simp [mk2, col_add, col_rankOne]

lemma col_mk2_one (a b : V3) : col (mk2 a b) 1 = b := by
  simp [mk2, col_add, col_rankOne]

/-- Rang-un convexité avec `t = 1/2` : `g(A) ≤ ½ g(A + d⊗e_j) + ½ g(A - d⊗e_j)`, et donc
`g(A) ≤ B` si `g(A ± d⊗e_j) ≤ B`. -/
lemma le_of_rankOne_half {g : M32 → ℝ≥0∞} (hg : RankOneConvexOn univ g) (A : M32) {d : V3}
    (hd : d ≠ 0) (j : Fin 2) {B : ℝ≥0∞} (h1 : g (A + rankOne d (Pi.single j 1)) ≤ B)
    (h2 : g (A - rankOne d (Pi.single j 1)) ≤ B) : g A ≤ B := by
  have hν : ‖(Pi.single j (1 : ℝ) : Sp 2)‖ = 1 := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        by_cases h : i = j <;> simp [h]
    · simpa using norm_le_pi_norm (Pi.single j (1 : ℝ) : Sp 2) j
  have h := hg A (mem_univ _) d hd _ hν 2 (1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 : ((1 - 1 / 2 : ℝ) * 2) = 1 := by norm_num
  have e2 : ((1 / 2 : ℝ) * 2) = 1 := by norm_num
  rw [e1, e2] at h
  try simp only [one_smul] at h
  refine h.trans ?_
  calc ENNReal.ofReal (1 / 2) * g (A + rankOne d (Pi.single j 1)) +
        ENNReal.ofReal (1 - 1 / 2) * g (A - rankOne d (Pi.single j 1))
      ≤ ENNReal.ofReal (1 / 2) * B + ENNReal.ofReal (1 / 2) * B := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; gcongr
    _ = B := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- Les quatre matrices de la double lamination :
`η = ξ + σ n⊗e₁ + τ n'⊗e₂` (`σ, τ = ±1`) vérifient `‖η₁ ∧ η₂‖ ≥ 1/2` et `‖η‖ ≤ 2(‖ξ‖ + 1)`. -/
lemma lamination_bounds (ξ : M32) {n n' : V3} {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (hσa : |σ| = 1) (hτa : |τ| = 1)
    (hn1 : n ⬝ᵥ n = 1) (hn2 : col ξ 0 ⬝ᵥ n = 0)
    (hn'1 : n' ⬝ᵥ n' = 1) (hn'2 : (col ξ 0 + σ • n) ⬝ᵥ n' = 0) (hn'3 : col ξ 1 ⬝ᵥ n' = 0) :
    1 / 2 ≤ ‖wedge (ξ + σ • rankOne n (Pi.single 0 1) + τ • rankOne n' (Pi.single 1 1))‖ ∧
      ‖ξ + σ • rankOne n (Pi.single 0 1) + τ • rankOne n' (Pi.single 1 1)‖ ≤ 2 * (‖ξ‖ + 1) := by
  set η := ξ + σ • rankOne n (Pi.single 0 1) + τ • rankOne n' (Pi.single 1 1)
  set a := col ξ 0 + σ • n
  set b := col ξ 1
  have h0 : col η 0 = a := by simp [η, a, col_add, col_smul, col_rankOne]
  have h1 : col η 1 = b + τ • n' := by simp [η, b, col_add, col_smul, col_rankOne]
  have haa : 1 ≤ a ⬝ᵥ a := by
    have : a ⬝ᵥ a = col ξ 0 ⬝ᵥ col ξ 0 + 2 * σ * (col ξ 0 ⬝ᵥ n) + σ * σ * (n ⬝ᵥ n) := by
      simp only [a, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm n (col ξ 0)]
      ring
    rw [this, hn2, hn1, hσ]
    nlinarith [dotProduct_self_nonneg' (col ξ 0)]
  constructor
  · have hw : wedge η = a ⨯₃ b + τ • (a ⨯₃ n') := by
      simp only [wedge, h0, h1, LinearMap.map_add, LinearMap.map_smul]
    have hww : 1 ≤ wedge η ⬝ᵥ wedge η := by
      have e : wedge η ⬝ᵥ wedge η = (a ⨯₃ b ⬝ᵥ a ⨯₃ b) + 2 * τ * (a ⨯₃ b ⬝ᵥ a ⨯₃ n') +
          τ * τ * (a ⨯₃ n' ⬝ᵥ a ⨯₃ n') := by
        rw [hw]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, dotProduct_comm (a ⨯₃ n') (a ⨯₃ b)]
        ring
      have e2 : a ⨯₃ b ⬝ᵥ a ⨯₃ n' = 0 := by
        rw [cross_dot_cross, hn'3, hn'2]; ring
      have e3 : a ⨯₃ n' ⬝ᵥ a ⨯₃ n' = a ⬝ᵥ a := by
        rw [cross_dot_cross, hn'2, hn'1]; ring
      rw [e, e2, e3, hτ]
      nlinarith [dotProduct_self_nonneg' (a ⨯₃ b)]
    have h3 := dotProduct_self_le (wedge η)
    nlinarith [norm_nonneg (wedge η)]
  · have hξ0 := norm_col_le ξ 0
    have hξ1 := norm_col_le ξ 1
    have hn := norm_le_one_of_dot_self hn1
    have hn' := norm_le_one_of_dot_self hn'1
    refine (norm_le_col_add η).trans ?_
    rw [h0, h1]
    have ha : ‖a‖ ≤ ‖ξ‖ + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hσa, one_mul]; linarith
    have hb : ‖b + τ • n'‖ ≤ ‖ξ‖ + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hτa, one_mul]; linarith
    linarith

/-- La double lamination : si `f` est majorée par `B` sur les matrices `η` vérifiant
`‖η₁ ∧ η₂‖ ≥ 1/2` et `‖η‖ ≤ 2(‖ξ‖ + 1)`, alors `𝓡f(ξ) ≤ B`. -/
theorem Renv_le_of_bound (f : M32 → ℝ≥0∞) (ξ : M32) {B : ℝ≥0∞}
    (hB : ∀ η : M32, 1 / 2 ≤ ‖wedge η‖ → ‖η‖ ≤ 2 * (‖ξ‖ + 1) → f η ≤ B) : Renv f ξ ≤ B := by
  simp only [Renv, iSup_apply]
  refine iSup₂_le fun g ⟨hg, hgf⟩ => ?_
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_unit_orth (col ξ 0) (col ξ 1)
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn1
  have step : ∀ σ : ℝ, σ * σ = 1 → |σ| = 1 →
      g (ξ + σ • rankOne n (Pi.single 0 1)) ≤ B := by
    intro σ hσ hσa
    obtain ⟨n', hn'1, hn'2, hn'3⟩ := exists_unit_orth (col ξ 0 + σ • n) (col ξ 1)
    have hn'0 : n' ≠ 0 := fun h => by simp [h] at hn'1
    have fin : ∀ τ : ℝ, τ * τ = 1 → |τ| = 1 →
        g (ξ + σ • rankOne n (Pi.single 0 1) + τ • rankOne n' (Pi.single 1 1)) ≤ B := by
      intro τ hτ hτa
      obtain ⟨hw, hnorm⟩ := lamination_bounds ξ hσ hτ hσa hτa hn1 hn2 hn'1 hn'2 hn'3
      exact (hgf _).trans (hB _ hw hnorm)
    refine le_of_rankOne_half hg _ hn'0 1 ?_ ?_
    · simpa using fin 1 (by norm_num) (by norm_num)
    · have h := fin (-1) (by norm_num) (by norm_num)
      convert h using 2
      module
  refine le_of_rankOne_half hg ξ hn0 0 ?_ ?_
  · simpa using step 1 (by norm_num) (by norm_num)
  · have h := step (-1) (by norm_num) (by norm_num)
    convert h using 2
    module

/-! ### Lemme 3.13 -/

/-- `(2(x+1))ᵖ ≤ 4ᵖ (1 + xᵖ)` pour `x, p ≥ 0`. -/
lemma rpow_two_mul_add_one_le {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    (2 * (x + 1)) ^ p ≤ 4 ^ p * (1 + x ^ p) := by
  have hm : 2 * (x + 1) ≤ 4 * max x 1 := by
    rcases le_total x 1 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (2 * (x + 1)) ^ p ≤ (4 * max x 1) ^ p := Real.rpow_le_rpow (by positivity) hm hp
    _ = 4 ^ p * (max x 1) ^ p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 4 ^ p * (1 + x ^ p) := by
        gcongr
        rcases le_total x 1 with h | h
        · rw [max_eq_right h, Real.one_rpow]; linarith [Real.rpow_nonneg hx p]
        · rw [max_eq_left h]; linarith

/-- **Lemme 3.13, croissance** : si `f : 𝕄^{3×2} → [0,∞]` vérifie `Adj-Infty2`, alors
`𝓡f(ξ) ≤ C (1 + |ξ|ᵖ)`. -/
theorem Renv_growth {p : ℝ} (hp : 0 ≤ p) {f : M32 → ℝ≥0∞}
    (hf : ∀ δ > 0, ∃ c > 0, ∀ ξ : M32, δ ≤ ‖wedge ξ‖ → f ξ ≤ ENNReal.ofReal (c * (1 + ‖ξ‖ ^ p))) :
    ∃ C > 0, ∀ ξ : M32, Renv f ξ ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p)) := by
  obtain ⟨c, hc, hcf⟩ := hf (1 / 2) (by norm_num)
  refine ⟨c * (1 + 4 ^ p), by positivity, fun ξ => Renv_le_of_bound f ξ fun η hw hn => ?_⟩
  refine (hcf η hw).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : ‖η‖ ^ p ≤ (2 * (‖ξ‖ + 1)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hn hp
  have h2 := rpow_two_mul_add_one_le (norm_nonneg ξ) hp
  have h4 : (1 : ℝ) ≤ 4 ^ p := Real.one_le_rpow (by norm_num) hp
  have h5 : 0 ≤ ‖ξ‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
  have : 1 + ‖η‖ ^ p ≤ (1 + 4 ^ p) * (1 + ‖ξ‖ ^ p) := by nlinarith
  calc c * (1 + ‖η‖ ^ p) ≤ c * ((1 + 4 ^ p) * (1 + ‖ξ‖ ^ p)) :=
        mul_le_mul_of_nonneg_left this hc.le
    _ = c * (1 + 4 ^ p) * (1 + ‖ξ‖ ^ p) := by ring

/-- **Lemme 3.13, continuité** : une fonction rang-un convexe finie est continue. -/
theorem continuous_of_rankOneConvex {f : M32 → ℝ≥0∞} (hf : RankOneConvexOn univ f)
    (hfin : ∀ ξ, f ξ ≠ ⊤) : Continuous f := by
  have hL := locallyLipschitzOn_of_matCoordConvex isOpen_univ (fun A _ => hfin A)
    (by simpa using hf.coordConvex)
  have hc : Continuous fun ξ => (f ξ).toReal := by
    rw [continuous_iff_continuousAt]
    intro ξ
    obtain ⟨K, s, hs, hLs⟩ := hL ξ (mem_univ _)
    exact (hLs.continuousOn.continuousAt hs)
  have : f = fun ξ => ENNReal.ofReal (f ξ).toReal := funext fun ξ => (ENNReal.ofReal_toReal (hfin ξ)).symm
  rw [this]
  exact ENNReal.continuous_ofReal.comp hc

/-- **Lemme 3.13** (`BenBelgacemLemma2`) pour `W₀` : `𝓡W₀(ξ) ≤ C(1 + |ξ|ᵖ)` et `𝓡W₀` est
continue. -/
theorem Renv_W0_growth_continuous {p : ℝ} (hp : 0 < p) {W : M33 → ℝ≥0∞}
    (hgrowth : GrowthDetPos p W) :
    (∃ C > 0, ∀ ξ : M32, Renv (W0 W) ξ ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p))) ∧
      Continuous (Renv (W0 W)) := by
  obtain ⟨C, hC, hCb⟩ := Renv_growth hp.le (W0_growth hp hgrowth)
  exact ⟨⟨C, hC, hCb⟩, continuous_of_rankOneConvex (rankOneConvexOn_Renv _)
    fun ξ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCb ξ)⟩

end Sec3

end Det3D2D
