/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3 — Cadre et Lemme 3.4 (propriétés de `W₀`).

Conventions, reprises de la bibliothèque `Homogenization`
(dépôt `calcvar-lab/homogenization-beyond-convex-growth`) :
* `ℝᴺ = Sp N = Fin N → ℝ` (norme sup), `ℝᵐ = Tgt m` ;
* `𝕄^{m×N} = Mat m N = Sp N →L[ℝ] Tgt m` (norme d'opérateur), de sorte que `∇u = fderiv ℝ u` ;
* pour `ξ ∈ 𝕄^{3×2}` et `ζ ∈ ℝ³`, `(ξ | ζ) ∈ 𝕄^{3×3}` est l'application linéaire qui envoie
  `e₁, e₂` sur les colonnes `ξ₁ = ξ e₁`, `ξ₂ = ξ e₂` et `e₃` sur `ζ` (`aug ξ ζ`) ;
* `det F = LinearMap.det F` et `det (ξ | ζ) = (ξ₁ ∧ ξ₂) · ζ` (`det33_aug`).
Les normes (sup, opérateur) sont équivalentes à la norme euclidienne de l'article ; tous les
énoncés concernés sont du type « il existe une constante », donc insensibles à ce choix.
-/
import Homogenization.Basic
import Det3D2D.Section5.InfIntegral

open Set Filter Topology Matrix Homogenization
open scoped ENNReal

namespace Det3D2D

namespace Sec3

/-- `ℝ³`. -/
abbrev V3 := Tgt 3
/-- `𝕄^{3×2}`. -/
abbrev M32 := Mat 3 2
/-- `𝕄^{3×3}`. -/
abbrev M33 := Mat 3 3

/-- Colonnes de `ξ ∈ 𝕄^{3×2}` : `ξᵢ = ξ eᵢ`. -/
def col (ξ : M32) (i : Fin 2) : V3 := ξ (Pi.single i 1)

/-- `ξ₁ ∧ ξ₂`. -/
def wedge (ξ : M32) : V3 := col ξ 0 ⨯₃ col ξ 1

/-- Projection `ℝ³ → ℝ²` sur les deux premières coordonnées. -/
noncomputable def proj12 : Sp 3 →L[ℝ] Sp 2 :=
  ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 3 => ℝ) (Fin.castSucc i)

/-- `(ξ | ζ) ∈ 𝕄^{3×3}`. -/
noncomputable def aug (ξ : M32) (ζ : V3) : M33 :=
  ξ.comp proj12 + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight ζ

lemma aug_apply (ξ : M32) (ζ : V3) (x : Sp 3) :
    aug ξ ζ x = ξ (fun i => x (Fin.castSucc i)) + x 2 • ζ := rfl

lemma proj12_single0 : (fun i : Fin 2 => (Pi.single (0 : Fin 3) (1 : ℝ) : Sp 3) (Fin.castSucc i))
    = (Pi.single (0 : Fin 2) (1 : ℝ) : Sp 2) := by
  funext i; fin_cases i <;> simp

lemma proj12_single1 : (fun i : Fin 2 => (Pi.single (1 : Fin 3) (1 : ℝ) : Sp 3) (Fin.castSucc i))
    = (Pi.single (1 : Fin 2) (1 : ℝ) : Sp 2) := by
  funext i; fin_cases i <;> simp

lemma proj12_single2 : (fun i : Fin 2 => (Pi.single (2 : Fin 3) (1 : ℝ) : Sp 3) (Fin.castSucc i))
    = 0 := by
  funext i; fin_cases i <;> simp

lemma aug_e0 (ξ : M32) (ζ : V3) : aug ξ ζ (Pi.single 0 1) = col ξ 0 := by
  rw [aug_apply, proj12_single0]; simp [col]

lemma aug_e1 (ξ : M32) (ζ : V3) : aug ξ ζ (Pi.single 1 1) = col ξ 1 := by
  rw [aug_apply, proj12_single1]; simp [col]

lemma aug_e2 (ξ : M32) (ζ : V3) : aug ξ ζ (Pi.single 2 1) = ζ := by
  rw [aug_apply, proj12_single2]; simp

/-- `det F` pour `F ∈ 𝕄^{3×3}`. -/
noncomputable def det33 (F : M33) : ℝ := LinearMap.det (F : Sp 3 →ₗ[ℝ] Tgt 3)

/-- **`det (ξ | ζ) = (ξ₁ ∧ ξ₂) · ζ`.** -/
lemma det33_aug (ξ : M32) (ζ : V3) : det33 (aug ξ ζ) = wedge ξ ⬝ᵥ ζ := by
  rw [det33, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, aug_e0, aug_e1, aug_e2]
  simp [wedge, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

lemma continuous_col (i : Fin 2) : Continuous fun ξ : M32 => col ξ i :=
  continuous_eval_const _

lemma continuous_wedge : Continuous wedge := by
  have h : wedge = fun ξ : M32 => ![col ξ 0 1 * col ξ 1 2 - col ξ 0 2 * col ξ 1 1,
      col ξ 0 2 * col ξ 1 0 - col ξ 0 0 * col ξ 1 2,
      col ξ 0 0 * col ξ 1 1 - col ξ 0 1 * col ξ 1 0] := by
    funext ξ; simp [wedge, cross_apply]
  have h0 := continuous_col 0
  have h1 := continuous_col 1
  rw [h]
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma continuous_dot_wedge : Continuous fun p : M32 × V3 => wedge p.1 ⬝ᵥ p.2 :=
  (continuous_wedge.comp continuous_fst).dotProduct continuous_snd

/-! ### Normes -/

lemma norm_le_norm_aug (ξ : M32) (ζ : V3) : ‖ζ‖ ≤ ‖aug ξ ζ‖ := by
  have h := (aug ξ ζ).le_opNorm (Pi.single 2 1)
  rwa [aug_e2, Pi.norm_single, norm_one, mul_one] at h

lemma norm_aug_le (ξ : M32) (ζ : V3) : ‖aug ξ ζ‖ ≤ ‖ξ‖ + ‖ζ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [aug_apply]
  have hP : ‖(fun i : Fin 2 => x (Fin.castSucc i) : Sp 2)‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => norm_le_pi_norm x _
  have h2 : ‖x 2‖ ≤ ‖x‖ := norm_le_pi_norm x 2
  calc ‖ξ (fun i => x (Fin.castSucc i)) + x 2 • ζ‖
      ≤ ‖ξ (fun i => x (Fin.castSucc i))‖ + ‖x 2 • ζ‖ := norm_add_le _ _
    _ ≤ ‖ξ‖ * ‖x‖ + ‖x‖ * ‖ζ‖ := by
        gcongr
        · exact (ξ.le_opNorm _).trans (by gcongr)
        · rw [norm_smul]; gcongr
    _ = (‖ξ‖ + ‖ζ‖) * ‖x‖ := by ring

lemma aug_sub (ξ ξ' : M32) (ζ ζ' : V3) : aug ξ ζ - aug ξ' ζ' = aug (ξ - ξ') (ζ - ζ') := by
  ext x : 1
  simp only [_root_.sub_apply, aug_apply, smul_sub]
  abel

lemma continuous_aug : Continuous fun p : M32 × V3 => aug p.1 p.2 := by
  refine (LipschitzWith.of_dist_le_mul fun p q => ?_ : LipschitzWith 2 _).continuous
  rw [dist_eq_norm, dist_eq_norm, aug_sub]
  refine (norm_aug_le _ _).trans ?_
  have h1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have h2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  push_cast
  linarith

lemma dotProduct_self_nonneg' (v : V3) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma dotProduct_self_pos {v : V3} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg' v) (fun h => hv (dotProduct_self_eq_zero.1 h.symm))

/-- Pour la norme sup : `‖v‖² ≤ v · v`. -/
lemma norm_sq_le_dotProduct_self (v : V3) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg' v
  have : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have : v i ^ 2 = v i * v i := sq _
    rw [this, dotProduct]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = v ⬝ᵥ v := Real.sq_sqrt hnn

/-! ### Hypothèses sur `W : 𝕄^{3×3} → [0, +∞]` -/

variable (p : ℝ)

/-- Coercivité : `W(F) ≥ C |F|^p`. -/
def IsCoercive3 (W : M33 → ℝ≥0∞) : Prop :=
  ∃ C > 0, ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ W F

/-- **`Cst1`** : `W(F) = +∞ ⇔ det F ≤ 0`. -/
def DetPos (W : M33 → ℝ≥0∞) : Prop := ∀ F, W F = ⊤ ↔ det33 F ≤ 0

/-- **`Hyp3Example:m=N`** : pour tout `δ > 0` il existe `c_δ` tel que
`det F ≥ δ ⇒ W(F) ≤ c_δ (1 + |F|^p)`. -/
def GrowthDetPos (W : M33 → ℝ≥0∞) : Prop :=
  ∀ δ > 0, ∃ c > 0, ∀ F, δ ≤ det33 F → W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p))

/-- **`W_0`** : `W₀(ξ) = inf_ζ W(ξ | ζ)`. -/
noncomputable def W0 (W : M33 → ℝ≥0∞) (ξ : M32) : ℝ≥0∞ := ⨅ ζ, W (aug ξ ζ)

/-! ### Lemme 3.4 -/

variable {p}

/-- **Lemme 3.4 (continuité)** : si `W` est continue et coercive (avec `p > 0`), `W₀` est
continue. Preuve de l'article : `W₀` est s.c.s. comme infimum de fonctions continues ; elle est
s.c.i. car, par coercivité, l'infimum ne fait intervenir que des `ζ` d'un compact. -/
theorem continuous_W0 (hp : 0 < p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive3 p W) : Continuous (W0 W) := by
  obtain ⟨C, hC, hCW⟩ := hcoer
  have hWa : Continuous fun q : M32 × V3 => W (aug q.1 q.2) := hW.comp continuous_aug
  rw [continuous_iff_lower_upperSemicontinuous]
  refine ⟨fun ξ y hy => ?_, upperSemicontinuous_iInf fun ζ =>
    (hWa.comp (continuous_id.prodMk continuous_const)).upperSemicontinuous⟩
  obtain ⟨y', hyy', hy'⟩ := exists_between hy
  have hy'top : y' ≠ ⊤ := ne_top_of_lt hy'
  set R : ℝ := (y'.toReal / C) ^ p⁻¹ with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hC.le) _
  have hCR : ENNReal.ofReal (C * R ^ p) = y' := by
    rw [hR, Real.rpow_inv_rpow (div_nonneg ENNReal.toReal_nonneg hC.le) hp.ne',
      mul_div_cancel₀ _ hC.ne', ENNReal.ofReal_toReal hy'top]
  set K : Set V3 := Metric.closedBall 0 R
  set g : M32 → ℝ≥0∞ := fun ξ' => sInf ((fun ζ => W (aug ξ' ζ)) '' K)
  have hg : Continuous g :=
    (isCompact_closedBall (0 : V3) R).continuous_sInf (f := fun ξ' ζ => W (aug ξ' ζ)) hWa
  have hgξ : y' < g ξ :=
    hy'.trans_le (le_sInf fun _ ⟨ζ, _, h⟩ => h ▸ iInf_le (fun ζ => W (aug ξ ζ)) ζ)
  filter_upwards [(isOpen_lt continuous_const hg).mem_nhds hgξ] with ξ' hξ'
  refine hyy'.trans_le (le_iInf fun ζ => ?_)
  by_cases hζ : ζ ∈ K
  · exact hξ'.le.trans (sInf_le ⟨ζ, hζ, rfl⟩)
  · have hζR : R < ‖ζ‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hζ
    calc y' = ENNReal.ofReal (C * R ^ p) := hCR.symm
      _ ≤ ENNReal.ofReal (C * ‖aug ξ' ζ‖ ^ p) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le)
          exact Real.rpow_le_rpow hR0 (hζR.le.trans (norm_le_norm_aug ξ' ζ)) hp.le
      _ ≤ W (aug ξ' ζ) := hCW _

/-- **Lemme 3.4, `Adj-Infty1`** : sous `Cst1`, `W₀(ξ₁ | ξ₂) = +∞ ⇔ ξ₁ ∧ ξ₂ = 0`. -/
theorem W0_eq_top_iff {W : M33 → ℝ≥0∞} (hW : DetPos W) (ξ : M32) :
    W0 W ξ = ⊤ ↔ wedge ξ = 0 := by
  constructor
  · intro h
    by_contra hn
    have hpos : ¬ det33 (aug ξ (wedge ξ)) ≤ 0 :=
      not_le.2 (by rw [det33_aug]; exact dotProduct_self_pos hn)
    have : W (aug ξ (wedge ξ)) ≠ ⊤ := fun h' => hpos ((hW _).1 h')
    exact this (top_unique (h ▸ iInf_le (fun ζ => W (aug ξ ζ)) (wedge ξ)))
  · intro h
    refine top_unique (le_iInf fun ζ => ?_)
    rw [(hW _).2]
    simp [det33_aug, h]

/-- **Lemme 3.4, `Adj-Infty2`** : sous `Hyp3Example:m=N`, pour tout `δ > 0` il existe `c_δ`
tel que `|ξ₁ ∧ ξ₂| ≥ δ ⇒ W₀(ξ) ≤ c_δ (1 + |ξ|^p)`. -/
theorem W0_growth (hp : 0 < p) {W : M33 → ℝ≥0∞} (hW : GrowthDetPos p W) :
    ∀ δ > 0, ∃ c > 0, ∀ ξ : M32, δ ≤ ‖wedge ξ‖ →
      W0 W ξ ≤ ENNReal.ofReal (c * (1 + ‖ξ‖ ^ p)) := by
  intro δ hδ
  obtain ⟨c₁, hc₁, hW1⟩ := hW 1 one_pos
  refine ⟨c₁ * (2 : ℝ) ^ p * (1 + δ⁻¹ ^ p), by positivity, fun ξ hξ => ?_⟩
  set n := wedge ξ
  have hn0 : 0 < ‖n‖ := hδ.trans_le hξ
  have hn : n ≠ 0 := norm_pos_iff.1 hn0
  have hdd : 0 < n ⬝ᵥ n := dotProduct_self_pos hn
  set ζ : V3 := (n ⬝ᵥ n)⁻¹ • n
  have hdet : det33 (aug ξ ζ) = 1 := by
    rw [det33_aug]
    show n ⬝ᵥ ((n ⬝ᵥ n)⁻¹ • n) = 1
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdd.ne']
  have hζ : ‖ζ‖ ≤ δ⁻¹ := by
    have h1 : ‖ζ‖ = ‖n‖ / (n ⬝ᵥ n) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hdd), inv_mul_eq_div]
    have h2 : ‖n‖ ^ 2 ≤ n ⬝ᵥ n := norm_sq_le_dotProduct_self n
    rw [h1, div_le_iff₀ hdd]
    calc ‖n‖ = δ⁻¹ * (δ * ‖n‖) := by field_simp
      _ ≤ δ⁻¹ * (‖n‖ * ‖n‖) := by gcongr
      _ = δ⁻¹ * ‖n‖ ^ 2 := by ring
      _ ≤ δ⁻¹ * (n ⬝ᵥ n) := by gcongr
  -- `‖(ξ | ζ)‖^p ≤ 2^p (‖ξ‖^p + δ^{-p})`.
  have ha : 0 ≤ ‖ξ‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
  have hd : 0 ≤ δ⁻¹ ^ p := Real.rpow_nonneg (inv_nonneg.2 hδ.le) p
  have h2p : 1 ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp.le
  have hnorm : ‖aug ξ ζ‖ ^ p ≤ (2 : ℝ) ^ p * (‖ξ‖ ^ p + δ⁻¹ ^ p) := by
    have hle : ‖aug ξ ζ‖ ≤ 2 * max ‖ξ‖ δ⁻¹ := by
      have := norm_aug_le ξ ζ
      have := le_max_left ‖ξ‖ δ⁻¹
      have := le_max_right ‖ξ‖ δ⁻¹
      linarith
    calc ‖aug ξ ζ‖ ^ p ≤ (2 * max ‖ξ‖ δ⁻¹) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hle hp.le
      _ = (2 : ℝ) ^ p * (max ‖ξ‖ δ⁻¹) ^ p :=
          Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
      _ ≤ (2 : ℝ) ^ p * (‖ξ‖ ^ p + δ⁻¹ ^ p) := by
          gcongr
          rcases le_total ‖ξ‖ δ⁻¹ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
  calc W0 W ξ ≤ W (aug ξ ζ) := iInf_le _ ζ
    _ ≤ ENNReal.ofReal (c₁ * (1 + ‖aug ξ ζ‖ ^ p)) := hW1 _ (by rw [hdet])
    _ ≤ ENNReal.ofReal (c₁ * (2 : ℝ) ^ p * (1 + δ⁻¹ ^ p) * (1 + ‖ξ‖ ^ p)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hT : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
        have : 1 + ‖aug ξ ζ‖ ^ p ≤ (2 : ℝ) ^ p * (1 + δ⁻¹ ^ p) * (1 + ‖ξ‖ ^ p) := by
          have hexp : (2 : ℝ) ^ p * (1 + δ⁻¹ ^ p) * (1 + ‖ξ‖ ^ p) =
              (2 : ℝ) ^ p + (2 : ℝ) ^ p * (‖ξ‖ ^ p + δ⁻¹ ^ p) +
                (2 : ℝ) ^ p * (δ⁻¹ ^ p * ‖ξ‖ ^ p) := by ring
          rw [hexp]
          have := mul_nonneg hT (mul_nonneg hd ha)
          linarith
        calc c₁ * (1 + ‖aug ξ ζ‖ ^ p) ≤ c₁ * ((2 : ℝ) ^ p * (1 + δ⁻¹ ^ p) * (1 + ‖ξ‖ ^ p)) :=
              mul_le_mul_of_nonneg_left this hc₁.le
          _ = _ := by ring

end Sec3

end Det3D2D
