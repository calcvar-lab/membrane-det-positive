/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Lemme 3.12, algèbre de la lamination. Pour `ξ ∈ M^{3×2}` de rang 2 (`n = ξ₁ ∧ ξ₂ ≠ 0`) et une
direction `b ∈ ℝ³` avec `n · b ≠ 0` :

* `wedge_add_smulRight_dot` : `(ξ + b ⊗ L)₁ ∧ (ξ + b ⊗ L)₂ · b = n · b` pour toute forme `L` ;
  en particulier `|ξ' ∧| ≥ |n·b| / (3‖b‖)` uniformément (`norm_wedge_add_smulRight_ge`) ;
* `injective_affine_add_smul` : `x ↦ c + ξ x + g(x) b` est injective, quelle que soit `g`.
-/
import Det3D2D.Section3.Prop3

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal Matrix

namespace Det3D2D

namespace Sec3

lemma col_add_smulRight (ξ : M32) (L : Sp 2 →L[ℝ] ℝ) (b : V3) (i : Fin 2) :
    col (ξ + L.smulRight b) i = col ξ i + L (Pi.single i 1) • b := by
  simp [col]

lemma apply_eq_col (ξ : M32) (y : Sp 2) : ξ y = y 0 • col ξ 0 + y 1 • col ξ 1 := by
  conv_lhs => rw [show y = y 0 • (Pi.single 0 1 : Sp 2) + y 1 • (Pi.single 1 1 : Sp 2) by
    funext i; fin_cases i <;> simp]
  rw [map_add, map_smul, map_smul]; rfl

lemma wedge_dot_apply (ξ : M32) (y : Sp 2) : wedge ξ ⬝ᵥ ξ y = 0 := by
  rw [apply_eq_col, dotProduct_add, dotProduct_smul, dotProduct_smul, wedge, dotProduct_comm,
    dot_self_cross, dotProduct_comm, dot_cross_self]
  simp

lemma wedge_add_smulRight_dot (ξ : M32) (L : Sp 2 →L[ℝ] ℝ) (b : V3) :
    wedge (ξ + L.smulRight b) ⬝ᵥ b = wedge ξ ⬝ᵥ b := by
  simp only [wedge, col_add_smulRight, cross_apply, dotProduct, Fin.sum_univ_three]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma norm_wedge_ge (F : M32) {b : V3} (hb : b ≠ 0) :
    |wedge F ⬝ᵥ b| / (3 * ‖b‖) ≤ ‖wedge F‖ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  rw [div_le_iff₀ (by positivity)]
  have := abs_dotProduct_le (wedge F) b
  linarith

/-- Minoration uniforme de `|ξ' ∧|` pour `ξ' = ξ + b ⊗ L`. -/
lemma norm_wedge_add_smulRight_ge (ξ : M32) (L : Sp 2 →L[ℝ] ℝ) {b : V3} (hb : b ≠ 0) :
    |wedge ξ ⬝ᵥ b| / (3 * ‖b‖) ≤ ‖wedge (ξ + L.smulRight b)‖ := by
  rw [← wedge_add_smulRight_dot ξ L b]
  exact norm_wedge_ge _ hb

lemma smul_wedge_eq_cross (ξ : M32) (y : Sp 2) : y 0 • wedge ξ = ξ y ⨯₃ col ξ 1 := by
  rw [apply_eq_col, wedge]
  funext i
  fin_cases i <;> simp [cross_apply]

lemma smul_wedge_eq_cross' (ξ : M32) (y : Sp 2) : y 1 • wedge ξ = col ξ 0 ⨯₃ ξ y := by
  rw [apply_eq_col, wedge]
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring_nf

/-- Si `ξ₁ ∧ ξ₂ ≠ 0`, `ξ` est injective. -/
lemma eq_zero_of_wedge_ne_zero {ξ : M32} (hξ : wedge ξ ≠ 0) {y : Sp 2} (hy : ξ y = 0) : y = 0 := by
  have h0 := smul_wedge_eq_cross ξ y
  have h1 := smul_wedge_eq_cross' ξ y
  rw [hy] at h0 h1
  have hz0 : (0 : V3) ⨯₃ col ξ 1 = 0 := by funext i; fin_cases i <;> simp
  have hz1 : col ξ 0 ⨯₃ (0 : V3) = 0 := by funext i; fin_cases i <;> simp
  rw [hz0] at h0
  rw [hz1] at h1
  have e0 := (smul_eq_zero.1 h0).resolve_right hξ
  have e1 := (smul_eq_zero.1 h1).resolve_right hξ
  funext i; fin_cases i <;> simp [e0, e1]

/-- **Injectivité de la lamination** : `x ↦ c + ξ x + g(x) b` est injective dès que
`ξ₁ ∧ ξ₂ ≠ 0` et (`b = 0` ou `(ξ₁ ∧ ξ₂) · b ≠ 0`). -/
theorem injective_affine_add_smul {ξ : M32} (hξ : wedge ξ ≠ 0) {b : V3}
    (hb : b = 0 ∨ wedge ξ ⬝ᵥ b ≠ 0) (c : V3) (g : Sp 2 → ℝ) :
    Function.Injective fun x => c + ξ x + g x • b := by
  intro x y hxy
  have h1 : ξ (x - y) = (g y - g x) • b := by
    rw [map_sub, sub_smul]
    have := congrArg (fun w => w - c) hxy
    linear_combination (norm := module) this
  have hgeq : (g y - g x) • b = 0 := by
    rcases hb with hb | hb
    · simp [hb]
    · have := congrArg (fun w => wedge ξ ⬝ᵥ w) h1
      simp only [wedge_dot_apply, dotProduct_smul, smul_eq_mul] at this
      have hz : g y - g x = 0 := (mul_eq_zero.1 this.symm).resolve_right hb
      rw [hz, zero_smul]
  rw [hgeq] at h1
  exact sub_eq_zero.1 (eq_zero_of_wedge_ne_zero hξ h1)

end Sec3

end Det3D2D
