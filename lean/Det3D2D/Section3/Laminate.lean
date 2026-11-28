/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Outils pour la preuve du Lemme 3.12 : la dent de scie et la fonction laminée sur un triangle.

* `tent t u = min(t frac(u), (1-t)(1 - frac(u)))` : fonction « tente » de période `1`, de pentes
  `t` et `-(1-t)`, nulle aux entiers, 1-lipschitzienne (`lipschitzWith_tent`) ;
* `saw n t u = -(1/n) tent t (n u)` : dent de scie de période `1/n`, de pentes `-t` et `1-t`
  (`hasDerivAt_saw_*`), d'amplitude `≤ 1/n`.
-/
import Det3D2D.Section3.Equidistribution

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### La fonction tente -/

/-- La tente `min(t frac(u), (1-t)(1 - frac(u)))`. -/
noncomputable def tent (t u : ℝ) : ℝ := min (t * Int.fract u) ((1 - t) * (1 - Int.fract u))

/-- Les pièces affines `φ_m(u) = max(t (u - m), (1-t)(m - u))`. -/
noncomputable def tentPiece (t : ℝ) (m : ℤ) (u : ℝ) : ℝ := max (t * (u - m)) ((1 - t) * (m - u))

lemma tent_le_tentPiece {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℤ) (u : ℝ) :
    tent t u ≤ tentPiece t m u := by
  have hu := Int.floor_add_fract u
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  rcases le_or_gt m ⌊u⌋ with h | h
  · have hm : (m : ℝ) ≤ ⌊u⌋ := by exact_mod_cast h
    refine (min_le_left _ _).trans (le_max_of_le_left ?_)
    nlinarith
  · have hm : (⌊u⌋ : ℝ) + 1 ≤ m := by exact_mod_cast h
    refine (min_le_right _ _).trans (le_max_of_le_right ?_)
    nlinarith

lemma exists_tent_eq_tentPiece (t u : ℝ) :
    ∃ m : ℤ, tent t u = tentPiece t m u := by
  have hu := Int.floor_add_fract u
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  rcases min_choice (t * Int.fract u) ((1 - t) * (1 - Int.fract u)) with h | h
  · refine ⟨⌊u⌋, ?_⟩
    rw [tent, h, tentPiece, max_eq_left]
    · rw [Int.fract]
    · nlinarith
  · refine ⟨⌊u⌋ + 1, ?_⟩
    rw [tent, h, tentPiece, max_eq_right]
    · push_cast; congr 1; linarith
    · push_cast; nlinarith

lemma abs_tentPiece_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℤ) (u u' : ℝ) :
    |tentPiece t m u - tentPiece t m u'| ≤ |u - u'| := by
  have key : ∀ a b a' b' : ℝ, |max a b - max a' b'| ≤ max |a - a'| |b - b'| :=
    fun a b a' b' => abs_max_sub_max_le_max a b a' b'
  refine (key _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_nonneg ht0]
    calc t * |u - ↑m - (u' - ↑m)| = t * |u - u'| := by ring_nf
      _ ≤ |u - u'| := by nlinarith [abs_nonneg (u - u')]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    calc (1 - t) * |↑m - u - (↑m - u')| = (1 - t) * |u - u'| := by
          rw [show (m : ℝ) - u - (m - u') = -(u - u') by ring, abs_neg]
      _ ≤ |u - u'| := by nlinarith [abs_nonneg (u - u')]

/-- La tente est 1-lipschitzienne. -/
lemma abs_tent_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u u' : ℝ) :
    |tent t u - tent t u'| ≤ |u - u'| := by
  rw [abs_le]
  constructor
  · obtain ⟨m, hm⟩ := exists_tent_eq_tentPiece t u
    have h1 := tent_le_tentPiece ht0 ht1 m u'
    have h3 := abs_tentPiece_sub_le ht0 ht1 m u' u
    rw [abs_sub_comm u' u, abs_le] at h3
    linarith [h3.1, h3.2]
  · obtain ⟨m, hm⟩ := exists_tent_eq_tentPiece t u'
    have h1 := tent_le_tentPiece ht0 ht1 m u
    have h3 := abs_tentPiece_sub_le ht0 ht1 m u u'
    rw [abs_le] at h3
    linarith [h3.1, h3.2]

lemma tent_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) : 0 ≤ tent t u :=
  le_min (mul_nonneg ht0 (Int.fract_nonneg u))
    (mul_nonneg (by linarith) (by linarith [Int.fract_lt_one u]))

lemma tent_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) : tent t u ≤ 1 :=
  (min_le_left _ _).trans (by nlinarith [Int.fract_nonneg u, Int.fract_lt_one u])

/-! ### La dent de scie -/

/-- `saw n t u = -(1/n) tent t (n u)`. -/
noncomputable def saw (n : ℕ) (t u : ℝ) : ℝ := -(1 / (n : ℝ)) * tent t (n * u)

lemma abs_saw_sub_le {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u u' : ℝ) :
    |saw n t u - saw n t u'| ≤ |u - u'| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := abs_tent_sub_le ht0 ht1 (n * u) (n * u')
  rw [saw, saw, ← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity)]
  rw [← mul_sub, abs_mul, abs_of_pos hn'] at h
  calc 1 / (n : ℝ) * |tent t (n * u) - tent t (n * u')| ≤ 1 / n * (n * |u - u'|) := by gcongr
    _ = |u - u'| := by field_simp

lemma saw_nonpos {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) : saw n t u ≤ 0 := by
  rw [saw, neg_mul]
  exact neg_nonpos.2 (mul_nonneg (by positivity) (tent_nonneg ht0 ht1 _))

lemma neg_inv_le_saw {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    -(1 / (n : ℝ)) ≤ saw n t u := by
  rw [saw, neg_mul, neg_le_neg_iff]
  calc 1 / (n : ℝ) * tent t (n * u) ≤ 1 / n * 1 := by
        gcongr; exact tent_le_one ht0 ht1 _
    _ = 1 / n := mul_one _

/-- Première branche : si `frac(n u) ≤ 1 - t`, `saw n t u = -t (u - ⌊nu⌋/n)`. -/
lemma saw_eq_left {n : ℕ} (hn : n ≠ 0) {t u : ℝ}
    (hf : Int.fract ((n : ℝ) * u) ≤ 1 - t) :
    saw n t u = -t * u + t * ⌊(n : ℝ) * u⌋ / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hf1 := Int.fract_lt_one ((n : ℝ) * u)
  have hmin : tent t (n * u) = t * Int.fract (n * u) := by
    rw [tent, min_eq_left]; nlinarith
  rw [saw, hmin, Int.fract]
  field_simp
  ring

/-- Seconde branche : si `frac(n u) ≥ 1 - t`, `saw n t u = (1-t)(u - (⌊nu⌋+1)/n)`. -/
lemma saw_eq_right {n : ℕ} (hn : n ≠ 0) {t u : ℝ}
    (hf : 1 - t ≤ Int.fract ((n : ℝ) * u)) :
    saw n t u = (1 - t) * u - (1 - t) * (⌊(n : ℝ) * u⌋ + 1) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hf1 := Int.fract_lt_one ((n : ℝ) * u)
  have hmin : tent t (n * u) = (1 - t) * (1 - Int.fract (n * u)) := by
    rw [tent, min_eq_right]; nlinarith
  rw [saw, hmin, Int.fract]
  field_simp
  ring

/-- Si `x` est à distance `≥ δ` des « plis » et `|n ℓ y - n ℓ x| < δ`, alors `y` a la même partie
entière et est du même côté de `θ`. -/
lemma same_branch_of_kinkDist {ℓ : Sp 2 →L[ℝ] ℝ} {n : ℕ} {θ δ : ℝ} {x y : Sp 2}
    (hx : δ ≤ kinkDist ℓ n θ x) (hxy : |(n : ℝ) * ℓ y - n * ℓ x| < δ) :
    ⌊(n : ℝ) * ℓ y⌋ = ⌊(n : ℝ) * ℓ x⌋ ∧
      (Int.fract ((n : ℝ) * ℓ x) < θ → Int.fract ((n : ℝ) * ℓ y) < θ) ∧
      (θ < Int.fract ((n : ℝ) * ℓ x) → θ < Int.fract ((n : ℝ) * ℓ y)) := by
  set u := (n : ℝ) * ℓ x
  set v := (n : ℝ) * ℓ y
  have h1 : δ ≤ Int.fract u := hx.trans (min_le_left _ _)
  have h2 : δ ≤ 1 - Int.fract u := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ ≤ |Int.fract u - θ| := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [abs_lt] at hxy
  have hu := Int.floor_add_fract u
  have hfl : ⌊v⌋ = ⌊u⌋ := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hv : Int.fract v = Int.fract u + (v - u) := by
    rw [Int.fract, Int.fract, hfl]; ring
  refine ⟨hfl, fun hlt => ?_, fun hlt => ?_⟩
  · rw [abs_of_neg (by linarith)] at h3
    rw [hv]; linarith
  · rw [abs_of_pos (by linarith)] at h3
    rw [hv]; linarith

/-! ### Interpolation scalaire de Kuhn -/

variable {N : ℕ}

/-- Interpolation de Kuhn d'une fonction scalaire : `∫₀¹ G(h⌈x/h - t⌉) dt`. -/
noncomputable def sInterp (h : ℝ) (G : Sp N → ℝ) (x : Sp N) : ℝ :=
  ∫ t in (0 : ℝ)..1, G (gridPt h x t)

/-- Version vectorielle (à valeurs dans `ℝ¹`). -/
def toTgt1 (G : Sp N → ℝ) : Sp N → Tgt 1 := fun z _ => G z

lemma lipschitzWith_toTgt1 {G : Sp N → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    LipschitzWith K (toTgt1 G) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have : dist (toTgt1 G x) (toTgt1 G y) = dist (G x) (G y) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact pi_norm_const (G x - G y)
  rw [this]; exact hG.dist_le_mul x y

lemma _root_.ContinuousLinearMap.intervalIntegrable_comp' {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E}
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

lemma intervalIntegrable_comp_gridPt' {G : Sp N → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G)
    {h : ℝ} (hh : 0 < h) (x : Sp N) :
    IntervalIntegrable (fun t => G (gridPt h x t)) volume 0 1 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).intervalIntegrable_comp'
    (intervalIntegrable_comp_gridPt (lipschitzWith_toTgt1 hG) hh x)

lemma sInterp_eq_pwInterp {G : Sp N → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) {h : ℝ}
    (hh : 0 < h) (x : Sp N) : sInterp h G x = pwInterp h (toTgt1 G) x 0 := by
  have hint := intervalIntegrable_comp_gridPt (lipschitzWith_toTgt1 hG) hh x
  have hcomm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hcomm
  rw [pwInterp, ← hcomm]; rfl

lemma lipschitzWith_sInterp {G : Sp N → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) {h : ℝ}
    (hh : 0 < h) : LipschitzWith (K * N) (sInterp h G) := by
  have hL := lipschitzWith_pwInterp (lipschitzWith_toTgt1 hG) hh
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [sInterp_eq_pwInterp hG hh, sInterp_eq_pwInterp hG hh]
  refine le_trans ?_ (hL.dist_le_mul x y)
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_le_pi_norm (pwInterp h (toTgt1 G) x - pwInterp h (toTgt1 G) y) 0

lemma sInterp_eq_zero {G : Sp N → ℝ} {h : ℝ} (hh : 0 < h) {x : Sp N}
    (hx : ∀ z, ‖z - x‖ ≤ h → G z = 0) : sInterp h G x = 0 := by
  rw [sInterp]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at ht
  exact hx _ (norm_gridPt_sub_le hh x ht.1 ht.2)

lemma abs_sInterp_le {G : Sp N → ℝ} {h : ℝ} {M : ℝ} (hG : ∀ z, |G z| ≤ M) (x : Sp N) :
    |sInterp h G x| ≤ M := by
  rw [sInterp]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => G (gridPt h x t)) (C := M) (fun t _ => by
      rw [Real.norm_eq_abs]; exact hG _)
  simpa using this

/-- Sur un simplexe de Kuhn fermé, si `G` coïncide aux sommets avec une fonction affine
`c + λ`, l'interpolée coïncide avec `c + λ`. -/
theorem sInterp_eq_affine {G : Sp N → ℝ} {h : ℝ} (hh : 0 < h) {k : Fin N → ℤ}
    {σ : Equiv.Perm (Fin N)} (c : ℝ) (Λ : Sp N →L[ℝ] ℝ)
    (hG : ∀ j : Fin (N + 1), G (kuhnVertex h k σ j) = c + Λ (kuhnVertex h k σ j))
    {x : Sp N} (hx : x ∈ kuhnClosed h k σ) : sInterp h G x = c + Λ x := by
  have hint : IntervalIntegrable (fun t => gridPt h x t) volume 0 1 := by
    simpa using intervalIntegrable_comp_gridPt (m := N) (f := fun y : Sp N => y)
      LipschitzWith.id hh x
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1, G (gridPt h x t) = c + Λ (gridPt h x t) := by
    intro t ht
    obtain ⟨j, hj⟩ := gridPt_mem_kuhnVerts hx ht.1 ht.2
    rw [← hj]; exact hG j
  rw [sInterp, intervalIntegral.integral_congr_ae (g := fun t => c + Λ (gridPt h x t)) ?_]
  · rw [intervalIntegral.integral_add intervalIntegrable_const (Λ.intervalIntegrable_comp' hint),
      Λ.intervalIntegral_comp_comm hint, ← eq_integral_gridPt hh x]
    simp
  · have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h1] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    exact hcongr t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩

end Sec3

end Det3D2D
