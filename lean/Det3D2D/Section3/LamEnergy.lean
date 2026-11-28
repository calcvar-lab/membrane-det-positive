/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Lemme 3.12, gradient de la fonction laminée sur un triangle raffiné.

* `hasFDerivAt_lamPhi` : à l'intérieur d'un triangle raffiné, `∇φ = Λ ⊗ b` ;
* `fderiv_lamPhi_good` : hors de la couche limite et loin des plis, `∇φ = -t b⊗a` ou
  `∇φ = (1-t) b⊗a` selon le côté de `θ = 1 - t` où se trouve `frac(n a·x)`.
-/
import Det3D2D.Section3.LamTriangle
import Det3D2D.Section3.LamAlgebra
import Det3D2D.Section3.KohnStrang

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

lemma ext_col {F G : M32} (h : ∀ j, col F j = col G j) : F = G := by
  ext1 y; rw [apply_eq_col, apply_eq_col, h 0, h 1]

lemma smulRight_dotL (a : Sp 2) (b : V3) : (dotL a).smulRight b = rankOne b a := by
  refine ext_col fun j => ?_
  rw [col_rankOne]
  simp [col, dotL_apply, dotProduct_single]

lemma smulRight_smul_dotL (s : ℝ) (a : Sp 2) (b : V3) :
    (s • dotL a).smulRight b = s • rankOne b a := by
  rw [← smulRight_dotL]
  ext y i
  simp [mul_assoc]

/-- Deux points d'un simplexe de Kuhn fermé sont à distance `≤ h`. -/
lemma norm_sub_le_of_mem_kuhnClosed {N : ℕ} {h : ℝ} (hh : 0 < h) {κ : Fin N → ℤ}
    {σ : Equiv.Perm (Fin N)} {z z' : Sp N} (hz : z ∈ kuhnClosed h κ σ)
    (hz' : z' ∈ kuhnClosed h κ σ) : ‖z - z'‖ ≤ h := by
  refine (pi_norm_le_iff_of_nonneg hh.le).2 fun i => ?_
  have h1 := hz.1 i
  have h2 := hz'.1 i
  simp only [kuhnFrac] at h1 h2
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have e : z i - z' i = h * ((z i / h - κ i) - (z' i / h - κ i)) := by field_simp; ring
  rw [e]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- À l'intérieur d'un triangle raffiné où `φ = (c + Λ ·) • b`, `∇φ = Λ ⊗ b`. -/
lemma hasFDerivAt_lamPhi {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3)
    (t : ℝ) (n k : ℕ) (d₀ : ℝ) (p : RefIdx k) {x : Sp 2}
    (hx : x ∈ interior (closedTri (refVert v k p))) {c : ℝ} {Λ : Sp 2 →L[ℝ] ℝ}
    (h : ∀ y ∈ closedTri (refVert v k p), lamPhi hv a b t n k d₀ y = (c + Λ y) • b) :
    HasFDerivAt (lamPhi hv a b t n k d₀) (Λ.smulRight b) x := by
  have hA : HasFDerivAt (fun y => (c + Λ y) • b) (Λ.smulRight b) x := by
    have := ((hasFDerivAt_const c x).add Λ.hasFDerivAt).smul_const b
    simpa using this
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
  exact h y hy

/-- `φ` est différentiable à l'intérieur de chaque triangle raffiné. -/
lemma differentiableAt_lamPhi {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2)
    (b : Tgt 3) (t : ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) (d₀ : ℝ) (p : RefIdx k) {x : Sp 2}
    (hx : x ∈ interior (closedTri (refVert v k p))) :
    DifferentiableAt ℝ (lamPhi hv a b t n k d₀) x := by
  obtain ⟨c, Λ, h⟩ := lamPhi_affine_on hv a b t n hk d₀ p
  exact (hasFDerivAt_lamPhi hv a b t n k d₀ p hx h).differentiableAt

/-- `∇φ` est de la forme `Λ ⊗ b`. -/
lemma fderiv_lamPhi_eq_smulRight {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2)
    (b : Tgt 3) (t : ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) (d₀ : ℝ) (p : RefIdx k) {x : Sp 2}
    (hx : x ∈ interior (closedTri (refVert v k p))) :
    ∃ Λ : Sp 2 →L[ℝ] ℝ, fderiv ℝ (lamPhi hv a b t n k d₀) x = Λ.smulRight b := by
  obtain ⟨c, Λ, h⟩ := lamPhi_affine_on hv a b t n hk d₀ p
  exact ⟨Λ, (hasFDerivAt_lamPhi hv a b t n k d₀ p hx h).fderiv⟩

/-- La valeur de `u = a · T` en `T⁻¹ x`. -/
lemma lamU_triInv {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a x : Sp 2) :
    lamU v a (triInv hv x) = dotL a x := by
  rw [lamU, triMap_triInv]

lemma abs_lamU_sub_le (v : Fin 3 → Sp 2) (a z z' : Sp 2) :
    |lamU v a z - lamU v a z'| ≤ lamUK v a * ‖z - z'‖ := by
  have := (lipschitzWith_lamU v a).dist_le_mul z z'
  rwa [Real.dist_eq, dist_eq_norm] at this

/-- **Gradient dans les zones régulières.** Si `x` est à l'intérieur d'un triangle raffiné,
loin de la couche limite (`ρ(T⁻¹x) ≥ d₀ + 1/n + 2/k`) et à distance `≥ δ` des plis, avec
`n K / k < δ`, alors `∇φ(x) = -t b⊗a` ou `(1-t) b⊗a` selon le côté de `1 - t`. -/
theorem fderiv_lamPhi_good {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2)
    (b : Tgt 3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : 0 < k)
    (d₀ : ℝ) {δ : ℝ} (hδ : (n : ℝ) * lamUK v a * (1 / (k : ℝ)) < δ) (p : RefIdx k) {x : Sp 2}
    (hx : x ∈ interior (closedTri (refVert v k p)))
    (hρ : d₀ + 1 / (n : ℝ) + 2 / (k : ℝ) ≤ refRho (triInv hv x))
    (hkink : δ ≤ kinkDist (dotL a) n (1 - t) x) :
    (Int.fract ((n : ℝ) * dotL a x) < 1 - t →
        fderiv ℝ (lamPhi hv a b t n k d₀) x = -t • rankOne b a) ∧
      (1 - t < Int.fract ((n : ℝ) * dotL a x) →
        fderiv ℝ (lamPhi hv a b t n k d₀) x = (1 - t) • rankOne b a) := by
  have hh : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set vtx : Fin 3 → Sp 2 := fun m => kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m
  have hxT : x ∈ closedTri (refVert v k p) := interior_subset hx
  have hz : triInv hv x ∈ kuhnClosed (1 / (k : ℝ)) p.corner p.1.2 := by
    rw [closedTri_refVert] at hxT
    obtain ⟨z, hz, rfl⟩ := hxT
    rw [triInv_triMap]
    rwa [RefIdx.simplex, kuhnSimplex_eq_kuhnClosed hh] at hz
  have hdist : ∀ m, ‖vtx m - triInv hv x‖ ≤ 1 / (k : ℝ) := fun m =>
    norm_sub_le_of_mem_kuhnClosed hh (kuhnVertex_mem_kuhnClosed hh.ne' _ _ _) hz
  -- couche limite
  have hρm : ∀ m, d₀ + 1 / (n : ℝ) ≤ refRho (vtx m) := by
    intro m
    have h1 := lipschitzWith_refRho.dist_le_mul (vtx m) (triInv hv x)
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h3 : refRho (triInv hv x) - refRho (vtx m) ≤ 2 * (1 / (k : ℝ)) := by
      have := (neg_le_abs (refRho (vtx m) - refRho (triInv hv x))).trans h1
      push_cast at this
      nlinarith [hdist m]
    have : 2 / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
    linarith
  -- plis
  have hu : ∀ m, |(n : ℝ) * dotL a (triMap v (vtx m)) - n * dotL a x| < δ := by
    intro m
    have h1 := abs_lamU_sub_le v a (vtx m) (triInv hv x)
    rw [lamU_triInv] at h1
    rw [← mul_sub, abs_mul, abs_of_pos hn']
    calc (n : ℝ) * |dotL a (triMap v (vtx m)) - dotL a x|
        ≤ n * (lamUK v a * (1 / (k : ℝ))) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left (hdist m) (by positivity))
      _ < δ := by linarith
  have hbr := fun m => same_branch_of_kinkDist (y := triMap v (vtx m)) hkink (hu m)
  have hδpos : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hfl : ∀ m : Fin 3, ⌊(n : ℝ) * lamU v a (vtx m)⌋ = ⌊(n : ℝ) * dotL a x⌋ := fun m =>
    (hbr m).1
  constructor
  · intro hlt
    have hfr : ∀ m : Fin 3, Int.fract ((n : ℝ) * lamU v a (vtx m)) ≤ 1 - t := fun m =>
      ((hbr m).2.1 hlt).le
    have heq := lamPhi_eq_left hv a b ht0 ht1 hn hk d₀ p _ hρm hfl hfr
    have hd := hasFDerivAt_lamPhi hv a b t n k d₀ p hx (c := t * ⌊(n : ℝ) * dotL a x⌋ / n)
      (Λ := -t • dotL a) fun y hy => by
        rw [heq y hy, smul_apply, smul_eq_mul]; ring_nf
    rw [hd.fderiv, smulRight_smul_dotL]
  · intro hlt
    have hfr : ∀ m : Fin 3, 1 - t ≤ Int.fract ((n : ℝ) * lamU v a (vtx m)) := fun m =>
      ((hbr m).2.2 hlt).le
    have heq := lamPhi_eq_right hv a b ht0 ht1 hn hk d₀ p _ hρm hfl hfr
    have hd := hasFDerivAt_lamPhi hv a b t n k d₀ p hx
      (c := -((1 - t) * (⌊(n : ℝ) * dotL a x⌋ + 1) / n))
      (Λ := (1 - t) • dotL a) fun y hy => by
        rw [heq y hy, smul_apply, smul_eq_mul]; ring_nf
    rw [hd.fderiv, smulRight_smul_dotL]

/-! ### Estimation de l'énergie sur un triangle -/

/-- La « mauvaise » zone : couche limite et voisinage des plis. -/
def lamBad {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (t : ℝ) (n k : ℕ)
    (d₀ δ : ℝ) : Set (Sp 2) :=
  {x | refRho (triInv hv x) < d₀ + 1 / (n : ℝ) + 2 / (k : ℝ)} ∪
    {x | kinkDist (dotL a) n (1 - t) x < δ}

lemma continuous_triInv {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) :
    Continuous (triInv hv) := (lipschitzWith_triInv hv).continuous

lemma measurableSet_lamBad {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (t : ℝ)
    (n k : ℕ) (d₀ δ : ℝ) : MeasurableSet (lamBad hv a t n k d₀ δ) := by
  refine MeasurableSet.union ?_ ?_
  · exact measurableSet_lt (lipschitzWith_refRho.continuous.comp (continuous_triInv hv)).measurable
      measurable_const
  · exact measurableSet_lt (measurable_kinkDist _ _ _) measurable_const

lemma measurable_fract_dotL (a : Sp 2) (n : ℕ) :
    Measurable fun x : Sp 2 => Int.fract ((n : ℝ) * dotL a x) :=
  (measurable_fract (R := ℝ)).comp (measurable_const.mul (dotL a).continuous.measurable)

lemma isCompact_closedTri (v : Fin 3 → Sp 2) : IsCompact (closedTri v) :=
  (finite_range v).isCompact_convexHull (𝕜 := ℝ)

/-- Presque tout point de `V` est intérieur à un triangle raffiné. -/
lemma ae_mem_interior_refVert (v : Fin 3 → Sp 2) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x ∂(volume.restrict (closedTri v)), ∃ p : RefIdx k,
      x ∈ interior (closedTri (refVert v k p)) := by
  rw [ae_restrict_iff' (isCompact_closedTri v).isClosed.measurableSet]
  refine measure_mono_null (t := ⋃ p : RefIdx k, frontier (closedTri (refVert v k p)))
    (fun x hx => ?_) (measure_iUnion_null fun p => (convex_convexHull ℝ _).addHaar_frontier _)
  have hx' : x ∈ closedTri v ∧ ∀ p : RefIdx k, x ∉ interior (closedTri (refVert v k p)) := by
    by_contra hc
    refine hx fun hxV => ?_
    by_contra hc'
    push Not at hc'
    exact hc ⟨hxV, hc'⟩
  obtain ⟨hxV, hno⟩ := hx'
  obtain ⟨p, hp⟩ := mem_iUnion.1 (closedTri_subset_iUnion_refVert v hk hxV)
  exact mem_iUnion.2 ⟨p, subset_closure hp, hno p⟩

lemma lintegral_indicator_const_restrict {E A : Set (Sp 2)} (hA : MeasurableSet A) (c : ℝ≥0∞) :
    ∫⁻ x in E, A.indicator (fun _ => c) x = c * volume (E ∩ A) := by
  rw [lintegral_indicator_const hA, Measure.restrict_apply hA, inter_comm]

/-- **Estimation déterministe de l'énergie laminée sur un triangle.** -/
theorem lintegral_lam_le {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {E : Set (Sp 2)}
    (hEV : E ⊆ closedTri v) (ξ : M32) (a : Sp 2) (b : V3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : 0 < k) (d₀ : ℝ) {δ : ℝ}
    (hδ : (n : ℝ) * lamUK v a * (1 / (k : ℝ)) < δ) (f : M32 → ℝ≥0∞) (C : ℝ≥0∞)
    (hC : ∀ L : Sp 2 →L[ℝ] ℝ, ‖L.smulRight b‖ ≤ lamK hv a b → f (ξ + L.smulRight b) ≤ C) :
    ∫⁻ x in E, f (ξ + fderiv ℝ (lamPhi hv a b t n k d₀) x) ≤
      f (ξ - t • rankOne b a) *
          volume (E ∩ {x | Int.fract ((n : ℝ) * dotL a x) < 1 - t}) +
        f (ξ + (1 - t) • rankOne b a) *
          volume (E ∩ {x | 1 - t ≤ Int.fract ((n : ℝ) * dotL a x)}) +
        C * volume (E ∩ lamBad hv a t n k d₀ δ) := by
  set A1 : Set (Sp 2) := {x | Int.fract ((n : ℝ) * dotL a x) < 1 - t}
  set A2 : Set (Sp 2) := {x | 1 - t ≤ Int.fract ((n : ℝ) * dotL a x)}
  set B := lamBad hv a t n k d₀ δ
  have hA1 : MeasurableSet A1 := measurableSet_lt (measurable_fract_dotL a n) measurable_const
  have hA2 : MeasurableSet A2 := measurableSet_le measurable_const (measurable_fract_dotL a n)
  have hB : MeasurableSet B := measurableSet_lamBad hv a t n k d₀ δ
  have hδpos : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hpt : ∀ᵐ x ∂(volume.restrict E), f (ξ + fderiv ℝ (lamPhi hv a b t n k d₀) x) ≤
      A1.indicator (fun _ => f (ξ - t • rankOne b a)) x +
        A2.indicator (fun _ => f (ξ + (1 - t) • rankOne b a)) x + B.indicator (fun _ => C) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hEV (ae_mem_interior_refVert v hk)]
      with x ⟨p, hp⟩
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      refine le_add_left ?_
      obtain ⟨Λ, hΛ⟩ := fderiv_lamPhi_eq_smulRight hv a b t n hk d₀ p hp
      have hnorm := norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
        (lipschitzWith_lamPhi hv a b ht0 ht1 hn hk d₀)
      rw [hΛ] at hnorm ⊢
      exact hC Λ hnorm
    · simp only [B, lamBad, mem_union, mem_ofPred_eq, not_or, not_lt] at hxB
      obtain ⟨hρ, hkink⟩ := hxB
      have hgood := fderiv_lamPhi_good hv a b ht0 ht1 hn hk d₀ hδ p hp hρ hkink
      have hne : Int.fract ((n : ℝ) * dotL a x) ≠ 1 - t := by
        intro he
        have : kinkDist (dotL a) n (1 - t) x ≤ 0 := by
          refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
          rw [he, sub_self, abs_zero]
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hgood.1 hlt, indicator_of_mem (show x ∈ A1 from hlt),
          show ξ + -t • rankOne b a = ξ - t • rankOne b a by module]
        exact le_add_right (le_add_right le_rfl)
      · rw [hgood.2 hgt, indicator_of_mem (show x ∈ A2 from hgt.le)]
        exact le_add_right (le_add_left le_rfl)
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_add_right _ (measurable_const.indicator hB),
    lintegral_add_right _ (measurable_const.indicator hA2),
    lintegral_indicator_const_restrict hA1, lintegral_indicator_const_restrict hA2,
    lintegral_indicator_const_restrict hB]

/-! ### Petitesse de la couche limite -/

lemma triInv_apply {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (x : Sp 2) (i : Fin 2) :
    triInv hv x i = (triCLE hv).symm x i - (triCLE hv).symm (v 0) i := by
  simp [triInv, map_sub]

/-- La forme linéaire `x ↦ c₀ ((L⁻¹ x) 0) + c₁ ((L⁻¹ x) 1)`. -/
noncomputable def triInvForm {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (c₀ c₁ : ℝ) :
    Sp 2 →ₗ[ℝ] ℝ :=
  (c₀ • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
    c₁ • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)).comp
    ((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2).toLinearMap

lemma triInvForm_apply {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (c₀ c₁ : ℝ) (x : Sp 2) :
    triInvForm hv c₀ c₁ x = c₀ * (triCLE hv).symm x 0 + c₁ * (triCLE hv).symm x 1 := by
  simp [triInvForm]

lemma triInvForm_ne_zero {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {c₀ c₁ : ℝ}
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) : triInvForm hv c₀ c₁ ≠ 0 := by
  intro h
  have h0 := congrArg (fun L : Sp 2 →ₗ[ℝ] ℝ => L (triCLE hv (Pi.single 0 1))) h
  have h1 := congrArg (fun L : Sp 2 →ₗ[ℝ] ℝ => L (triCLE hv (Pi.single 1 1))) h
  simp [triInvForm_apply] at h0 h1
  rcases hc with hc | hc <;> contradiction

/-- **La couche limite est petite** : `|V ∩ {ρ(T⁻¹x) < r}| → 0` quand `r → 0`. -/
theorem exists_measure_band_lt {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ r > 0, volume (closedTri v ∩ {x | refRho (triInv hv x) < r}) < ε := by
  set K : ℕ → Set (Sp 2) := fun m => closedTri v ∩ {x | refRho (triInv hv x) < 1 / ((m : ℝ) + 1)}
  have hanti : Antitone K := by
    intro m m' hmm x ⟨hx, hlt⟩
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    exact ⟨hx, show refRho (triInv hv x) < 1 / ((m : ℝ) + 1) from
      lt_of_lt_of_le hlt (one_div_le_one_div_of_le (by positivity) (by linarith))⟩
  have hcont : Continuous fun x => refRho (triInv hv x) :=
    lipschitzWith_refRho.continuous.comp (continuous_triInv hv)
  have hnm : ∀ m, NullMeasurableSet (K m) := fun m =>
    ((isCompact_closedTri v).isClosed.measurableSet.inter
      (measurableSet_lt hcont.measurable measurable_const)).nullMeasurableSet
  set w := (triCLE hv).symm (v 0)
  have hsub : (⋂ m, K m) ⊆ {x | triInvForm hv 0 1 x = w 1} ∪
      {x | triInvForm hv 1 (-1) x = w 0 - w 1} ∪ {x | triInvForm hv 1 0 x = 1 + w 0} := by
    intro x hx
    simp only [mem_iInter] at hx
    have hxV : x ∈ closedTri v := (hx 0).1
    have hρ : refRho (triInv hv x) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact absurd (hx m).2 (not_lt.2 hm.le)
    have hzT : triInv hv x ∈ refTri := by
      rw [← triMap_image_refTri] at hxV
      obtain ⟨z, hz, rfl⟩ := hxV
      rwa [triInv_triMap]
    obtain ⟨h1, h2, h3⟩ := hzT
    simp only [mem_union, mem_ofPred_eq, triInvForm_apply]
    unfold refRho at hρ
    simp only [triInv_apply] at h1 h2 h3 hρ
    rcases min_choice (1 - ((triCLE hv).symm x 0 - w 0))
      (min ((triCLE hv).symm x 0 - w 0 - ((triCLE hv).symm x 1 - w 1))
        ((triCLE hv).symm x 1 - w 1)) with h | h <;> rw [h] at hρ
    · right; linarith
    · rcases min_choice ((triCLE hv).symm x 0 - w 0 - ((triCLE hv).symm x 1 - w 1))
        ((triCLE hv).symm x 1 - w 1) with h' | h' <;> rw [h'] at hρ
      · left; right; linarith
      · left; left; linarith
  have hnull : volume (⋂ m, K m) = 0 := by
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
    · exact volume_levelSet_eq_zero _ (triInvForm_ne_zero hv (Or.inr one_ne_zero)) _
    · exact volume_levelSet_eq_zero _ (triInvForm_ne_zero hv (Or.inl one_ne_zero)) _
    · exact volume_levelSet_eq_zero _ (triInvForm_ne_zero hv (Or.inl one_ne_zero)) _
  have ht := tendsto_measure_iInter_atTop hnm hanti
    ⟨0, ne_top_of_le_ne_top (isCompact_closedTri v).measure_lt_top.ne
      (measure_mono inter_subset_left)⟩
  rw [hnull] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

/-! ### Passage à la limite -/

lemma eventually_const_mul_one_div_lt (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, c * (1 / (k : ℝ)) < δ := by
  have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  rw [mul_zero] at this
  exact this.eventually (gt_mem_nhds hδ)

/-- **Énergie de la fonction laminée sur un triangle** : pour `d₀` petit, puis `n` grand, puis
`k` grand,
`∫_E f(ξ + ∇φ) ≤ ((1-t) f(ξ - t b⊗a) + t f(ξ + (1-t) b⊗a)) |E| + ε`. -/
theorem eventually_lintegral_lam_le {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v)
    {E : Set (Sp 2)} (hE : MeasurableSet E) (hEV : E ⊆ closedTri v) (ξ : M32) {a : Sp 2}
    (ha : a ≠ 0) (b : V3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : M32 → ℝ≥0∞) {C : ℝ≥0∞}
    (hCtop : C ≠ ∞)
    (hC : ∀ L : Sp 2 →L[ℝ] ℝ, ‖L.smulRight b‖ ≤ lamK hv a b → f (ξ + L.smulRight b) ≤ C)
    (hA : f (ξ - t • rankOne b a) ≠ ∞) (hB : f (ξ + (1 - t) • rankOne b a) ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∀ᶠ d₀ in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∫⁻ x in E, f (ξ + fderiv ℝ (lamPhi hv a b t n k d₀) x) ≤
        (ENNReal.ofReal (1 - t) * f (ξ - t • rankOne b a) +
          ENNReal.ofReal t * f (ξ + (1 - t) • rankOne b a)) * volume E + ε := by
  set fA := f (ξ - t • rankOne b a)
  set fB := f (ξ + (1 - t) • rankOne b a)
  have hEf : volume E ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedTri v).measure_lt_top.ne (measure_mono hEV)
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη0, hηC⟩ := ENNReal.exists_pos_mul_lt hCtop hε2.ne'
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη0.ne'
  obtain ⟨r₀, hr₀, hband⟩ := exists_measure_band_lt hv hη2
  set A1 : ℕ → Set (Sp 2) := fun n => {x | Int.fract ((n : ℝ) * dotL a x) < 1 - t}
  set A2 : ℕ → Set (Sp 2) := fun n => {x | 1 - t ≤ Int.fract ((n : ℝ) * dotL a x)}
  have hA1 : ∀ n, MeasurableSet (A1 n) := fun n =>
    measurableSet_lt (measurable_fract_dotL a n) measurable_const
  have hcompl : ∀ n, volume (E ∩ A2 n) = volume E - volume (E ∩ A1 n) := by
    intro n
    have : E ∩ A2 n = E \ (E ∩ A1 n) := by
      ext x; simp [A1, A2, not_lt]
    rw [this, measure_sdiff inter_subset_left (hE.inter (hA1 n)).nullMeasurableSet
      (ne_top_of_le_ne_top hEf (measure_mono inter_subset_left))]
  have h1 := tendsto_measure_inter_fract_lt hE hEf (dotL a) (dotL_ne_zero ha)
    (θ := 1 - t) (by linarith)
  set L' := fA * (ENNReal.ofReal (1 - t) * volume E) +
    fB * (volume E - ENNReal.ofReal (1 - t) * volume E)
  have hg : Tendsto (fun n : ℕ => fA * volume (E ∩ A1 n) + fB * volume (E ∩ A2 n)) atTop
      (𝓝 L') := by
    simp_rw [hcompl]
    exact (ENNReal.Tendsto.const_mul h1 (Or.inr hA)).add
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl hEf))
        (Or.inr hB))
  have hL : L' = (ENNReal.ofReal (1 - t) * fA + ENNReal.ofReal t * fB) * volume E := by
    have : volume E - ENNReal.ofReal (1 - t) * volume E = ENNReal.ofReal t * volume E := by
      have e1 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - t) = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
        congr 1; ring
      rw [← e1, ENNReal.sub_mul (fun _ _ => hEf), one_mul]
    simp only [L', this]
    ring
  have hLfin : L' ≠ ∞ := by
    rw [hL]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB⟩) hEf
  have hev_n := hg.eventually (gt_mem_nhds (ENNReal.lt_add_right hLfin hε2.ne'))
  have hr3 : 0 < r₀ / 3 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hr3] with d₀ hd₀
  filter_upwards [hev_n, eventually_ge_atTop 1, eventually_const_mul_one_div_lt 1 hr3]
    with n hgn hn1 hnr
  have hn0 : n ≠ 0 := by omega
  obtain ⟨δ, hδ0, hkink⟩ := exists_measure_kinkDist_lt hE hEf (dotL a) (dotL_ne_zero ha) hn0
    (1 - t) hη2
  filter_upwards [eventually_ge_atTop 1, eventually_const_mul_one_div_lt ((n : ℝ) * lamUK v a) hδ0,
    eventually_const_mul_one_div_lt 2 hr3] with k hk1 hkδ hkr
  have hk : 0 < k := hk1
  have hmain := lintegral_lam_le hv hEV ξ a b ht0 ht1 hn0 hk d₀ hkδ f C hC
  have hbad : volume (E ∩ lamBad hv a t n k d₀ δ) < η := by
    have hsub : E ∩ lamBad hv a t n k d₀ δ ⊆
        (closedTri v ∩ {x | refRho (triInv hv x) < r₀}) ∪ (E ∩ {x | kinkDist (dotL a) n (1 - t) x < δ}) := by
      rintro x ⟨hxE, hx | hx⟩
      · refine Or.inl ⟨hEV hxE, ?_⟩
        simp only [mem_ofPred_eq] at hx ⊢
        have : 2 / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
        linarith [hd₀.2]
      · exact Or.inr ⟨hxE, hx⟩
    calc volume (E ∩ lamBad hv a t n k d₀ δ)
        ≤ volume (closedTri v ∩ {x | refRho (triInv hv x) < r₀}) +
            volume (E ∩ {x | kinkDist (dotL a) n (1 - t) x < δ}) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ < η / 2 + η / 2 := ENNReal.add_lt_add hband hkink
      _ = η := ENNReal.add_halves η
  have hCbad : C * volume (E ∩ lamBad hv a t n k d₀ δ) ≤ ε / 2 := by
    calc C * volume (E ∩ lamBad hv a t n k d₀ δ) ≤ C * η := by gcongr
      _ = η * C := mul_comm _ _
      _ ≤ ε / 2 := hηC.le
  rw [← hL]
  calc _ ≤ _ := hmain
    _ ≤ (L' + ε / 2) + ε / 2 := add_le_add hgn.le hCbad
    _ = L' + ε := by rw [add_assoc, ENNReal.add_halves]

end Sec3

end Det3D2D
