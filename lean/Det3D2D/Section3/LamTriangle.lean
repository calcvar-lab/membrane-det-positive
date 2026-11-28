/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Lemme 3.12, construction locale : la fonction laminée sur un triangle `V = conv(v₀,v₁,v₂)`.

Dans les coordonnées de référence `z` (`x = T z`, `T = triMap v`, `V = T(refTri)`) on pose
`G(z) = max(saw_n(a · T z), -(ρ(z) - d₀)₊)` où `ρ(z) = min(1 - z₀, z₀ - z₁, z₁)` ; puis
`φ(x) = I_{1/k} G (T⁻¹ x) • b` (interpolée de Kuhn de pas `1/k`).

* `lipschitzWith_lamPhi` : `φ` est lipschitzienne, de constante indépendante de `n, k, d₀, t` ;
* `norm_lamPhi_le` : `‖φ‖ ≤ ‖b‖ / n` ;
* `lamPhi_eq_zero` : `φ = 0` sur `{ρ(T⁻¹x) < d₀/2}` (dès que `4/k ≤ d₀`), qui contient le
  complémentaire de l'intérieur de `V`.
-/
import Det3D2D.Section3.Laminate
import Det3D2D.Section3.RefinedMesh

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Formes linéaires et distance au bord du triangle de référence -/

/-- `x ↦ a · x`. -/
noncomputable def dotL (a : Sp 2) : Sp 2 →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i

lemma dotL_apply (a x : Sp 2) : dotL a x = a ⬝ᵥ x := by
  simp [dotL, dotProduct, Fin.sum_univ_two]

lemma dotL_ne_zero {a : Sp 2} (ha : a ≠ 0) : dotL a ≠ 0 := by
  intro h
  apply ha
  funext i
  have := congrArg (fun L : Sp 2 →L[ℝ] ℝ => L (Pi.single i 1)) h
  simpa [dotL_apply, dotProduct_single] using this

/-- `ρ(z) = min(1 - z₀, z₀ - z₁, z₁)`. -/
noncomputable def refRho (z : Sp 2) : ℝ := min (1 - z 0) (min (z 0 - z 1) (z 1))

lemma lipschitzWith_refRho : LipschitzWith 2 refRho := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.dist_eq, dist_eq_norm]
  have h0 := norm_le_pi_norm (z - z') 0
  have h1 := norm_le_pi_norm (z - z') 1
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h0 h1
  have hn : 0 ≤ ‖z - z'‖ := norm_nonneg _
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show 1 - z 0 - (1 - z' 0) = -(z 0 - z' 0) by ring, abs_neg]
    push_cast; linarith
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [show z 0 - z 1 - (z' 0 - z' 1) = (z 0 - z' 0) - (z 1 - z' 1) by ring]
      push_cast
      linarith [abs_sub (z 0 - z' 0) (z 1 - z' 1)]
    · push_cast; linarith

lemma refRho_pos_mem {z : Sp 2} (hz : 0 < refRho z) : z ∈ refTri := by
  simp only [refRho, lt_min_iff] at hz
  exact ⟨hz.2.2.le, by linarith [hz.2.1], by linarith [hz.1]⟩

lemma refRho_nonpos_of_not_mem_interior {z : Sp 2} (hz : z ∉ interior refTri) :
    refRho z ≤ 0 := by
  by_contra h
  push Not at h
  apply hz
  have hopen : IsOpen {z : Sp 2 | 0 < refRho z} :=
    isOpen_lt continuous_const lipschitzWith_refRho.continuous
  exact interior_maximal (fun w hw => refRho_pos_mem hw) hopen h

/-! ### La fonction `G` -/

/-- `G(z) = max(saw_n(u z), -(ρ(z) - d₀)₊)`. -/
noncomputable def lamG (n : ℕ) (t d₀ : ℝ) (u : Sp 2 → ℝ) (z : Sp 2) : ℝ :=
  max (saw n t (u z)) (-(max (refRho z - d₀) 0))

lemma lamG_eq_zero {n : ℕ} {t d₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : Sp 2 → ℝ) {z : Sp 2}
    (hz : refRho z ≤ d₀) : lamG n t d₀ u z = 0 := by
  rw [lamG, max_eq_right (sub_nonpos.2 hz), neg_zero, max_eq_right (saw_nonpos ht0 ht1 _)]

lemma lamG_eq_saw {n : ℕ} {t d₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : Sp 2 → ℝ) {z : Sp 2}
    (hz : d₀ + 1 / (n : ℝ) ≤ refRho z) : lamG n t d₀ u z = saw n t (u z) := by
  have hn : 0 ≤ 1 / (n : ℝ) := by positivity
  rw [lamG, max_eq_left]
  rw [max_eq_left (by linarith)]
  linarith [neg_inv_le_saw (n := n) ht0 ht1 (u z)]

lemma abs_lamG_le {n : ℕ} {t d₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : Sp 2 → ℝ) (z : Sp 2) :
    |lamG n t d₀ u z| ≤ 1 / (n : ℝ) := by
  have h1 : lamG n t d₀ u z ≤ 0 :=
    max_le (saw_nonpos ht0 ht1 _) (neg_nonpos.2 (le_max_right _ _))
  have h2 : -(1 / (n : ℝ)) ≤ lamG n t d₀ u z :=
    (neg_inv_le_saw ht0 ht1 _).trans (le_max_left _ _)
  rw [abs_le]; exact ⟨h2, by linarith [show 0 ≤ 1 / (n : ℝ) by positivity]⟩

lemma lipschitzWith_saw {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    LipschitzWith 1 (saw n t) := by
  refine LipschitzWith.of_dist_le_mul fun u u' => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_saw_sub_le hn ht0 ht1 u u'

lemma lipschitzWith_lamG {n : ℕ} (hn : n ≠ 0) {t d₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u : Sp 2 → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    LipschitzWith (max K 2) (lamG n t d₀ u) := by
  have h1 : LipschitzWith K fun z => saw n t (u z) := by
    simpa [Function.comp_def] using (lipschitzWith_saw hn ht0 ht1).comp hu
  have h2 : LipschitzWith 2 fun z => -(max (refRho z - d₀) 0) := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.dist_eq, show -max (refRho z - d₀) 0 - -max (refRho z' - d₀) 0 =
      -(max (refRho z - d₀) 0 - max (refRho z' - d₀) 0) by ring, abs_neg]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show refRho z - d₀ - (refRho z' - d₀) = refRho z - refRho z' by ring, ← Real.dist_eq]
    exact lipschitzWith_refRho.dist_le_mul z z'
  exact h1.max h2

/-! ### L'application affine `T` et son inverse -/

lemma triLin_injective {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) :
    Function.Injective (triLin v) := by
  intro y y' h
  apply triMap_injective hv
  simp only [triMap_apply]
  rw [← triLin_apply, ← triLin_apply, h]

/-- La partie linéaire de `T`, comme équivalence linéaire continue. -/
noncomputable def triCLE {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) : Sp 2 ≃L[ℝ] Sp 2 :=
  (LinearEquiv.ofInjectiveEndo (triLin v) (triLin_injective hv)).toContinuousLinearEquiv

lemma triCLE_apply {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (y : Sp 2) :
    triCLE hv y = triLin v y := rfl

/-- `T⁻¹ x = L⁻¹ (x - v₀)`. -/
noncomputable def triInv {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (x : Sp 2) : Sp 2 :=
  (triCLE hv).symm (x - v 0)

lemma triMap_triInv {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (x : Sp 2) :
    triMap v (triInv hv x) = x := by
  rw [triMap_apply, ← triLin_apply, ← triCLE_apply hv, triInv,
    ContinuousLinearEquiv.apply_symm_apply]
  abel

lemma triInv_triMap {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (y : Sp 2) :
    triInv hv (triMap v y) = y := by
  apply triMap_injective hv
  rw [triMap_triInv]

lemma lipschitzWith_triInv {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) :
    LipschitzWith ‖((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2)‖₊ (triInv hv) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, triInv, triInv, ← map_sub, sub_sub_sub_cancel_right]
  exact ((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2).le_opNorm (x - y)

/-- `T` comme homéomorphisme. -/
noncomputable def triHomeo {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) : Sp 2 ≃ₜ Sp 2 where
  toFun := triMap v
  invFun := triInv hv
  left_inv := triInv_triMap hv
  right_inv := triMap_triInv hv
  continuous_toFun := by
    have : (triMap v : Sp 2 → Sp 2) = fun y => v 0 + triCLE hv y := by
      funext y; rw [triMap_apply, ← triLin_apply, ← triCLE_apply hv]
    rw [this]; exact continuous_const.add (triCLE hv).continuous
  continuous_invFun := (lipschitzWith_triInv hv).continuous

lemma interior_closedTri_eq {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) :
    interior (closedTri v) = triMap v '' interior refTri := by
  rw [← triMap_image_refTri]
  exact ((triHomeo hv).image_interior refTri).symm

/-- Hors de l'intérieur de `V`, `ρ(T⁻¹ x) ≤ 0`. -/
lemma refRho_triInv_nonpos {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {x : Sp 2}
    (hx : x ∉ interior (closedTri v)) : refRho (triInv hv x) ≤ 0 := by
  refine refRho_nonpos_of_not_mem_interior fun h => hx ?_
  rw [interior_closedTri_eq hv]
  exact ⟨_, h, triMap_triInv hv x⟩

/-! ### La fonction laminée -/

/-- `u(z) = a · T z`. -/
noncomputable def lamU (v : Fin 3 → Sp 2) (a : Sp 2) (z : Sp 2) : ℝ := dotL a (triMap v z)

/-- La constante de Lipschitz de `u`. -/
noncomputable def lamUK (v : Fin 3 → Sp 2) (a : Sp 2) : ℝ≥0 :=
  ‖(dotL a).comp (LinearMap.toContinuousLinearMap (triLin v))‖₊

lemma lipschitzWith_lamU (v : Fin 3 → Sp 2) (a : Sp 2) : LipschitzWith (lamUK v a) (lamU v a) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm, lamU, lamU, ← map_sub, triMap_apply, triMap_apply,
    ← triLin_apply, ← triLin_apply, add_sub_add_left_eq_sub, ← map_sub]
  exact ((dotL a).comp (LinearMap.toContinuousLinearMap (triLin v))).le_opNorm (z - z')

/-- `φ(x) = I_{1/k} G (T⁻¹ x) • b`. -/
noncomputable def lamPhi {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3)
    (t : ℝ) (n k : ℕ) (d₀ : ℝ) (x : Sp 2) : Tgt 3 :=
  sInterp (1 / (k : ℝ)) (lamG n t d₀ (lamU v a)) (triInv hv x) • b

/-- La constante de Lipschitz de `φ` (indépendante de `n, k, d₀, t`). -/
noncomputable def lamK {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3) :
    ℝ≥0 :=
  max (lamUK v a) 2 * 2 * ‖((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2)‖₊ * ‖b‖₊

lemma lipschitzWith_lamPhi {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2)
    (b : Tgt 3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (d₀ : ℝ) : LipschitzWith (lamK hv a b) (lamPhi hv a b t n k d₀) := by
  have hG := lipschitzWith_lamG (d₀ := d₀) hn ht0 ht1 (lipschitzWith_lamU v a)
  have hI := (lipschitzWith_sInterp hG (h := 1 / (k : ℝ)) (by positivity)).comp
    (lipschitzWith_triInv hv)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, lamPhi, lamPhi, ← sub_smul, norm_smul]
  have h := hI.dist_le_mul x y
  rw [Real.dist_eq] at h
  simp only [Function.comp_apply, Nat.cast_ofNat] at h
  rw [lamK, NNReal.coe_mul, Real.norm_eq_abs]
  calc |sInterp (1 / (k : ℝ)) (lamG n t d₀ (lamU v a)) (triInv hv x) -
        sInterp (1 / (k : ℝ)) (lamG n t d₀ (lamU v a)) (triInv hv y)| * ‖b‖
      ≤ (↑(max (lamUK v a) 2 * 2 * ‖((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2)‖₊) * dist x y) * ‖b‖ := by
        gcongr
    _ = _ := by push_cast; ring

lemma norm_lamPhi_le {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n k : ℕ) (d₀ : ℝ) (x : Sp 2) :
    ‖lamPhi hv a b t n k d₀ x‖ ≤ ‖b‖ / n := by
  rw [lamPhi, norm_smul, Real.norm_eq_abs]
  calc |sInterp (1 / (k : ℝ)) (lamG n t d₀ (lamU v a)) (triInv hv x)| * ‖b‖
      ≤ 1 / (n : ℝ) * ‖b‖ := by
        gcongr; exact abs_sInterp_le (fun z => abs_lamG_le ht0 ht1 _ z) _
    _ = ‖b‖ / n := by ring

/-- `φ = 0` sur `{ρ(T⁻¹x) < d₀/2}` dès que `4/k ≤ d₀`. -/
lemma lamPhi_eq_zero {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) {k : ℕ} (hk : 0 < k) {d₀ : ℝ}
    (hkd : 4 / (k : ℝ) ≤ d₀) {x : Sp 2} (hx : refRho (triInv hv x) < d₀ / 2) :
    lamPhi hv a b t n k d₀ x = 0 := by
  rw [lamPhi, sInterp_eq_zero (by positivity) fun z hz => ?_, zero_smul]
  refine lamG_eq_zero ht0 ht1 _ ?_
  have h := lipschitzWith_refRho.dist_le_mul z (triInv hv x)
  rw [Real.dist_eq, dist_eq_norm] at h
  have h2 : refRho z ≤ refRho (triInv hv x) + 2 * (1 / (k : ℝ)) := by
    have := (le_abs_self _).trans h
    push_cast at this
    nlinarith
  have : 2 * (1 / (k : ℝ)) ≤ d₀ / 2 := by
    have : 4 / (k : ℝ) = 4 * (1 / k) := by ring
    linarith
  linarith

/-- `φ = 0` hors de l'intérieur de `V` (dès que `4/k ≤ d₀` et `d₀ > 0`). -/
lemma lamPhi_eq_zero_of_not_mem {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2)
    (b : Tgt 3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) {k : ℕ} (hk : 0 < k) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hkd : 4 / (k : ℝ) ≤ d₀) {x : Sp 2} (hx : x ∉ interior (closedTri v)) :
    lamPhi hv a b t n k d₀ x = 0 :=
  lamPhi_eq_zero hv a b ht0 ht1 n hk hkd (by linarith [refRho_triInv_nonpos hv hx])

/-! ### Affinité de `φ` sur chaque triangle raffiné -/

/-- Il existe une fonction affine prenant des valeurs prescrites aux sommets d'un simplexe de
Kuhn plan. -/
lemma exists_affine_kuhnVertex (G : Sp 2 → ℝ) {h : ℝ} (hh : h ≠ 0) (κ : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) : ∃ (c : ℝ) (Λ : Sp 2 →L[ℝ] ℝ), ∀ m : Fin 3,
      G (kuhnVertex h κ σ m) = c + Λ (kuhnVertex h κ σ m) := by
  set v : ℕ → Sp 2 := fun j => kuhnVertex h κ σ j with hv
  have e1 : v 1 = v 0 + h • (Pi.single (σ 0) 1 : Sp 2) := by
    have := kuhnVertex_succ_sub h κ σ 0
    simp only [Fin.val_zero, zero_add] at this
    rw [← this]; simp [hv]
  have e2 : v 2 = v 1 + h • (Pi.single (σ 1) 1 : Sp 2) := by
    have := kuhnVertex_succ_sub h κ σ 1
    simp only [Fin.val_one] at this
    rw [← this]; simp [hv]
  have hs : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  set Λ : Sp 2 →L[ℝ] ℝ := ((G (v 1) - G (v 0)) / h) • ContinuousLinearMap.proj (σ 0) +
    ((G (v 2) - G (v 1)) / h) • ContinuousLinearMap.proj (σ 1) with hΛ
  have h0 : Λ (h • (Pi.single (σ 0) 1 : Sp 2)) = G (v 1) - G (v 0) := by
    simp [hΛ, hs]; field_simp
  have h1 : Λ (h • (Pi.single (σ 1) 1 : Sp 2)) = G (v 2) - G (v 1) := by
    simp [hΛ, hs.symm]; field_simp
  refine ⟨G (v 0) - Λ (v 0), Λ, fun m => ?_⟩
  fin_cases m
  · simp [hv]
  · show G (v 1) = _ + Λ (v 1)
    have : Λ (v 1) = Λ (v 0) + (G (v 1) - G (v 0)) := by
      conv_lhs => rw [e1]
      rw [map_add, h0]
    linarith
  · show G (v 2) = _ + Λ (v 2)
    have h1' : Λ (v 1) = Λ (v 0) + (G (v 1) - G (v 0)) := by
      conv_lhs => rw [e1]
      rw [map_add, h0]
    have : Λ (v 2) = Λ (v 1) + (G (v 2) - G (v 1)) := by
      conv_lhs => rw [e2]
      rw [map_add, h1]
    linarith

/-- `c + Λ (T⁻¹ x)` est affine en `x`. -/
lemma affine_triInv {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (c : ℝ)
    (Λ : Sp 2 →L[ℝ] ℝ) (x : Sp 2) :
    c + Λ (triInv hv x) = (c - (Λ.comp ((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2)) (v 0)) +
      (Λ.comp ((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2)) x := by
  simp only [triInv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]
  ring

/-- **`φ` est affine sur chaque triangle raffiné** (de la forme `(c + Λ x) • b`). -/
theorem lamPhi_affine_on {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3)
    (t : ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) (d₀ : ℝ) (p : RefIdx k) :
    ∃ (c : ℝ) (Λ : Sp 2 →L[ℝ] ℝ), ∀ x ∈ closedTri (refVert v k p),
      lamPhi hv a b t n k d₀ x = (c + Λ x) • b := by
  have hh : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  obtain ⟨c, Λ, hcΛ⟩ := exists_affine_kuhnVertex (lamG n t d₀ (lamU v a)) hh.ne' p.corner p.1.2
  refine ⟨c - (Λ.comp ((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2)) (v 0),
    Λ.comp ((triCLE hv).symm : Sp 2 →L[ℝ] Sp 2), fun x hx => ?_⟩
  rw [closedTri_refVert] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [RefIdx.simplex, kuhnSimplex_eq_kuhnClosed hh] at hz
  rw [lamPhi, ← affine_triInv hv c Λ, triInv_triMap,
    sInterp_eq_affine hh c Λ (fun j => hcΛ j) hz]

lemma lamU_eq (v : Fin 3 → Sp 2) (a z : Sp 2) :
    lamU v a z = dotL a (v 0) + ((dotL a).comp (LinearMap.toContinuousLinearMap (triLin v))) z := by
  rw [lamU, triMap_apply, ← triLin_apply, map_add]; rfl

/-- Si `G = α u + β` aux sommets d'un triangle raffiné, alors `φ = (α a·x + β) • b` sur ce
triangle. -/
theorem lamPhi_eq_of_vertices {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2)
    (b : Tgt 3) (t : ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) (d₀ : ℝ) (p : RefIdx k) (α β : ℝ)
    (hG : ∀ m : Fin 3, lamG n t d₀ (lamU v a) (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m) =
      α * lamU v a (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m) + β) :
    ∀ x ∈ closedTri (refVert v k p), lamPhi hv a b t n k d₀ x = (α * dotL a x + β) • b := by
  have hh : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  intro x hx
  rw [closedTri_refVert] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [RefIdx.simplex, kuhnSimplex_eq_kuhnClosed hh] at hz
  set Λ := (dotL a).comp (LinearMap.toContinuousLinearMap (triLin v))
  have := sInterp_eq_affine (G := lamG n t d₀ (lamU v a)) hh (α * dotL a (v 0) + β) (α • Λ)
    (fun j => by
      rw [hG j, lamU_eq, smul_apply, smul_eq_mul]; ring) hz
  rw [lamPhi, triInv_triMap, this, smul_apply, smul_eq_mul,
    ← lamU, lamU_eq]
  congr 1; ring

/-- Branche gauche : `φ = (-t a·x + t M/n) • b`. -/
theorem lamPhi_eq_left {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : 0 < k) (d₀ : ℝ)
    (p : RefIdx k) (M : ℤ)
    (hρ : ∀ m : Fin 3, d₀ + 1 / (n : ℝ) ≤ refRho (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m))
    (hfl : ∀ m : Fin 3, ⌊(n : ℝ) * lamU v a (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m)⌋ = M)
    (hfr : ∀ m : Fin 3,
      Int.fract ((n : ℝ) * lamU v a (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m)) ≤ 1 - t) :
    ∀ x ∈ closedTri (refVert v k p),
      lamPhi hv a b t n k d₀ x = (-t * dotL a x + t * M / n) • b := by
  have := lamPhi_eq_of_vertices hv a b t n hk d₀ p (-t) (t * M / n) fun m => by
    rw [lamG_eq_saw ht0 ht1 _ (hρ m), saw_eq_left hn (hfr m), hfl m]
  exact this

/-- Branche droite : `φ = ((1-t) a·x - (1-t)(M+1)/n) • b`. -/
theorem lamPhi_eq_right {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (b : Tgt 3)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : 0 < k) (d₀ : ℝ)
    (p : RefIdx k) (M : ℤ)
    (hρ : ∀ m : Fin 3, d₀ + 1 / (n : ℝ) ≤ refRho (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m))
    (hfl : ∀ m : Fin 3, ⌊(n : ℝ) * lamU v a (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m)⌋ = M)
    (hfr : ∀ m : Fin 3,
      1 - t ≤ Int.fract ((n : ℝ) * lamU v a (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m))) :
    ∀ x ∈ closedTri (refVert v k p),
      lamPhi hv a b t n k d₀ x = ((1 - t) * dotL a x + -((1 - t) * (M + 1) / n)) • b := by
  have := lamPhi_eq_of_vertices hv a b t n hk d₀ p (1 - t) (-((1 - t) * (M + 1) / n)) fun m => by
    rw [lamG_eq_saw ht0 ht1 _ (hρ m), saw_eq_right hn (hfr m), hfl m]; ring
  exact this

end Sec3

end Det3D2D
