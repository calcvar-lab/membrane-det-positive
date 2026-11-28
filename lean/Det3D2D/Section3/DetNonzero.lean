/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.2.1 — Contrainte déterminant non nul : préliminaires.

* `AffData`, `AffW` : `Aff(Σ;ℝ³)` vu dans `W^{1,p}(Σ;ℝ³)` (fonctions continues affines par
  morceaux sur une famille finie d'ouverts disjoints `Vᵢ`, `|Σ ∖ ⋃ Vᵢ| = 0`, `|Σ ∩ ∂Vᵢ| = 0`) ;
  `AffStar` : `Aff_*(Σ;ℝ³)` (`∂₁ψ ∧ ∂₂ψ ≠ 0` p.p.) ;
* `Usg σ ξ j` : `U^+_{i,j}` (`σ = 1`) et `U^-_{i,j}` (`σ = -1`), propriétés
  (`Detnot=0Prop1`)–(`Detnot=0Prop4`) ;
* `exists_sign_index` : propriété (`Detnot=0Prop5`) ;
* `Gam`, `GamHat` : les multifonctions `Γ^j_ψ` et `Γ̂^j_ψ`, `CSel` : `C(Σ̄;Γ)`.

(Indexation : `1/j` de l'article est noté `1/(j+1)`, `j ∈ ℕ`.)
-/
import Det3D2D.Section3.ExtConst

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### `Aff(Σ;ℝ³)` et `Aff_*(Σ;ℝ³)` -/

/-- Une description de `u ∈ W^{1,p}(Σ;ℝ³)` comme fonction continue affine par morceaux. -/
structure AffData {P : ℝ≥0∞} {S : Set (Sp 2)} (u : W1p 2 3 P S) where
  n : ℕ
  V : Fin n → Set (Sp 2)
  ξ : Fin n → M32
  isOpen : ∀ i, IsOpen (V i)
  subset : ∀ i, V i ⊆ S
  disj : Pairwise fun i j => Disjoint (V i) (V j)
  frontier_null : ∀ i, volume (S ∩ frontier (V i)) = 0
  cover : volume (S \ ⋃ i, V i) = 0
  cont : ContinuousOn u.toFun S
  hasFDeriv : ∀ i, ∀ y ∈ V i, HasFDerivAt u.toFun (ξ i) y
  grad_eq : ∀ i, ∀ᵐ y ∂(volume.restrict (V i)), u.grad y = ξ i

/-- **`Aff(Σ;ℝ³)`** vu dans `W^{1,p}(Σ;ℝ³)`. -/
def AffW (P : ℝ≥0∞) (S : Set (Sp 2)) : Set (W1p 2 3 P S) := {u | Nonempty (AffData u)}

/-- **`Aff_*(Σ;ℝ³)`** : `ψ ∈ Aff` avec `∂₁ψ ∧ ∂₂ψ ≠ 0` p.p. -/
def AffStar (P : ℝ≥0∞) (S : Set (Sp 2)) : Set (W1p 2 3 P S) :=
  {u | u ∈ AffW P S ∧ ∀ᵐ x ∂(volume.restrict S), wedge (u.grad x) ≠ 0}

/-- **`Ī_aff`** : relaxée de `𝓘` sur `Aff(Σ;ℝ³)`. -/
noncomputable def IAff {P : ℝ≥0∞} [Fact (1 ≤ P)] {S : Set (Sp 2)} (W : M33 → ℝ≥0∞) :
    W1p 2 3 P S → ℝ≥0∞ :=
  relaxOn (AffW P S) (I0 W)

section Pieces

variable {P : ℝ≥0∞} {S : Set (Sp 2)} {u : W1p 2 3 P S}

/-- Intégrale sur `Σ` d'une fonction du gradient, morceau par morceau. -/
lemma AffData.lintegral_eq_sum (d : AffData u) (f : M32 → Sp 2 → ℝ≥0∞) :
    ∫⁻ x in S, f (u.grad x) x = ∑ i, ∫⁻ x in d.V i, f (d.ξ i) x := by
  rw [lintegral_eq_sum_pieces d.isOpen d.subset d.disj d.cover]
  refine Finset.sum_congr rfl fun i _ => lintegral_congr_ae ?_
  filter_upwards [d.grad_eq i] with x hx
  rw [hx]

lemma AffData.mem_iff (d : AffData u) {k : Fin d.n} {x : Sp 2} (hx : x ∈ d.V k) (i : Fin d.n) :
    x ∈ d.V i ↔ i = k := by
  constructor
  · intro hi
    by_contra hik
    exact Set.disjoint_left.1 (d.disj hik) hi hx
  · rintro rfl; exact hx

lemma AffData.volume_lt_top (d : AffData u) (hSb : Bornology.IsBounded S) (i : Fin d.n) :
    volume (d.V i) < ∞ :=
  (measure_mono (d.subset i)).trans_lt hSb.measure_lt_top

end Pieces

/-! ### Les ensembles `U^±_{i,j}` -/

/-- `U^σ_j(ξ) = {ζ | σ det(ξ | ζ) ≥ 1/(j+1)}`. -/
def Usg (σ : ℝ) (ξ : M32) (j : ℕ) : Set V3 := {ζ | 1 / ((j : ℝ) + 1) ≤ σ * det33 (aug ξ ζ)}

lemma det33_aug_combo (ξ : M32) (ζ ζ' : V3) (a b : ℝ) :
    det33 (aug ξ (a • ζ + b • ζ')) = a * det33 (aug ξ ζ) + b * det33 (aug ξ ζ') := by
  simp only [det33_aug, dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma det33_aug_neg (ξ : M32) (ζ : V3) : det33 (aug ξ (-ζ)) = -det33 (aug ξ ζ) := by
  simp only [det33_aug, dotProduct_neg]

/-- (`Detnot=0Prop1`) : `U^±` convexe. -/
lemma Usg_convex (σ : ℝ) (ξ : M32) (j : ℕ) : Convex ℝ (Usg σ ξ j) := by
  intro ζ hζ ζ' hζ' a b ha hb hab
  simp only [Usg, mem_ofPred_eq] at hζ hζ' ⊢
  rw [det33_aug_combo]
  have e : σ * (a * det33 (aug ξ ζ) + b * det33 (aug ξ ζ')) =
      a * (σ * det33 (aug ξ ζ)) + b * (σ * det33 (aug ξ ζ')) := by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hζ ha
  have h2 := mul_le_mul_of_nonneg_left hζ' hb
  have h3 : 1 / ((j : ℝ) + 1) = a * (1 / ((j : ℝ) + 1)) + b * (1 / ((j : ℝ) + 1)) := by
    rw [← add_mul, hab, one_mul]
  linarith

lemma Usg_isClosed (σ : ℝ) (ξ : M32) (j : ℕ) : IsClosed (Usg σ ξ j) :=
  isClosed_le continuous_const (continuous_const.mul (continuous_det_aug.comp
    (continuous_const.prodMk continuous_id)))

/-- (`Detnot=0Prop3`)–(`Detnot=0Prop4`) : `U^±` croissant en `j`. -/
lemma Usg_mono (σ : ℝ) (ξ : M32) {j j' : ℕ} (h : j ≤ j') : Usg σ ξ j ⊆ Usg σ ξ j' := by
  intro ζ hζ
  simp only [Usg, mem_ofPred_eq] at hζ ⊢
  refine le_trans ?_ hζ
  gcongr

lemma neg_mem_Usg_iff (σ : ℝ) (ξ : M32) (j : ℕ) (ζ : V3) :
    -ζ ∈ Usg σ ξ j ↔ ζ ∈ Usg (-σ) ξ j := by
  simp only [Usg, mem_ofPred_eq, det33_aug_neg]
  constructor <;> intro h <;> linarith

lemma abs_det_of_mem_Usg {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ξ : M32} {j : ℕ} {ζ : V3}
    (h : ζ ∈ Usg σ ξ j) : 1 / ((j : ℝ) + 1) ≤ |det33 (aug ξ ζ)| := by
  simp only [Usg, mem_ofPred_eq] at h
  rcases hσ with rfl | rfl
  · rw [one_mul] at h; exact h.trans (le_abs_self _)
  · rw [neg_one_mul] at h; exact h.trans (neg_le_abs _)

/-- (`Detnot=0Prop2`) et réunion : `⋃_j (U^+_j ∪ U^-_j) = {det(ξ | ·) ≠ 0}`. -/
lemma mem_iUnion_Usg_iff (ξ : M32) (ζ : V3) :
    (∃ j, ζ ∈ Usg 1 ξ j ∪ Usg (-1) ξ j) ↔ det33 (aug ξ ζ) ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩
    rcases hj with hj | hj
    · have := abs_det_of_mem_Usg (Or.inl rfl) hj; intro h0; rw [h0, abs_zero] at this
      exact absurd this (not_le.2 (by positivity))
    · have := abs_det_of_mem_Usg (Or.inr rfl) hj; intro h0; rw [h0, abs_zero] at this
      exact absurd this (not_le.2 (by positivity))
  · intro h
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (abs_pos.2 h)
    refine ⟨j, ?_⟩
    rcases le_or_gt 0 (det33 (aug ξ ζ)) with h0 | h0
    · left; simp only [Usg, mem_ofPred_eq, one_mul]; rw [abs_of_nonneg h0] at hj; exact hj.le
    · right; simp only [Usg, mem_ofPred_eq, neg_one_mul]; rw [abs_of_neg h0] at hj; exact hj.le

/-! ### Propriété (`Detnot=0Prop5`) -/

/-- Il existe `ζ̄` avec `det(ξᵢ | ζ̄) ≠ 0` pour tout `i` (une réunion finie d'hyperplans ne
recouvre pas `ℝ³`). -/
lemma exists_det_ne_zero {n : ℕ} (ξ : Fin n → M32) (hξ : ∀ i, wedge (ξ i) ≠ 0) :
    ∃ ζ : V3, ∀ i, det33 (aug (ξ i) ζ) ≠ 0 := by
  set ℓ : Fin n → V3 →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun ζ => wedge (ξ i) ⬝ᵥ ζ
      map_add' := fun a b => dotProduct_add _ a b
      map_smul' := fun c a => by simp [dotProduct_smul] }
  have hnull : ∀ i, volume (LinearMap.ker (ℓ i) : Set V3) = 0 := fun i => by
    refine Measure.addHaar_submodule _ _ fun htop => hξ i ?_
    have : wedge (ξ i) ∈ LinearMap.ker (ℓ i) := by rw [htop]; trivial
    simpa [ℓ, dotProduct_self_eq_zero] using this
  have hU : volume (⋃ i, (LinearMap.ker (ℓ i) : Set V3)) = 0 := measure_iUnion_null hnull
  by_contra hall
  push Not at hall
  have : (⋃ i, (LinearMap.ker (ℓ i) : Set V3)) = univ := by
    ext ζ
    simp only [mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker, mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hall ζ
    exact ⟨i, by simpa [ℓ, det33_aug] using hi⟩
  rw [this] at hU
  exact NeZero.ne (volume : Measure V3) (Measure.measure_univ_eq_zero.1 hU)

/-- **Propriété (`Detnot=0Prop5`)** : il existe `j_ψ` et une partition `(I⁻, I⁺)` (codée par les
signes `σᵢ ∈ {±1}`) tels que `⋂ᵢ U^{σᵢ}_{i,j} ≠ ∅` pour tout `j ≥ j_ψ`. -/
lemma exists_sign_index {n : ℕ} (ξ : Fin n → M32) (hξ : ∀ i, wedge (ξ i) ≠ 0) :
    ∃ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∃ jψ : ℕ, ∃ ζ : V3,
      ∀ j ≥ jψ, ∀ i, ζ ∈ Usg (σ i) (ξ i) j := by
  obtain ⟨ζ, hζ⟩ := exists_det_ne_zero ξ hξ
  set σ : Fin n → ℝ := fun i => if 0 < det33 (aug (ξ i) ζ) then 1 else -1
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [σ]; split_ifs <;> simp
  have hσd : ∀ i, σ i * det33 (aug (ξ i) ζ) = |det33 (aug (ξ i) ζ)| := fun i => by
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) (hζ i))]
  -- `a = minᵢ |det(ξᵢ | ζ)| > 0`
  obtain ⟨a, ha, hia⟩ : ∃ a > 0, ∀ i, a ≤ |det33 (aug (ξ i) ζ)| := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
        (fun i => |det33 (aug (ξ i) ζ)|) Finset.univ_nonempty
      exact ⟨_, abs_pos.2 (hζ i₀), fun i => hi₀ i (Finset.mem_univ _)⟩
  obtain ⟨jψ, hjψ⟩ := exists_nat_one_div_lt ha
  refine ⟨σ, hσ, jψ, ζ, fun j hj i => ?_⟩
  simp only [Usg, mem_ofPred_eq, hσd]
  refine le_trans ?_ (hia i)
  calc 1 / ((j : ℝ) + 1) ≤ 1 / ((jψ : ℝ) + 1) := by gcongr
    _ ≤ a := hjψ.le

/-! ### Les multifonctions `Γ^j_ψ`, `Γ̂^j_ψ` et `C(Σ̄;Γ)` -/

section Gam

variable {P : ℝ≥0∞} {S : Set (Sp 2)} {u : W1p 2 3 P S}

open scoped Classical in
/-- `Γ^j_ψ(x) = U^{σᵢ}_{i,j}` si `x ∈ Vᵢ`, `⋂ᵢ U^{σᵢ}_{i,j}` si `x ∈ Σ̄ ∖ V`. -/
def Gam (d : AffData u) (σ : Fin d.n → ℝ) (j : ℕ) (x : Sp 2) : Set V3 :=
  if x ∈ ⋃ i, d.V i then ⋂ (i) (_ : x ∈ d.V i), Usg (σ i) (d.ξ i) j else ⋂ i, Usg (σ i) (d.ξ i) j

open scoped Classical in
/-- `Γ̂^j_ψ(x) = U^-_{i,j} ∪ U^+_{i,j}` si `x ∈ Vᵢ`, `Γ^j_ψ(x)` si `x ∈ Σ̄ ∖ V`. -/
def GamHat (d : AffData u) (σ : Fin d.n → ℝ) (j : ℕ) (x : Sp 2) : Set V3 :=
  if x ∈ ⋃ i, d.V i then ⋂ (i) (_ : x ∈ d.V i), (Usg 1 (d.ξ i) j ∪ Usg (-1) (d.ξ i) j)
  else ⋂ i, Usg (σ i) (d.ξ i) j

/-- `C(Σ̄;Γ) = {φ ∈ C(Σ̄;ℝ³) | φ(x) ∈ Γ(x) p.p. dans Σ̄}`. -/
def CSel (S : Set (Sp 2)) (Γ : Sp 2 → Set V3) : Set (Sp 2 → V3) :=
  {φ | Continuous φ ∧ ∀ᵐ x ∂(volume.restrict (closure S)), φ x ∈ Γ x}

lemma Gam_of_mem (d : AffData u) (σ : Fin d.n → ℝ) (j : ℕ) {k : Fin d.n} {x : Sp 2}
    (hx : x ∈ d.V k) : Gam d σ j x = Usg (σ k) (d.ξ k) j := by
  rw [Gam, if_pos (mem_iUnion.2 ⟨k, hx⟩)]
  ext ζ
  simp only [mem_iInter, d.mem_iff hx]
  exact ⟨fun h => h k rfl, fun h i hi => hi ▸ h⟩

lemma GamHat_of_mem (d : AffData u) (σ : Fin d.n → ℝ) (j : ℕ) {k : Fin d.n} {x : Sp 2}
    (hx : x ∈ d.V k) : GamHat d σ j x = Usg 1 (d.ξ k) j ∪ Usg (-1) (d.ξ k) j := by
  rw [GamHat, if_pos (mem_iUnion.2 ⟨k, hx⟩)]
  ext ζ
  simp only [mem_iInter, d.mem_iff hx]
  exact ⟨fun h => h k rfl, fun h i hi => hi ▸ h⟩

lemma Gam_of_notMem (d : AffData u) (σ : Fin d.n → ℝ) (j : ℕ) {x : Sp 2}
    (hx : x ∉ ⋃ i, d.V i) : Gam d σ j x = ⋂ i, Usg (σ i) (d.ξ i) j := by
  rw [Gam, if_neg hx]

lemma Gam_subset_GamHat (d : AffData u) {σ : Fin d.n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (j : ℕ) (x : Sp 2) : Gam d σ j x ⊆ GamHat d σ j x := by
  by_cases hx : x ∈ ⋃ i, d.V i
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [Gam_of_mem d σ j hk, GamHat_of_mem d σ j hk]
    rcases hσ k with h | h <;> rw [h]
    · exact subset_union_left
    · exact subset_union_right
  · rw [Gam, GamHat, if_neg hx, if_neg hx]

lemma CSel_mono {S : Set (Sp 2)} {Γ Γ' : Sp 2 → Set V3} (h : ∀ x, Γ x ⊆ Γ' x) :
    CSel S Γ ⊆ CSel S Γ' := fun _ hφ =>
  ⟨hφ.1, hφ.2.mono fun x hx => h x hx⟩

end Gam

/-! ### Lemme `LemmeDeTnot=0` -/

/-- La fonction plateau `αₙ(x) = min(1, n d(x, Vᶜ))` de la seconde preuve du lemme. -/
noncomputable def cutV (V : Set (Sp 2)) (N : ℕ) (x : Sp 2) : ℝ :=
  min 1 (N * Metric.infDist x Vᶜ)

lemma continuous_cutV (V : Set (Sp 2)) (N : ℕ) : Continuous (cutV V N) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))

lemma cutV_nonneg (V : Set (Sp 2)) (N : ℕ) (x : Sp 2) : 0 ≤ cutV V N x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)

lemma cutV_le_one (V : Set (Sp 2)) (N : ℕ) (x : Sp 2) : cutV V N x ≤ 1 := min_le_left _ _

lemma cutV_of_notMem {V : Set (Sp 2)} {x : Sp 2} (hx : x ∉ V) (N : ℕ) : cutV V N x = 0 := by
  simp [cutV, Metric.infDist_zero_of_mem (show x ∈ Vᶜ from hx)]

lemma tendsto_cutV {V : Set (Sp 2)} (hV : IsOpen V) (hVc : (Vᶜ).Nonempty) {x : Sp 2}
    (hx : x ∈ V) : Tendsto (fun N => cutV V N x) atTop (𝓝 1) := by
  have hd : 0 < Metric.infDist x Vᶜ :=
    (Metric.infDist_pos_iff_notMem_closure hVc).1 (by
      rw [hV.isClosed_compl.closure_eq]; exact fun h => h hx)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈1 / Metric.infDist x Vᶜ⌉₊] with N hN
  have : 1 ≤ (N : ℝ) * Metric.infDist x Vᶜ := by
    have h1 : 1 / Metric.infDist x Vᶜ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rwa [div_le_iff₀ hd] at h1
  simp [cutV, min_eq_left this]

lemma compl_nonempty_of_bounded {S V : Set (Sp 2)} (hSb : Bornology.IsBounded S) (hV : V ⊆ S) :
    (Vᶜ).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  exact NormedSpace.unbounded_univ ℝ (Sp 2) (hSb.subset (h ▸ hV))

section Lemma

variable {P : ℝ≥0∞} {S : Set (Sp 2)} {u : W1p 2 3 P S}

/-- `φ_N = ζ̄ + ∑ᵢ αᵢ_N (ζᵢ - ζ̄)`. -/
noncomputable def selN (d : AffData u) (ζ₀ : V3) (ζ : Fin d.n → V3) (N : ℕ) (x : Sp 2) : V3 :=
  ζ₀ + ∑ i, cutV (d.V i) N x • (ζ i - ζ₀)

lemma continuous_selN (d : AffData u) (ζ₀ : V3) (ζ : Fin d.n → V3) (N : ℕ) :
    Continuous (selN d ζ₀ ζ N) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    (continuous_cutV _ N).smul continuous_const)

lemma selN_of_mem (d : AffData u) (ζ₀ : V3) (ζ : Fin d.n → V3) (N : ℕ) {k : Fin d.n}
    {x : Sp 2} (hx : x ∈ d.V k) : selN d ζ₀ ζ N x = ζ₀ + cutV (d.V k) N x • (ζ k - ζ₀) := by
  rw [selN, Finset.sum_eq_single k]
  · intro i _ hik
    rw [cutV_of_notMem (fun h => hik ((d.mem_iff hx i).1 h)), zero_smul]
  · simp

lemma selN_of_notMem (d : AffData u) (ζ₀ : V3) (ζ : Fin d.n → V3) (N : ℕ) {x : Sp 2}
    (hx : x ∉ ⋃ i, d.V i) : selN d ζ₀ ζ N x = ζ₀ := by
  rw [selN, Finset.sum_eq_zero fun i _ => by
    rw [cutV_of_notMem (fun h => hx (mem_iUnion.2 ⟨i, h⟩)), zero_smul], add_zero]

lemma combo_mem_Usg {σ : ℝ} {ξ : M32} {j : ℕ} {ζ₀ ζ₁ : V3} (h₀ : ζ₀ ∈ Usg σ ξ j)
    (h₁ : ζ₁ ∈ Usg σ ξ j) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ζ₀ + α • (ζ₁ - ζ₀) ∈ Usg σ ξ j := by
  have : ζ₀ + α • (ζ₁ - ζ₀) = (1 - α) • ζ₀ + α • ζ₁ := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [this]
  exact Usg_convex σ ξ j h₀ h₁ (by linarith) hα0 (by ring)

lemma norm_combo_le (ξ : M32) (ζ₀ ζ₁ : V3) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖aug ξ (ζ₀ + α • (ζ₁ - ζ₀))‖ ≤ ‖ξ‖ + ‖ζ₀‖ + ‖ζ₁ - ζ₀‖ := by
  calc ‖aug ξ (ζ₀ + α • (ζ₁ - ζ₀))‖ ≤ ‖ξ‖ + ‖ζ₀ + α • (ζ₁ - ζ₀)‖ := norm_aug_le _ _
    _ ≤ ‖ξ‖ + (‖ζ₀‖ + |α| * ‖ζ₁ - ζ₀‖) := by
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ‖ξ‖ + (‖ζ₀‖ + 1 * ‖ζ₁ - ζ₀‖) := by
        gcongr; rw [abs_of_nonneg hα0]; exact hα1
    _ = _ := by ring

/-- **Lemme `LemmeDeTnot=0`** : pour `ψ ∈ Aff_*(Σ;ℝ³)` et `j ≥ j_ψ` (i.e. `⋂ᵢ U^{σᵢ}_{i,j} ≠ ∅`),
si `W` est continue et vérifie `Hyp1Example:m=N`, alors
`inf_{φ ∈ C(Σ̄;Γ^j_ψ)} ∫_Σ W(∇ψ | φ) = ∫_Σ inf_{ζ ∈ Γ^j_ψ(x)} W(∇ψ(x) | ζ)`. -/
theorem iInf_lintegral_Gam_eq {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hgrowth : GrowthDetNe p W) (hSb : Bornology.IsBounded S) (d : AffData u)
    {σ : Fin d.n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {j : ℕ} {ζ₀ : V3}
    (hζ₀ : ∀ i, ζ₀ ∈ Usg (σ i) (d.ξ i) j) :
    ⨅ φ ∈ CSel S (Gam d σ j), ∫⁻ x in S, W (aug (u.grad x) (φ x)) =
      ∫⁻ x in S, ⨅ ζ ∈ Gam d σ j x, W (aug (u.grad x) ζ) := by
  set m : Fin d.n → ℝ≥0∞ := fun i => ⨅ ζ ∈ Usg (σ i) (d.ξ i) j, W (aug (d.ξ i) ζ) with hmdef
  have hR : ∫⁻ x in S, ⨅ ζ ∈ Gam d σ j x, W (aug (u.grad x) ζ) = ∑ i, m i * volume (d.V i) := by
    rw [d.lintegral_eq_sum (fun F x => ⨅ ζ ∈ Gam d σ j x, W (aug F ζ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setLIntegral_congr_fun (d.isOpen i).measurableSet fun x hx => by
      rw [Gam_of_mem d σ j hx], setLIntegral_const]
  refine le_antisymm ?_ ?_
  · rw [hR]
    by_cases hinf : ∃ i, volume (d.V i) ≠ 0 ∧ m i = ⊤
    · obtain ⟨i, h1, h2⟩ := hinf
      refine le_of_le_of_eq le_top (ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, ?_⟩).symm
      rw [h2, ENNReal.top_mul h1]
    push Not at hinf
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set T : ℝ≥0∞ := ∑ i, volume (d.V i)
    have hT : T ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => (d.volume_lt_top hSb i).ne
    set η : ℝ≥0∞ := (ε : ℝ≥0∞) / (T + 1)
    have hη : η ≠ 0 := ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hε.ne', by simp [hT]⟩
    have hch : ∀ i, ∃ ζ ∈ Usg (σ i) (d.ξ i) j,
        volume (d.V i) ≠ 0 → W (aug (d.ξ i) ζ) ≤ m i + η := by
      intro i
      by_cases hv : volume (d.V i) = 0
      · exact ⟨ζ₀, hζ₀ i, fun h => absurd hv h⟩
      · have hlt : m i < m i + η := ENNReal.lt_add_right (hinf i hv) hη
        obtain ⟨ζ, hlt'⟩ := iInf_lt_iff.1 hlt
        obtain ⟨hζ, hlt''⟩ := iInf_lt_iff.1 hlt'
        exact ⟨ζ, hζ, fun _ => hlt''.le⟩
    choose ζ hζU hζle using hch
    -- la suite `φ_N`
    have hmemN : ∀ N, selN d ζ₀ ζ N ∈ CSel S (Gam d σ j) := fun N => by
      refine ⟨continuous_selN d ζ₀ ζ N, Eventually.of_forall fun x => ?_⟩
      by_cases hx : x ∈ ⋃ i, d.V i
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        rw [Gam_of_mem d σ j hk, selN_of_mem d ζ₀ ζ N hk]
        exact combo_mem_Usg (hζ₀ k) (hζU k) (cutV_nonneg _ _ _) (cutV_le_one _ _ _)
      · rw [Gam_of_notMem d σ j hx, selN_of_notMem d ζ₀ ζ N hx]
        exact mem_iInter.2 hζ₀
    set f : ℕ → Fin d.n → ℝ≥0∞ := fun N i =>
      ∫⁻ x in d.V i, W (aug (d.ξ i) (ζ₀ + cutV (d.V i) N x • (ζ i - ζ₀)))
    have hLN : ∀ N, ⨅ φ ∈ CSel S (Gam d σ j), ∫⁻ x in S, W (aug (u.grad x) (φ x)) ≤
        ∑ i, f N i := fun N => by
      refine (iInf₂_le _ (hmemN N)).trans (le_of_eq ?_)
      rw [d.lintegral_eq_sum (fun F x => W (aug F (selN d ζ₀ ζ N x)))]
      refine Finset.sum_congr rfl fun i _ => setLIntegral_congr_fun (d.isOpen i).measurableSet
        fun x hx => by rw [selN_of_mem d ζ₀ ζ N hx]
    obtain ⟨c, hc, hcW⟩ := hgrowth (1 / ((j : ℝ) + 1)) (by positivity)
    have hlim : Tendsto (fun N => ∑ i, f N i) atTop
        (𝓝 (∑ i, W (aug (d.ξ i) (ζ i)) * volume (d.V i))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      set K : ℝ≥0∞ := ENNReal.ofReal (c * (1 + (‖d.ξ i‖ + ‖ζ₀‖ + ‖ζ i - ζ₀‖) ^ p))
      have hcont : Continuous fun α : ℝ => W (aug (d.ξ i) (ζ₀ + α • (ζ i - ζ₀))) :=
        hW.comp (continuous_aug.comp (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const))))
      have hKfin : ∫⁻ _ in d.V i, K ≠ ⊤ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (d.volume_lt_top hSb i).ne
      have hT' := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (d.V i))
        (fun _ => K) (fun N => (hcont.comp (continuous_cutV _ N)).measurable)
        (fun N => Eventually.of_forall fun x => by
          refine (hcW _ (abs_det_of_mem_Usg (hσ i) (combo_mem_Usg (hζ₀ i) (hζU i)
            (cutV_nonneg _ N x) (cutV_le_one _ N x)))).trans (ENNReal.ofReal_le_ofReal ?_)
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc.le
          exact Real.rpow_le_rpow (norm_nonneg _)
            (norm_combo_le _ _ _ (cutV_nonneg _ N x) (cutV_le_one _ N x)) hp)
        hKfin
        ((ae_restrict_mem (d.isOpen i).measurableSet).mono fun x hx => by
          have := (hcont.tendsto 1).comp (tendsto_cutV (d.isOpen i)
            (compl_nonempty_of_bounded hSb (d.subset i)) hx)
          simpa [Function.comp_def] using this)
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hT'
      exact hT'
    calc ⨅ φ ∈ CSel S (Gam d σ j), ∫⁻ x in S, W (aug (u.grad x) (φ x))
        ≤ ∑ i, W (aug (d.ξ i) (ζ i)) * volume (d.V i) := ge_of_tendsto' hlim hLN
      _ ≤ ∑ i, (m i + η) * volume (d.V i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hv : volume (d.V i) = 0
          · rw [hv, mul_zero, mul_zero]
          · exact mul_le_mul_left (hζle i hv) _
      _ = ∑ i, m i * volume (d.V i) + η * T := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
      _ ≤ ∑ i, m i * volume (d.V i) + ε := by
          gcongr
          calc η * T ≤ η * (T + 1) := by gcongr; exact le_self_add
            _ = ε := ENNReal.div_mul_cancel (by simp) (by simp [hT])
  · refine le_iInf₂ fun φ hφ => lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_closure hφ.2] with x hx
    exact iInf₂_le _ hx

end Lemma

/-! ### Théorème `IntermediateTheorDetNot` -/

/-- `inf_j inf_{U^σ_j} W(ξ | ·) = W₀(ξ)` (grâce à `Cst1prime` et `AdditionalCond`). -/
lemma iInf_Usg_eq_W0 {W : M33 → ℝ≥0∞} (hdet0 : DetNe W) (hsym : SymmW W) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ξ : M32) (jψ : ℕ) :
    ⨅ j ≥ jψ, ⨅ ζ ∈ Usg σ ξ j, W (aug ξ ζ) = W0 W ξ := by
  refine le_antisymm (le_iInf fun ζ => ?_) (le_iInf₂ fun j _ => le_iInf₂ fun ζ _ => iInf_le _ ζ)
  by_cases h0 : det33 (aug ξ ζ) = 0
  · rw [(hdet0 _).2 h0]; exact le_top
  obtain ⟨j₁, hj₁⟩ := (mem_iUnion_Usg_iff ξ ζ).2 h0
  set j := max j₁ jψ
  have hj : ζ ∈ Usg 1 ξ j ∪ Usg (-1) ξ j := by
    rcases hj₁ with h | h
    · exact Or.inl (Usg_mono _ _ (le_max_left _ _) h)
    · exact Or.inr (Usg_mono _ _ (le_max_left _ _) h)
  refine iInf₂_le_of_le j (le_max_right _ _) ?_
  have hsplit : ζ ∈ Usg σ ξ j ∨ -ζ ∈ Usg σ ξ j := by
    rw [neg_mem_Usg_iff]
    rcases hσ with rfl | rfl
    · exact hj
    · rw [neg_neg]; exact hj.symm
  rcases hsplit with h | h
  · exact iInf₂_le ζ h
  · exact (iInf₂_le (-ζ) h).trans_eq (hsym ξ ζ).symm

lemma Usg_antitone_iInf (W : M33 → ℝ≥0∞) (σ : ℝ) (ξ : M32) :
    Antitone fun j => ⨅ ζ ∈ Usg σ ξ j, W (aug ξ ζ) := fun _ _ hjj' =>
  iInf₂_mono' fun ζ hζ => ⟨ζ, Usg_mono σ ξ hjj' hζ, le_rfl⟩

section Intermediate

variable {P : ℝ≥0∞} {S : Set (Sp 2)} {u : W1p 2 3 P S}

/-- **Théorème `IntermediateTheorDetNot`** : représentation « non intégrale » de `𝓘` sur
`Aff_*(Σ;ℝ³)`. Si `W` est continue et vérifie `Cst1prime`, `Hyp1Example:m=N` et
`AdditionalCond`, et si `ψ ∈ Aff_*` (via `j_ψ` et `(I⁻, I⁺)` de (`Detnot=0Prop5`)), alors
`𝓘(ψ) = inf_{j ≥ j_ψ} inf_{φ ∈ C(Σ̄;Γ̂^j_ψ)} ∫_Σ W(∇ψ | φ)`. -/
theorem I0_eq_iInf_GamHat {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hdet0 : DetNe W) (hgrowth : GrowthDetNe p W) (hsym : SymmW W)
    (hSb : Bornology.IsBounded S) (d : AffData u) {σ : Fin d.n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {jψ : ℕ} {ζ₀ : V3}
    (hζ₀ : ∀ j ≥ jψ, ∀ i, ζ₀ ∈ Usg (σ i) (d.ξ i) j) :
    I0 W u = ⨅ j ≥ jψ, ⨅ φ ∈ CSel S (GamHat d σ j), ∫⁻ x in S, W (aug (u.grad x) (φ x)) := by
  refine le_antisymm (le_iInf₂ fun j _ => le_iInf₂ fun φ _ => lintegral_mono fun x =>
    iInf_le (fun ζ => W (aug (u.grad x) ζ)) (φ x)) ?_
  set m : ℕ → Fin d.n → ℝ≥0∞ := fun j i => ⨅ ζ ∈ Usg (σ i) (d.ξ i) j, W (aug (d.ξ i) ζ)
  have hle : ∀ j ≥ jψ, ⨅ φ ∈ CSel S (GamHat d σ j), ∫⁻ x in S, W (aug (u.grad x) (φ x)) ≤
      ∑ i, m j i * volume (d.V i) := by
    intro j hj
    calc ⨅ φ ∈ CSel S (GamHat d σ j), ∫⁻ x in S, W (aug (u.grad x) (φ x))
        ≤ ⨅ φ ∈ CSel S (Gam d σ j), ∫⁻ x in S, W (aug (u.grad x) (φ x)) :=
          le_iInf₂ fun φ hφ => iInf₂_le φ (CSel_mono (Gam_subset_GamHat d hσ j) hφ)
      _ = ∫⁻ x in S, ⨅ ζ ∈ Gam d σ j x, W (aug (u.grad x) ζ) :=
          iInf_lintegral_Gam_eq hp hW hgrowth hSb d hσ (hζ₀ j hj)
      _ = ∑ i, m j i * volume (d.V i) := by
          rw [d.lintegral_eq_sum (fun F x => ⨅ ζ ∈ Gam d σ j x, W (aug F ζ))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [setLIntegral_congr_fun (d.isOpen i).measurableSet fun x hx => by
            rw [Gam_of_mem d σ j hx], setLIntegral_const]
  have hlim : Tendsto (fun j => ∑ i, m j i * volume (d.V i)) atTop (𝓝 (I0 W u)) := by
    have hI : I0 W u = ∑ i, W0 W (d.ξ i) * volume (d.V i) := by
      rw [I0, d.lintegral_eq_sum (fun F _ => W0 W F)]
      exact Finset.sum_congr rfl fun i _ => setLIntegral_const _ _
    rw [hI]
    refine tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.mul_const ?_
      (Or.inr (d.volume_lt_top hSb i).ne)
    have hT := tendsto_atTop_iInf (Usg_antitone_iInf W (σ i) (d.ξ i))
    have hinf : ⨅ j, m j i = W0 W (d.ξ i) := by
      rw [← iInf_Usg_eq_W0 hdet0 hsym (hσ i) (d.ξ i) 0]
      simp [m]
    rwa [hinf] at hT
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨jψ, fun j hj =>
    (iInf₂_le (f := fun j (_ : j ≥ jψ) => ⨅ φ ∈ CSel S (GamHat d σ j),
      ∫⁻ x in S, W (aug (u.grad x) (φ x))) j hj).trans (hle j hj)⟩)

end Intermediate

end Sec3

end Det3D2D
