/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Outils pour la preuve du Lemme 3.12 : la triangulation de Kuhn est un complexe simplicial.

On utilise l'interpolation de Kuhn de `Homogenization.PwAffineInterp`. Résultats :
* `kuhnClosed` : simplexe de Kuhn fermé, décrit par les coordonnées fractionnaires ;
* `kuhnSimplex_subset_kuhnClosed` : l'enveloppe convexe des sommets y est contenue ;
* `gridPt_eq_kuhnVertex_of_mem_closed` : pour `x` dans le simplexe fermé et `t ∈ ]0,1[`, le point
  arrondi `gridPt h x t` est un sommet du simplexe ;
* `eq_integral_gridPt` : `x = ∫₀¹ gridPt h x t dt` ;
* `mem_convexHull_of_gridPt_mem` : si tous les points arrondis sont dans un ensemble fini `C`,
  alors `x ∈ conv C` (« argument du porteur ») ;
* `kuhnSimplex_inter` : deux simplexes de Kuhn fermés se coupent suivant l'enveloppe convexe de
  leurs sommets communs.
-/
import Det3D2D.Section3.KohnStrang
import Homogenization.PwAffineInterp

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {N : ℕ}

/-- Simplexe de Kuhn fermé (coordonnées fractionnaires dans `[0,1]`, décroissantes selon `σ`). -/
def kuhnClosed (h : ℝ) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) : Set (Sp N) :=
  {x | (∀ i, 0 ≤ kuhnFrac h k x i ∧ kuhnFrac h k x i ≤ 1) ∧
    Antitone fun j => kuhnFrac h k x (σ j)}

/-- Les `N + 1` sommets du simplexe de Kuhn. -/
def kuhnVerts (h : ℝ) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) : Set (Sp N) :=
  range fun j : Fin (N + 1) => kuhnVertex h k σ j

/-- Simplexe de Kuhn (enveloppe convexe des sommets). -/
def kuhnSimplex (h : ℝ) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) : Set (Sp N) :=
  convexHull ℝ (kuhnVerts h k σ)

lemma kuhnFrac_kuhnVertex {h : ℝ} (hh : h ≠ 0) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N))
    (j : ℕ) (i : Fin N) :
    kuhnFrac h k (kuhnVertex h k σ j) i = if ((σ.symm i : Fin N) : ℕ) < j then 1 else 0 := by
  simp only [kuhnFrac, kuhnVertex]
  field_simp
  ring

lemma kuhnFrac_combo (h : ℝ) (k : Fin N → ℤ) (x y : Sp N) {a b : ℝ} (hab : a + b = 1)
    (i : Fin N) :
    kuhnFrac h k (a • x + b • y) i = a * kuhnFrac h k x i + b * kuhnFrac h k y i := by
  simp only [kuhnFrac, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (k i : ℝ) * hab

lemma convex_kuhnClosed (h : ℝ) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    Convex ℝ (kuhnClosed h k σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun j j' hjj => ?_⟩
  · rw [kuhnFrac_combo h k x y hab]
    obtain ⟨hx0, hx1⟩ := hx.1 i
    obtain ⟨hy0, hy1⟩ := hy.1 i
    constructor
    · positivity
    · nlinarith
  · simp only [kuhnFrac_combo h k x y hab]
    have h1 := hx.2 hjj
    have h2 := hy.2 hjj
    simp only at h1 h2
    nlinarith

lemma kuhnVertex_mem_kuhnClosed {h : ℝ} (hh : h ≠ 0) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N))
    (j : ℕ) : kuhnVertex h k σ j ∈ kuhnClosed h k σ := by
  refine ⟨fun i => ?_, fun a b hab => ?_⟩
  · rw [kuhnFrac_kuhnVertex hh]
    split_ifs <;> norm_num
  · simp only [kuhnFrac_kuhnVertex hh, Equiv.symm_apply_apply]
    split_ifs with h1 h2 <;> try norm_num
    exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hab) h1) h2

lemma kuhnSimplex_subset_kuhnClosed {h : ℝ} (hh : h ≠ 0) (k : Fin N → ℤ)
    (σ : Equiv.Perm (Fin N)) : kuhnSimplex h k σ ⊆ kuhnClosed h k σ :=
  convexHull_min (range_subset_iff.2 fun j => kuhnVertex_mem_kuhnClosed hh k σ j)
    (convex_kuhnClosed h k σ)

/-- Sur le simplexe de Kuhn **fermé**, pour `t ∈ ]0,1[`, le point arrondi est un sommet. -/
theorem gridPt_eq_kuhnVertex_of_mem_closed {h : ℝ} {k : Fin N → ℤ}
    {σ : Equiv.Perm (Fin N)} {x : Sp N} (hx : x ∈ kuhnClosed h k σ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    gridPt h x t = kuhnVertex h k σ
      (Finset.univ.filter fun j => t < kuhnFrac h k x (σ j)).card := by
  funext i
  have hiff := lt_antitone_iff_lt_card hx.2 t (σ.symm i)
  simp only [Equiv.apply_symm_apply] at hiff
  simp only [gridPt, kuhnVertex]
  congr 1
  have e : x i / h - t = (kuhnFrac h k x i - t) + (k i : ℤ) := by
    simp only [kuhnFrac]; ring
  rw [e, Int.ceil_add_intCast]
  push_cast
  have hy := hx.1 i
  by_cases hti : t < kuhnFrac h k x i
  · rw [if_pos (hiff.1 hti)]
    have : ⌈kuhnFrac h k x i - t⌉ = 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; push_cast; ring
  · rw [if_neg (fun h' => hti (hiff.2 h'))]
    have : ⌈kuhnFrac h k x i - t⌉ = 0 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [not_lt.1 hti]
    rw [this]; push_cast; ring

lemma gridPt_mem_kuhnVerts {h : ℝ} {k : Fin N → ℤ} {σ : Equiv.Perm (Fin N)}
    {x : Sp N} (hx : x ∈ kuhnClosed h k σ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    gridPt h x t ∈ kuhnVerts h k σ := by
  rw [gridPt_eq_kuhnVertex_of_mem_closed hx ht0 ht1]
  set J := (Finset.univ.filter fun j => t < kuhnFrac h k x (σ j)).card
  have hJ : J < N + 1 := by
    have := Finset.card_le_univ (Finset.univ.filter fun j => t < kuhnFrac h k x (σ j))
    simp only [Fintype.card_fin] at this
    omega
  exact ⟨⟨J, hJ⟩, rfl⟩

/-- `x = ∫₀¹ gridPt h x t dt`. -/
theorem eq_integral_gridPt {h : ℝ} (hh : 0 < h) (x : Sp N) :
    x = ∫ t in (0 : ℝ)..1, gridPt h x t := by
  have hint : IntervalIntegrable (fun t => gridPt h x t) volume 0 1 := by
    simpa using intervalIntegrable_comp_gridPt (m := N) (f := fun y : Sp N => y)
      LipschitzWith.id hh x
  funext i
  have hcomm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hcomm
  rw [← hcomm]
  simp only [gridPt]
  rw [intervalIntegral.integral_const_mul, integral_ceil_sub]
  field_simp

/-- **Argument du porteur** : si `gridPt h x t ∈ C` pour tout `t ∈ ]0,1[`, `C` fini, alors
`x ∈ conv C`. -/
theorem mem_convexHull_of_gridPt_mem {h : ℝ} (hh : 0 < h) {x : Sp N} {C : Set (Sp N)}
    (hC : C.Finite) (hmem : ∀ t ∈ Ioo (0 : ℝ) 1, gridPt h x t ∈ C) : x ∈ convexHull ℝ C := by
  have hint : IntervalIntegrable (fun t => gridPt h x t) volume 0 1 := by
    simpa using intervalIntegrable_comp_gridPt (m := N) (f := fun y : Sp N => y)
      LipschitzWith.id hh x
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  rw [eq_integral_gridPt hh x, intervalIntegral.integral_of_le zero_le_one]
  refine Convex.integral_mem (convex_convexHull ℝ C) (hC.isCompact_convexHull (𝕜 := ℝ)).isClosed ?_
    (hint.1)
  have hne : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ≠ 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [this] with t ht _ using ht
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht ht1
  exact subset_convexHull ℝ C (hmem t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩)

lemma kuhnVerts_finite (h : ℝ) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    (kuhnVerts h k σ).Finite := finite_range _

/-- **Face commune** : deux simplexes de Kuhn fermés se coupent suivant l'enveloppe convexe de
leurs sommets communs. -/
theorem kuhnSimplex_inter {h : ℝ} (hh : 0 < h) (k k' : Fin N → ℤ) (σ σ' : Equiv.Perm (Fin N)) :
    kuhnSimplex h k σ ∩ kuhnSimplex h k' σ' =
      convexHull ℝ (kuhnVerts h k σ ∩ kuhnVerts h k' σ') := by
  apply Subset.antisymm
  · rintro x ⟨hx, hx'⟩
    have hc := kuhnSimplex_subset_kuhnClosed hh.ne' k σ hx
    have hc' := kuhnSimplex_subset_kuhnClosed hh.ne' k' σ' hx'
    exact mem_convexHull_of_gridPt_mem hh ((kuhnVerts_finite h k σ).inter_of_left _)
      fun t ht => ⟨gridPt_mem_kuhnVerts hc ht.1 ht.2, gridPt_mem_kuhnVerts hc' ht.1 ht.2⟩
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

/-- Le simplexe de Kuhn fermé est l'enveloppe convexe de ses sommets. -/
theorem kuhnSimplex_eq_kuhnClosed {h : ℝ} (hh : 0 < h) (k : Fin N → ℤ)
    (σ : Equiv.Perm (Fin N)) : kuhnSimplex h k σ = kuhnClosed h k σ := by
  refine Subset.antisymm (kuhnSimplex_subset_kuhnClosed hh.ne' k σ) fun x hx => ?_
  exact mem_convexHull_of_gridPt_mem hh (kuhnVerts_finite h k σ)
    fun t ht => gridPt_mem_kuhnVerts hx ht.1 ht.2

/-! ### Le triangle de référence `T₀ = conv{(0,0), (1,0), (1,1)}` et sa grille -/

/-- Les sommets du triangle de référence. -/
def refCorner : Fin 3 → Sp 2 := ![![0, 0], ![1, 0], ![1, 1]]

/-- Le triangle de référence `{0 ≤ y₂ ≤ y₁ ≤ 1}`. -/
def refTri : Set (Sp 2) := {y | 0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ 1}

lemma convexHull_refCorner : convexHull ℝ (range refCorner) = refTri := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [refCorner, refTri]
    · intro x hx y hy a b ha hb hab
      simp only [refTri, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := hy
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ![1 - y 0, y 0 - y 1, y 1] i := by
      intro i _; fin_cases i <;> simp <;> linarith
    have hs : ∑ i, ![1 - y 0, y 0 - y 1, y 1] i = 1 := by
      simp [Fin.sum_univ_three]
    have := (convex_convexHull ℝ (range refCorner)).sum_mem hw hs
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
    convert this using 1
    funext i
    fin_cases i <;> simp [refCorner, Fin.sum_univ_three]

/-- Indices des simplexes de Kuhn (pas `1/k`) contenus dans le triangle de référence. -/
def RefIdx (k : ℕ) : Type :=
  {p : (Fin k × Fin k) × Equiv.Perm (Fin 2) //
    (p.1.2 : ℕ) ≤ p.1.1 ∧ (p.2 = 1 ∨ (p.1.2 : ℕ) < p.1.1)}

instance (k : ℕ) : Fintype (RefIdx k) := by unfold RefIdx; infer_instance

instance (k : ℕ) : DecidableEq (RefIdx k) := by unfold RefIdx; infer_instance

/-- Le coin entier du simplexe d'indice `p`. -/
def RefIdx.corner {k : ℕ} (p : RefIdx k) : Fin 2 → ℤ := ![(p.1.1.1 : ℕ), (p.1.1.2 : ℕ)]

/-- Le simplexe de Kuhn d'indice `p`, de pas `1/k`. -/
def RefIdx.simplex {k : ℕ} (p : RefIdx k) : Set (Sp 2) :=
  kuhnSimplex (1 / (k : ℝ)) p.corner p.1.2

lemma perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

lemma antitone_fin_two_iff (g : Fin 2 → ℝ) : Antitone g ↔ g 1 ≤ g 0 := by
  constructor
  · intro h; exact h (by decide)
  · intro h a b hab
    fin_cases a <;> fin_cases b <;> simp_all

lemma kuhnFrac_eq (k : ℕ) (κ : Fin 2 → ℤ) (x : Sp 2) (i : Fin 2) :
    kuhnFrac (1 / (k : ℝ)) κ x i = k * x i - κ i := by
  simp [kuhnFrac, div_eq_mul_inv]; ring

/-- Les simplexes d'indice `RefIdx k` sont contenus dans le triangle de référence. -/
lemma RefIdx.simplex_subset {k : ℕ} (hk : 0 < k) (p : RefIdx k) : p.simplex ⊆ refTri := by
  intro x hx
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [RefIdx.simplex, kuhnSimplex_eq_kuhnClosed (by positivity)] at hx
  obtain ⟨hf, hanti⟩ := hx
  rw [antitone_fin_two_iff] at hanti
  simp only [kuhnFrac_eq] at hf hanti
  obtain ⟨⟨⟨κ0, κ1⟩, σ⟩, hle, hσ⟩ := p
  have h0 := hf 0
  have h1 := hf 1
  simp only [RefIdx.corner, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 hanti
  push_cast at h0 h1 hanti
  have hκ0 : ((κ0 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast κ0.2
  have hle' : ((κ1 : ℕ) : ℝ) ≤ (κ0 : ℕ) := by exact_mod_cast hle
  have hκ1 : (0 : ℝ) ≤ (κ1 : ℕ) := Nat.cast_nonneg _
  have key : (k : ℝ) * x 1 ≤ k * x 0 := by
    rcases perm_fin_two σ with rfl | rfl
    · simp only [Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hanti
      push_cast at hanti
      linarith
    · rcases hσ with h | h
      · have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
        exact absurd h hne
      · have hlt : ((κ1 : ℕ) : ℝ) + 1 ≤ (κ0 : ℕ) := by exact_mod_cast h
        linarith [h1.2, h0.1]
  refine ⟨?_, le_of_mul_le_mul_left key hk', ?_⟩
  · by_contra hneg
    have := not_le.1 hneg
    nlinarith [h1.1]
  · by_contra hneg
    have := not_le.1 hneg
    nlinarith [h0.2]

/-- `κ = min(⌊k u⌋, k - 1)` donne une coordonnée fractionnaire dans `[0,1]`. -/
lemma exists_floor_frac {k : ℕ} (hk : 0 < k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (0 : ℝ) ≤ k * u - (min ⌊k * u⌋₊ (k - 1) : ℕ) ∧ k * u - (min ⌊k * u⌋₊ (k - 1) : ℕ) ≤ 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hku : 0 ≤ (k : ℝ) * u := by positivity
  have hfl := Nat.floor_le hku
  have hlt := Nat.lt_floor_add_one ((k : ℝ) * u)
  constructor
  · have : ((min ⌊(k : ℝ) * u⌋₊ (k - 1) : ℕ) : ℝ) ≤ ⌊(k : ℝ) * u⌋₊ := by
      exact_mod_cast min_le_left _ _
    linarith
  · rcases le_total ⌊(k : ℝ) * u⌋₊ (k - 1) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have : ((k - 1 : ℕ) : ℝ) = k - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]; nlinarith

/-- Les simplexes d'indice `RefIdx k` recouvrent le triangle de référence. -/
lemma refTri_subset_iUnion {k : ℕ} (hk : 0 < k) : refTri ⊆ ⋃ p : RefIdx k, p.simplex := by
  intro y hy
  obtain ⟨hy1, hy10, hy0⟩ := hy
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set κ0 : ℕ := min ⌊k * y 0⌋₊ (k - 1)
  set κ1 : ℕ := min ⌊k * y 1⌋₊ (k - 1)
  have hκ0k : κ0 < k := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hκ1k : κ1 < k := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hκ10 : κ1 ≤ κ0 := min_le_min_right _ (Nat.floor_mono (by nlinarith))
  have hf0 := exists_floor_frac hk (by linarith) hy0
  have hf1 := exists_floor_frac hk hy1 (by linarith)
  -- Choix de la permutation.
  by_cases hcmp : k * y 1 - (κ1 : ℝ) ≤ k * y 0 - κ0
  · refine mem_iUnion.2 ⟨⟨((⟨κ0, hκ0k⟩, ⟨κ1, hκ1k⟩), 1), hκ10, Or.inl rfl⟩, ?_⟩
    change y ∈ kuhnSimplex (1 / (k : ℝ)) ![(κ0 : ℤ), (κ1 : ℤ)] _
    rw [kuhnSimplex_eq_kuhnClosed (by positivity)]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · rw [kuhnFrac_eq]; exact hf0
      · rw [kuhnFrac_eq]; exact hf1
    · rw [antitone_fin_two_iff]
      simp only [Equiv.Perm.coe_one, id_eq]
      rw [kuhnFrac_eq, kuhnFrac_eq]; simpa using hcmp
  · have hlt : κ1 < κ0 := by
      have : (κ1 : ℝ) < κ0 := by nlinarith
      exact_mod_cast this
    refine mem_iUnion.2 ⟨⟨((⟨κ0, hκ0k⟩, ⟨κ1, hκ1k⟩), Equiv.swap 0 1), hκ10, Or.inr hlt⟩, ?_⟩
    change y ∈ kuhnSimplex (1 / (k : ℝ)) ![(κ0 : ℤ), (κ1 : ℤ)] _
    rw [kuhnSimplex_eq_kuhnClosed (by positivity)]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · rw [kuhnFrac_eq]; exact hf0
      · rw [kuhnFrac_eq]; exact hf1
    · rw [antitone_fin_two_iff]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [kuhnFrac_eq, kuhnFrac_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
      linarith [not_le.1 hcmp]

end Sec3

end Det3D2D
