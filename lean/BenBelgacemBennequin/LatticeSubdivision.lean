import BenBelgacemBennequin.TriangleSeparation

/-!
# Lattice subdivision of a triangle

For an affine basis `b` of the plane (a non-degenerate triangle) and `N ≥ 1`,
the lattice points are `P(m) = Σ (m_j / N) b_j` with `Σ m_j = N`. The small
triangles are the "up" triangles `conv{P(k + e_l)}` (`Σ k = N - 1`) and the
"down" triangles `conv{P(k + 1 - e_l)}` (`Σ k = N - 2`). Each lies in the slab
`k_j ≤ N λ_j ≤ k_j + 1`, they cover the triangle, a lattice point lying in a
small triangle is one of its vertices, and two distinct small triangles are
separated by a level line of a barycentric coordinate.
-/

namespace BenBelgacemBennequin

open Set Finset

noncomputable section

variable (b : AffineBasis (Fin 3) ℝ E2) (N : ℕ)

/-- Lattice point with integer barycentric numerators `m`. -/
def latticePoint (m : Fin 3 → ℕ) : E2 := ∑ j, ((m j : ℝ) / N) • b j

/-- Vertices of the up triangle based at `k`. -/
def upVert (k : Fin 3 → ℕ) (l : Fin 3) : Fin 3 → ℕ := fun j => if j = l then k j + 1 else k j

/-- Vertices of the down triangle based at `k`. -/
def downVert (k : Fin 3 → ℕ) (l : Fin 3) : Fin 3 → ℕ := fun j => if j = l then k j else k j + 1

theorem sum_upVert (k : Fin 3 → ℕ) (l : Fin 3) : ∑ j, upVert k l j = ∑ j, k j + 1 := by
  simp only [upVert, Fin.sum_univ_three]; fin_cases l <;> simp <;> ring

theorem sum_downVert (k : Fin 3 → ℕ) (l : Fin 3) : ∑ j, downVert k l j = ∑ j, k j + 2 := by
  simp only [downVert, Fin.sum_univ_three]; fin_cases l <;> simp <;> ring

variable {b N}

theorem coord_linear_combination (w : Fin 3 → ℝ) (hw : ∑ l, w l = 1) (p : Fin 3 → E2)
    (j : Fin 3) : b.coord j (∑ l, w l • p l) = ∑ l, w l * b.coord j (p l) := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.map_affineCombination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp [smul_eq_mul, Function.comp]

theorem coord_latticePoint (hN : 0 < N) {m : Fin 3 → ℕ} (hm : ∑ j, m j = N) (j : Fin 3) :
    b.coord j (latticePoint b N m) = m j / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hw : ∑ j, (m j : ℝ) / N = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hm, div_self hN']
  unfold latticePoint
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ j) hw

/-- A convex set cut out by bounds on the scaled barycentric coordinates. -/
theorem convex_coord_bounds (lo hi : Fin 3 → ℝ) :
    Convex ℝ {x : E2 | ∀ j, lo j ≤ N * b.coord j x ∧ N * b.coord j x ≤ hi j} := by
  intro x hx y hy a c ha hc hac j
  rw [Convex.combo_affine_apply hac]
  simp only [smul_eq_mul]
  have h1 := hx j
  have h2 := hy j
  have he : (N : ℝ) * (a * b.coord j x + c * b.coord j y) =
      a * (N * b.coord j x) + c * (N * b.coord j y) := by ring
  rw [he]
  have hl : a * lo j + c * lo j = lo j := by rw [← add_mul, hac, one_mul]
  have hh : a * hi j + c * hi j = hi j := by rw [← add_mul, hac, one_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h2.1 hc]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hc]

/-- The slab containing a triangle whose vertices have scaled coordinates in
`[k_j, k_j + 1]`. -/
theorem slab_of_vertices (hN : 0 < N) {k : Fin 3 → ℕ} (V : Fin 3 → Fin 3 → ℕ)
    (hV : ∀ l, ∑ j, V l j = N) (hVk : ∀ l j, k j ≤ V l j ∧ V l j ≤ k j + 1) :
    ∀ x ∈ convexHull ℝ (range fun l => latticePoint b N (V l)), ∀ j,
      (k j : ℝ) ≤ N * b.coord j x ∧ N * b.coord j x ≤ k j + 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsub : (range fun l => latticePoint b N (V l)) ⊆
      {x : E2 | ∀ j, (k j : ℝ) ≤ N * b.coord j x ∧ N * b.coord j x ≤ (k j : ℝ) + 1} := by
    rintro _ ⟨l, rfl⟩ j
    rw [coord_latticePoint hN (hV l), mul_div_cancel₀ _ hN']
    exact ⟨by exact_mod_cast (hVk l j).1, by exact_mod_cast (hVk l j).2⟩
  exact fun x hx => convexHull_min hsub (convex_coord_bounds _ _) hx

/-- Membership in a triangle given by explicit nonnegative weights. -/
theorem mem_convexHull_of_weights (p : Fin 3 → E2) (μ : Fin 3 → ℝ) (hμ : ∀ l, 0 ≤ μ l)
    (hsum : ∑ l, μ l = 1) : ∑ l, μ l • p l ∈ convexHull ℝ (range p) :=
  (convex_convexHull ℝ _).sum_mem (fun l _ => hμ l) hsum
    (fun l _ => subset_convexHull ℝ _ ⟨l, rfl⟩)

/-- Region description of an up triangle. -/
theorem mem_up_of_coords (hN : 0 < N) {k : Fin 3 → ℕ} (hk : ∑ j, k j + 1 = N) {x : E2}
    (hx : ∀ j, (k j : ℝ) ≤ N * b.coord j x) :
    x ∈ convexHull ℝ (range fun l => latticePoint b N (upVert k l)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set μ : Fin 3 → ℝ := fun l => N * b.coord l x - k l
  have hcs := b.sum_coord_apply_eq_one x
  have hkR : (k 0 : ℝ) + k 1 + k 2 + 1 = N := by
    have := hk; rw [Fin.sum_univ_three] at this; exact_mod_cast this
  have hμsum : ∑ l, μ l = 1 := by
    rw [Fin.sum_univ_three] at hcs
    simp only [μ, Fin.sum_univ_three]
    linear_combination (N : ℝ) * hcs - hkR
  have heq : x = ∑ l, μ l • latticePoint b N (upVert k l) := by
    apply b.ext_elem
    intro j
    rw [coord_linear_combination μ hμsum]
    have hc : ∀ l, b.coord j (latticePoint b N (upVert k l)) = (upVert k l j : ℝ) / N :=
      fun l => coord_latticePoint hN (by rw [sum_upVert, hk]) j
    simp only [hc]
    rw [Fin.sum_univ_three] at hμsum
    fin_cases j <;> simp [upVert, Fin.sum_univ_three, μ] <;> field_simp <;>
      nlinarith [hμsum]
  rw [heq]
  exact mem_convexHull_of_weights _ μ (fun l => sub_nonneg.mpr (hx l)) hμsum

/-- Region description of a down triangle. -/
theorem mem_down_of_coords (hN : 0 < N) {k : Fin 3 → ℕ} (hk : ∑ j, k j + 2 = N) {x : E2}
    (hx : ∀ j, N * b.coord j x ≤ k j + 1) :
    x ∈ convexHull ℝ (range fun l => latticePoint b N (downVert k l)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set μ : Fin 3 → ℝ := fun l => k l + 1 - N * b.coord l x
  have hcs := b.sum_coord_apply_eq_one x
  have hkR : (k 0 : ℝ) + k 1 + k 2 + 2 = N := by
    have := hk; rw [Fin.sum_univ_three] at this; exact_mod_cast this
  have hμsum : ∑ l, μ l = 1 := by
    rw [Fin.sum_univ_three] at hcs
    simp only [μ, Fin.sum_univ_three]
    linear_combination hkR - (N : ℝ) * hcs
  have heq : x = ∑ l, μ l • latticePoint b N (downVert k l) := by
    apply b.ext_elem
    intro j
    rw [coord_linear_combination μ hμsum]
    have hc : ∀ l, b.coord j (latticePoint b N (downVert k l)) = (downVert k l j : ℝ) / N :=
      fun l => coord_latticePoint hN (by rw [sum_downVert, hk]) j
    simp only [hc]
    rw [Fin.sum_univ_three] at hμsum
    fin_cases j <;> simp [downVert, Fin.sum_univ_three, μ] <;> field_simp <;>
      nlinarith [hμsum]
  rw [heq]
  exact mem_convexHull_of_weights _ μ (fun l => sub_nonneg.mpr (hx l)) hμsum

theorem upVert_bounds (k : Fin 3 → ℕ) (l j : Fin 3) :
    k j ≤ upVert k l j ∧ upVert k l j ≤ k j + 1 := by
  unfold upVert; split_ifs <;> omega

theorem downVert_bounds (k : Fin 3 → ℕ) (l j : Fin 3) :
    k j ≤ downVert k l j ∧ downVert k l j ≤ k j + 1 := by
  unfold downVert; split_ifs <;> omega

/-- A lattice point in an up triangle is one of its vertices. -/
theorem eq_upVert_of_mem (hN : 0 < N) {k : Fin 3 → ℕ} (hk : ∑ j, k j + 1 = N)
    {m : Fin 3 → ℕ} (hm : ∑ j, m j = N)
    (hmem : latticePoint b N m ∈ convexHull ℝ (range fun l => latticePoint b N (upVert k l))) :
    ∃ l, m = upVert k l := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs := slab_of_vertices hN (k := k) (upVert k) (fun l => by rw [sum_upVert, hk])
    (upVert_bounds k) _ hmem
  have hge : ∀ j, k j ≤ m j := by
    intro j
    have := (hs j).1
    rw [coord_latticePoint hN hm, mul_div_cancel₀ _ hN'] at this
    exact_mod_cast this
  rw [Fin.sum_univ_three] at hk hm
  have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
  by_cases a0 : m 0 = k 0 + 1
  · refine ⟨0, funext fun j => ?_⟩; fin_cases j <;> simp [upVert] <;> omega
  by_cases a1 : m 1 = k 1 + 1
  · refine ⟨1, funext fun j => ?_⟩; fin_cases j <;> simp [upVert] <;> omega
  · refine ⟨2, funext fun j => ?_⟩; fin_cases j <;> simp [upVert] <;> omega

/-- A lattice point in a down triangle is one of its vertices. -/
theorem eq_downVert_of_mem (hN : 0 < N) {k : Fin 3 → ℕ} (hk : ∑ j, k j + 2 = N)
    {m : Fin 3 → ℕ} (hm : ∑ j, m j = N)
    (hmem : latticePoint b N m ∈
      convexHull ℝ (range fun l => latticePoint b N (downVert k l))) :
    ∃ l, m = downVert k l := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs := slab_of_vertices hN (k := k) (downVert k) (fun l => by rw [sum_downVert, hk])
    (downVert_bounds k) _ hmem
  have hle : ∀ j, m j ≤ k j + 1 := by
    intro j
    have := (hs j).2
    rw [coord_latticePoint hN hm, mul_div_cancel₀ _ hN'] at this
    exact_mod_cast this
  rw [Fin.sum_univ_three] at hk hm
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  by_cases a0 : m 0 = k 0
  · refine ⟨0, funext fun j => ?_⟩; fin_cases j <;> simp [downVert] <;> omega
  by_cases a1 : m 1 = k 1
  · refine ⟨1, funext fun j => ?_⟩; fin_cases j <;> simp [downVert] <;> omega
  · refine ⟨2, funext fun j => ?_⟩; fin_cases j <;> simp [downVert] <;> omega

/-- Three points of the plane spanning it are affinely independent. -/
theorem affineIndependent_of_span_top (p : Fin 3 → E2)
    (h : affineSpan ℝ (range p) = ⊤) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_not_collinear]
  intro hc
  have := (collinear_iff_finrank_le_one (k := ℝ)).mp hc
  rw [← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at this
  norm_num at this

/-- An affine basis from three points whose hull has nonempty interior. -/
def basisOfInterior (p : Fin 3 → E2) (h : (interior (convexHull ℝ (range p))).Nonempty) :
    AffineBasis (Fin 3) ℝ E2 :=
  have hspan : affineSpan ℝ (range p) = ⊤ := by
    rw [← affineSpan_convexHull]
    exact ((convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top).mp h
  ⟨p, affineIndependent_of_span_top p hspan, hspan⟩

@[simp] theorem coe_basisOfInterior (p : Fin 3 → E2)
    (h : (interior (convexHull ℝ (range p))).Nonempty) : ⇑(basisOfInterior p h) = p := rfl

theorem continuous_coord (j : Fin 3) : Continuous (b.coord j) :=
  (b.coord j).continuous_of_finiteDimensional

/-- Up triangles have nonempty interior. -/
theorem interior_up_nonempty (hN : 0 < N) {k : Fin 3 → ℕ} (hk : ∑ j, k j + 1 = N) :
    (interior (convexHull ℝ (range fun l => latticePoint b N (upVert k l)))).Nonempty := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set U := {x : E2 | ∀ j, (k j : ℝ) < N * b.coord j x}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_const.mul (continuous_coord j))
  have hUsub : U ⊆ convexHull ℝ (range fun l => latticePoint b N (upVert k l)) :=
    fun x hx => mem_up_of_coords hN hk fun j => (hx j).le
  set w : Fin 3 → ℝ := fun j => ((k j : ℝ) + 1 / 3) / N
  have hkR : (k 0 : ℝ) + k 1 + k 2 + 1 = N := by
    have := hk; rw [Fin.sum_univ_three] at this; exact_mod_cast this
  have hw : ∑ j, w j = 1 := by
    simp only [w, Fin.sum_univ_three]; field_simp; linarith
  set z := Finset.univ.affineCombination ℝ b w
  have hz : z ∈ U := by
    intro j
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ j) hw]
    simp only [w]; rw [mul_div_cancel₀ _ hN']; linarith
  exact ⟨z, interior_maximal hUsub hU hz⟩

/-- Down triangles have nonempty interior. -/
theorem interior_down_nonempty (hN : 0 < N) {k : Fin 3 → ℕ} (hk : ∑ j, k j + 2 = N) :
    (interior (convexHull ℝ (range fun l => latticePoint b N (downVert k l)))).Nonempty := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set U := {x : E2 | ∀ j, N * b.coord j x < k j + 1}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_const.mul (continuous_coord j)) continuous_const
  have hUsub : U ⊆ convexHull ℝ (range fun l => latticePoint b N (downVert k l)) :=
    fun x hx => mem_down_of_coords hN hk fun j => (hx j).le
  set w : Fin 3 → ℝ := fun j => ((k j : ℝ) + 2 / 3) / N
  have hkR : (k 0 : ℝ) + k 1 + k 2 + 2 = N := by
    have := hk; rw [Fin.sum_univ_three] at this; exact_mod_cast this
  have hw : ∑ j, w j = 1 := by
    simp only [w, Fin.sum_univ_three]; field_simp; linarith
  set z := Finset.univ.affineCombination ℝ b w
  have hz : z ∈ U := by
    intro j
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ j) hw]
    simp only [w]; rw [mul_div_cancel₀ _ hN']; linarith
  exact ⟨z, interior_maximal hUsub hU hz⟩

/-- The small triangles cover the big one. -/
theorem exists_small_of_mem (hN : 0 < N) {x : E2} (hx : x ∈ convexHull ℝ (range b)) :
    (∃ k : Fin 3 → ℕ, ∑ j, k j + 1 = N ∧
        x ∈ convexHull ℝ (range fun l => latticePoint b N (upVert k l))) ∨
    (∃ k : Fin 3 → ℕ, ∑ j, k j + 2 = N ∧
        x ∈ convexHull ℝ (range fun l => latticePoint b N (downVert k l))) := by
  rw [b.convexHull_eq_nonneg_coord] at hx
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set y : Fin 3 → ℝ := fun j => N * b.coord j x
  have hy0 : ∀ j, 0 ≤ y j := fun j => mul_nonneg hNpos.le (hx j)
  have hysum : y 0 + y 1 + y 2 = N := by
    have := b.sum_coord_apply_eq_one x
    rw [Fin.sum_univ_three] at this
    simp only [y]; rw [← mul_add, ← mul_add, this, mul_one]
  set a : Fin 3 → ℕ := fun j => ⌊y j⌋₊
  have ha1 : ∀ j, (a j : ℝ) ≤ y j := fun j => Nat.floor_le (hy0 j)
  have ha2 : ∀ j, y j < a j + 1 := fun j => Nat.lt_floor_add_one (y j)
  have hsum_le : a 0 + a 1 + a 2 ≤ N := by
    have : (a 0 : ℝ) + a 1 + a 2 ≤ N := by linarith [ha1 0, ha1 1, ha1 2]
    exact_mod_cast this
  have hsum_ge : N < a 0 + a 1 + a 2 + 3 := by
    have : (N : ℝ) < a 0 + a 1 + a 2 + 3 := by linarith [ha2 0, ha2 1, ha2 2]
    exact_mod_cast this
  rcases (show a 0 + a 1 + a 2 = N ∨ a 0 + a 1 + a 2 + 1 = N ∨ a 0 + a 1 + a 2 + 2 = N by
    omega) with h | h | h
  · -- a lattice point: pick a positive index
    have hyeq : ∀ j, y j = a j := by
      have hs : (a 0 : ℝ) + a 1 + a 2 = N := by exact_mod_cast h
      intro j; fin_cases j <;> simp <;> linarith [ha1 0, ha1 1, ha1 2]
    left
    have hpos : ∃ j, 1 ≤ a j := by
      by_contra hc; push Not at hc
      have := hc 0; have := hc 1; have := hc 2; omega
    obtain ⟨j₀, hj₀⟩ := hpos
    refine ⟨fun j => if j = j₀ then a j - 1 else a j, ?_, mem_up_of_coords hN ?_ ?_⟩
    · rw [Fin.sum_univ_three]; fin_cases j₀ <;> simp at hj₀ ⊢ <;> omega
    · rw [Fin.sum_univ_three]; fin_cases j₀ <;> simp at hj₀ ⊢ <;> omega
    · intro j
      change _ ≤ y j
      rw [hyeq j]
      split_ifs
      · exact_mod_cast Nat.sub_le _ _
      · exact le_rfl
  · left
    refine ⟨a, by rw [Fin.sum_univ_three]; exact h, mem_up_of_coords hN
      (by rw [Fin.sum_univ_three]; exact h) fun j => ha1 j⟩
  · right
    refine ⟨a, by rw [Fin.sum_univ_three]; exact h, mem_down_of_coords hN
      (by rw [Fin.sum_univ_three]; exact h) fun j => (ha2 j).le⟩

/-- Diameter of a small triangle. -/
theorem dist_le_of_slab (hN : 0 < N) {k : Fin 3 → ℕ} {x y : E2}
    (hx : ∀ j, (k j : ℝ) ≤ N * b.coord j x ∧ N * b.coord j x ≤ k j + 1)
    (hy : ∀ j, (k j : ℝ) ≤ N * b.coord j y ∧ N * b.coord j y ≤ k j + 1) :
    dist x y ≤ (∑ j, ‖b j - b 0‖) / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiff : ∀ j, |b.coord j x - b.coord j y| ≤ 1 / N := by
    intro j
    have hinv : (1 : ℝ) / N * N = 1 := by field_simp
    rw [abs_le]
    constructor <;> nlinarith [(hx j).1, (hx j).2, (hy j).1, (hy j).2,
      (show (0 : ℝ) < 1 / N from by positivity)]
  have hsx := b.sum_coord_apply_eq_one x
  have hsy := b.sum_coord_apply_eq_one y
  have hrep : x - y = ∑ j, (b.coord j x - b.coord j y) • (b j - b 0) := by
    have h1 := b.linear_combination_coord_eq_self x
    have h2 := b.linear_combination_coord_eq_self y
    have hs0 : ∑ j, (b.coord j x - b.coord j y) = 0 := by
      rw [Finset.sum_sub_distrib, hsx, hsy, sub_self]
    calc x - y = ∑ j, b.coord j x • b j - ∑ j, b.coord j y • b j := by rw [h1, h2]
      _ = ∑ j, (b.coord j x - b.coord j y) • b j := by
          rw [← Finset.sum_sub_distrib]; simp only [sub_smul]
      _ = ∑ j, (b.coord j x - b.coord j y) • (b j - b 0) +
            (∑ j, (b.coord j x - b.coord j y)) • b 0 := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]; simp only [smul_sub, sub_add_cancel]
      _ = _ := by rw [hs0, zero_smul, add_zero]
  rw [dist_eq_norm, hrep]
  calc ‖∑ j, (b.coord j x - b.coord j y) • (b j - b 0)‖
      ≤ ∑ j, ‖(b.coord j x - b.coord j y) • (b j - b 0)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (1 / N) * ‖b j - b 0‖ := by
        apply Finset.sum_le_sum; intro j _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdiff j) (norm_nonneg _)
    _ = (∑ j, ‖b j - b 0‖) / N := by rw [← Finset.mul_sum]; ring

/-- Two small triangles in distinct slabs are separated by a coordinate line. -/
theorem separated_of_slabs {A B : Set E2} {k k' : Fin 3 → ℕ} {j : Fin 3}
    (hN : 0 < N)
    (hA : ∀ x ∈ A, ∀ j, (k j : ℝ) ≤ N * b.coord j x ∧ N * b.coord j x ≤ k j + 1)
    (hB : ∀ x ∈ B, ∀ j, (k' j : ℝ) ≤ N * b.coord j x ∧ N * b.coord j x ≤ k' j + 1)
    (hj : k j + 1 ≤ k' j) :
    (∀ x ∈ A, b.coord j x ≤ (k j + 1) / N) ∧ (∀ x ∈ B, (k j + 1) / N ≤ b.coord j x) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hj' : (k j : ℝ) + 1 ≤ k' j := by exact_mod_cast hj
  constructor
  · intro x hx; rw [le_div_iff₀ hNpos]; linarith [(hA x hx j).2]
  · intro x hx; rw [div_le_iff₀ hNpos]; linarith [(hB x hx j).1]

theorem coord_linear_ne_zero (j : Fin 3) : (b.coord j).linear ≠ 0 := by
  intro h
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, l ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
  have h1 : b.coord j (b j) - b.coord j (b l) = (b.coord j).linear (b j -ᵥ b l) := by
    rw [AffineMap.linearMap_vsub]; rfl
  rw [h, LinearMap.zero_apply, b.coord_apply_eq, b.coord_apply_ne hl.symm] at h1
  norm_num at h1

end

end BenBelgacemBennequin
