import BenBelgacemBennequin.ArticleRefinement
import BenBelgacemBennequin.GEKuhnAffine
import BenBelgacemBennequin.GEKuhnSupport
import BenBelgacemBennequin.GERegularMeshBridge

/-!
# The finite Kuhn mesh: Kuhn interpolants are `Aff^reg_c`

A large right isosceles triangle `T` with vertices `h·(-2M,-M)`, `h·(2M,-M)`,
`h·(2M,3M)` is refined `N = 4M` times by the conforming barycentric refinement
of `ArticleRefinement`. Every small triangle lies in a Kuhn triangle of step `h`
(its barycentric slabs put the three Kuhn functionals `x/h`, `y/h`, `(x-y)/h` in
integer unit intervals), on which the Kuhn interpolant is affine. For a
compactly supported Lipschitz input and `M` large, the interpolant vanishes off
`T`. Hence the Kuhn interpolant belongs to `Aff^reg_c(ℝ²;ℝ³)`.
-/

namespace BenBelgacemBennequin

open Set Homogenization
open scoped NNReal

noncomputable section

/-- The point `(a, b)` of the Euclidean plane. -/
def pt (a b : ℝ) : E2 := toSp2.symm ![a, b]

@[simp] theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl

theorem toSp2_apply (x : E2) (i : Fin 2) : toSp2 x i = x i := rfl

theorem mem_convexHull_triple {P₀ P₁ P₂ x : E2} {w₀ w₁ w₂ : ℝ} (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁)
    (h₂ : 0 ≤ w₂) (hs : w₀ + w₁ + w₂ = 1) (hx : x = w₀ • P₀ + w₁ • P₁ + w₂ • P₂) :
    x ∈ convexHull ℝ ({P₀, P₁, P₂} : Set E2) := by
  have := (convex_convexHull ℝ ({P₀, P₁, P₂} : Set E2)).sum_mem (t := Finset.univ)
    (w := ![w₀, w₁, w₂]) (z := ![P₀, P₁, P₂])
    (by intro i _; fin_cases i <;> simpa)
    (by simp [Fin.sum_univ_three, hs])
    (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  simpa [Fin.sum_univ_three, hx] using this

/-- Lower right isosceles triangle `{P, P + L e₀, P + L(e₀+e₁)}`. -/
theorem mem_hull_lower {p₀ p₁ L : ℝ} (hL : 0 < L) {x : E2}
    (h1 : p₁ ≤ x 1) (h2 : x 0 ≤ p₀ + L) (h3 : x 1 - p₁ ≤ x 0 - p₀) :
    x ∈ convexHull ℝ ({pt p₀ p₁, pt (p₀ + L) p₁, pt (p₀ + L) (p₁ + L)} : Set E2) := by
  set s := (x 0 - p₀) / L
  set t := (x 1 - p₁) / L
  have hs : s ≤ 1 := (div_le_one hL).mpr (by linarith)
  have ht : 0 ≤ t := div_nonneg (by linarith) hL.le
  have hst : t ≤ s := div_le_div_of_nonneg_right h3 hL.le
  refine mem_convexHull_triple (w₀ := 1 - s) (w₁ := s - t) (w₂ := t) (by linarith)
    (by linarith) ht (by ring) ?_
  have hsL : s * L = x 0 - p₀ := div_mul_cancel₀ _ hL.ne'
  have htL : t * L = x 1 - p₁ := div_mul_cancel₀ _ hL.ne'
  ext i; fin_cases i
  · simp; linear_combination -hsL
  · simp; linear_combination -htL

/-- Upper right isosceles triangle `{P, P + L e₁, P + L(e₀+e₁)}`. -/
theorem mem_hull_upper {p₀ p₁ L : ℝ} (hL : 0 < L) {x : E2}
    (h1 : p₀ ≤ x 0) (h2 : x 1 ≤ p₁ + L) (h3 : x 0 - p₀ ≤ x 1 - p₁) :
    x ∈ convexHull ℝ ({pt p₀ p₁, pt p₀ (p₁ + L), pt (p₀ + L) (p₁ + L)} : Set E2) := by
  set s := (x 0 - p₀) / L
  set t := (x 1 - p₁) / L
  have ht : t ≤ 1 := (div_le_one hL).mpr (by linarith)
  have hs : 0 ≤ s := div_nonneg (by linarith) hL.le
  have hst : s ≤ t := div_le_div_of_nonneg_right h3 hL.le
  refine mem_convexHull_triple (w₀ := 1 - t) (w₁ := t - s) (w₂ := s) (by linarith)
    (by linarith) hs (by ring) ?_
  have hsL : s * L = x 0 - p₀ := div_mul_cancel₀ _ hL.ne'
  have htL : t * L = x 1 - p₁ := div_mul_cancel₀ _ hL.ne'
  ext i; fin_cases i
  · simp; linear_combination -hsL
  · simp; linear_combination -htL

theorem kuhnTriangleCell_one (h : ℝ) (k : Fin 2 → ℤ) :
    kuhnTriangleCell h k 1 = convexHull ℝ ({pt (h * k 0) (h * k 1),
      pt (h * k 0 + h) (h * k 1), pt (h * k 0 + h) (h * k 1 + h)} : Set E2) := by
  rw [kuhnTriangleCell]
  congr 2
  · ext i; fin_cases i <;> simp [kuhnVertex, pt, toSp2, Equiv.Perm.one_symm, Equiv.Perm.one_apply] <;> try ring
  congr 1
  · ext i; fin_cases i <;> simp [kuhnVertex, pt, toSp2, Equiv.Perm.one_symm, Equiv.Perm.one_apply] <;> try ring
  congr 1
  ext i; fin_cases i <;> simp [kuhnVertex, pt, toSp2, Equiv.Perm.one_symm, Equiv.Perm.one_apply] <;> try ring

theorem kuhnTriangleCell_swap (h : ℝ) (k : Fin 2 → ℤ) :
    kuhnTriangleCell h k (Equiv.swap 0 1) = convexHull ℝ ({pt (h * k 0) (h * k 1),
      pt (h * k 0) (h * k 1 + h), pt (h * k 0 + h) (h * k 1 + h)} : Set E2) := by
  rw [kuhnTriangleCell]
  congr 2
  · ext i; fin_cases i <;> simp [kuhnVertex, pt, toSp2, Equiv.Perm.one_symm, Equiv.Perm.one_apply] <;> try ring
  congr 1
  · ext i; fin_cases i <;> simp [kuhnVertex, pt, toSp2] <;> try ring
  congr 1
  ext i; fin_cases i <;> simp [kuhnVertex, pt, toSp2, Equiv.Perm.one_symm, Equiv.Perm.one_apply] <;> try ring

/-- The Kuhn triangle selected by an integer box of the three Kuhn functionals. -/
def boxPerm (a b c : ℤ) : Equiv.Perm (Fin 2) := if a - b ≤ c then 1 else Equiv.swap 0 1

theorem mem_kuhn_of_box {h : ℝ} (hh : 0 < h) {x : E2} {a b c : ℤ}
    (hU1 : (a : ℝ) ≤ x 0 / h) (hU2 : x 0 / h ≤ a + 1) (hV1 : (b : ℝ) ≤ x 1 / h)
    (hV2 : x 1 / h ≤ b + 1) (hW1 : (c : ℝ) ≤ x 0 / h - x 1 / h)
    (hW2 : x 0 / h - x 1 / h ≤ c + 1) :
    x ∈ kuhnTriangleCell h ![a, b] (boxPerm a b c) := by
  have e0 : x 0 = h * (x 0 / h) := by field_simp
  have e1 : x 1 = h * (x 1 / h) := by field_simp
  unfold boxPerm
  split_ifs with hc
  · rw [kuhnTriangleCell_one]
    have hc' : ((a : ℝ) - b) ≤ c := by exact_mod_cast hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    apply mem_hull_lower hh
    · rw [e1]; nlinarith
    · rw [e0]; nlinarith
    · rw [e0, e1]; nlinarith
  · rw [kuhnTriangleCell_swap]
    have hc' : (c : ℝ) + 1 ≤ a - b := by
      have : c + 1 ≤ a - b := by omega
      exact_mod_cast this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    apply mem_hull_upper hh
    · rw [e0]; nlinarith
    · rw [e1]; nlinarith
    · rw [e0, e1]; nlinarith

/-! ### The big triangle and its refinement -/

/-- Vertices of the big triangle: `p₀ = -2Mh`, `p₁ = -Mh`, side `L = 4Mh`. -/
def bigPts (h : ℝ) (M : ℕ) : Fin 3 → E2 :=
  ![pt (-(2 * M * h)) (-(M * h)), pt (-(2 * M * h) + 4 * M * h) (-(M * h)),
    pt (-(2 * M * h) + 4 * M * h) (-(M * h) + 4 * M * h)]

/-- The big triangle. -/
def bigTri (h : ℝ) (M : ℕ) : Set E2 :=
  convexHull ℝ ({bigPts h M 0, bigPts h M 1, bigPts h M 2} : Set E2)

theorem mem_bigTri_of_abs {h : ℝ} {M : ℕ} (hMh : 0 < (M : ℝ) * h) {x : E2} {r : ℝ}
    (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (hr : 2 * r ≤ M * h) : x ∈ bigTri h M := by
  rw [abs_le] at h0 h1
  unfold bigTri
  simp only [bigPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  apply mem_hull_lower (by linarith) <;> linarith

theorem bigPts_image_univ (h : ℝ) (M : ℕ) :
    bigPts h M '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
      ({bigPts h M 0, bigPts h M 1, bigPts h M 2} : Set E2) := by
  ext x
  simp only [Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem bigPts_injective {h : ℝ} {M : ℕ} (hMh : 0 < (M : ℝ) * h) :
    Function.Injective (bigPts h M) := by
  intro i j hij
  have h0 := congrArg (fun v : E2 => v 0) hij
  have h1 := congrArg (fun v : E2 => v 1) hij
  fin_cases i <;> fin_cases j <;>
    simp [bigPts] at h0 h1 ⊢ <;>
    first
    | (rcases h0 with e | e <;> simp [e] at hMh)
    | (rcases h1 with e | e <;> simp [e] at hMh)

/-- The big triangle as the single cell of an article mesh (empty domain, zero map). -/
def bigMesh {h : ℝ} {M : ℕ} (hMh : 0 < (M : ℝ) * h) :
    ArticleConformingMesh 1 3 (∅ : Set (Sp 2)) where
  position := bigPts h M
  position_injective := bigPts_injective hMh
  cells := fun _ => Finset.univ
  cells_card := fun _ => by simp
  triangle := fun _ => bigTri h M
  triangle_eq_hull := fun _ => by rw [bigPts_image_univ]; rfl
  triangle_contains_ball := fun _ => ⟨0, M * h / 2, by positivity, fun y hy => by
    have hy' : ‖y‖ < M * h / 2 := by simpa using hy
    refine mem_bigTri_of_abs hMh (r := M * h / 2) ?_ ?_ (by linarith)
    · exact ((PiLp.norm_apply_le y 0).trans hy'.le)
    · exact ((PiLp.norm_apply_le y 1).trans hy'.le)⟩
  conforming := fun i j hij => absurd (Subsingleton.elim i j) hij
  φ := 0
  φ_cont := continuous_const
  linearPart := fun _ => 0
  offset := fun _ => 0
  affine_on_cell := fun _ _ _ => by simp
  neighborhood := ∅
  neighborhood_open := isOpen_empty
  closure_in_neighborhood := by simp
  neighborhood_covered := by simp

theorem range_bigMesh_cellBasis {h : ℝ} {M : ℕ} (hMh : 0 < (M : ℝ) * h) (i : Fin 1) :
    range ((bigMesh hMh).cellBasis i) =
      ({bigPts h M 0, bigPts h M 1, bigPts h M 2} : Set E2) := by
  rw [ArticleConformingMesh.range_cellBasis, ← ArticleConformingMesh.position_image_cells]
  exact bigPts_image_univ h M

theorem coords_of_three {b : Fin 3 → E2} {w : Fin 3 → ℝ} {j₀ j₁ j₂ : Fin 3}
    (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂) :
    ∑ j, w j • b j = w j₀ • b j₀ + w j₁ • b j₁ + w j₂ • b j₂ ∧
      ∑ j, w j = w j₀ + w j₁ + w j₂ := by
  fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Fin.sum_univ_three] at h01 h02 h12 ⊢ <;>
    exact ⟨by abel, by ring⟩

/-- Every small triangle of the refined big triangle lies in a Kuhn triangle of step `h`. -/
theorem rtri_subset_kuhn {h : ℝ} (hh : 0 < h) {M : ℕ} (hMh : 0 < (M : ℝ) * h)
    (r : RIdx 1 (4 * M)) :
    ∃ k σ, (bigMesh hMh).rtri (4 * M) r ⊆ kuhnTriangleCell h k σ := by
  classical
  have hN : 0 < 4 * M := by
    have : 0 < M := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp at hMh
      · exact hM
    omega
  set b := (bigMesh hMh).cellBasis r.1
  have hrange := range_bigMesh_cellBasis hMh r.1
  obtain ⟨j₀, e₀⟩ : bigPts h M 0 ∈ range b := by rw [hrange]; simp
  obtain ⟨j₁, e₁⟩ : bigPts h M 1 ∈ range b := by rw [hrange]; simp
  obtain ⟨j₂, e₂⟩ : bigPts h M 2 ∈ range b := by rw [hrange]; simp
  have hinj := bigPts_injective hMh
  have h01 : j₀ ≠ j₁ := fun e => by
    have := hinj (e₀.symm.trans ((congrArg b e).trans e₁)); exact absurd this (by decide)
  have h02 : j₀ ≠ j₂ := fun e => by
    have := hinj (e₀.symm.trans ((congrArg b e).trans e₂)); exact absurd this (by decide)
  have h12 : j₁ ≠ j₂ := fun e => by
    have := hinj (e₁.symm.trans ((congrArg b e).trans e₂)); exact absurd this (by decide)
  set B := r.2.base
  let a : ℤ := 2 * M - B j₀ - 1
  let bb : ℤ := -(M : ℤ) + B j₂
  let c : ℤ := -(M : ℤ) + B j₁
  refine ⟨![a, bb], boxPerm a bb c, fun x hx => ?_⟩
  have hslab := small_slab hN b r.2 x hx
  set w := fun j => b.coord j x
  obtain ⟨hcomb, hsum⟩ := coords_of_three (b := b) (w := w) h01 h02 h12
  have hx' := b.linear_combination_coord_eq_self x
  have hs1 := b.sum_coord_apply_eq_one x
  have hxe : x = w j₀ • bigPts h M 0 + w j₁ • bigPts h M 1 + w j₂ • bigPts h M 2 := by
    rw [← e₀, ← e₁, ← e₂, ← hcomb]; exact hx'.symm
  have hw : w j₀ + w j₁ + w j₂ = 1 := hsum ▸ hs1
  have hx0 : x 0 = w j₀ * (-(2 * M * h)) + (w j₁ + w j₂) * (-(2 * M * h) + 4 * M * h) := by
    rw [hxe]; simp [bigPts]; ring
  have hx1 : x 1 = (w j₀ + w j₁) * (-(M * h)) + w j₂ * (-(M * h) + 4 * M * h) := by
    rw [hxe]; simp [bigPts]; ring
  have hU : x 0 / h = 2 * M - 4 * M * w j₀ := by
    rw [div_eq_iff hh.ne', hx0]; linear_combination (-(2 * M * h) + 4 * M * h) * hw
  have hV : x 1 / h = -(M : ℝ) + 4 * M * w j₂ := by
    rw [div_eq_iff hh.ne', hx1]; linear_combination (-(M * h)) * hw
  have hW : x 0 / h - x 1 / h = -(M : ℝ) + 4 * M * w j₁ := by
    rw [hU, hV]; linear_combination (-4 * (M : ℝ)) * hw
  have hS0 := hslab j₀
  have hS1 := hslab j₁
  have hS2 := hslab j₂
  push_cast at hS0 hS1 hS2
  apply mem_kuhn_of_box hh
  · simp only [a]; push_cast; rw [hU]; linarith
  · simp only [a]; push_cast; rw [hU]; linarith
  · simp only [bb]; push_cast; rw [hV]; linarith
  · simp only [bb]; push_cast; rw [hV]; linarith
  · simp only [c]; push_cast; rw [hW]; linarith
  · simp only [c]; push_cast; rw [hW]; linarith

/-- The finite Kuhn mesh, with its data exposed: every triangle lies in a Kuhn
cell, the interpolant is affine on each triangle, the mesh covers the box
`|x₀|, |x₁| ≤ ρ`, and the interpolant vanishes off the mesh. -/
theorem exists_kuhn_mesh {f : Sp 2 → Tgt 3} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hfs : HasCompactSupport f) {h : ℝ} (hh : 0 < h) (ρ : ℝ) :
    ∃ (n m : ℕ) (T : RegularPlaneMesh n m) (A : Fin n → E2 →L[ℝ] E3) (b : Fin n → E3),
      (∀ i x, x ∈ T.triangle i → toTgt3.symm (pwInterp h f (toSp2 x)) = A i x + b i) ∧
      (∀ i, ∃ k σ, T.triangle i ⊆ kuhnTriangleCell h k σ) ∧
      (∀ x : E2, |x 0| ≤ ρ → |x 1| ≤ ρ → x ∈ ⋃ i, T.triangle i) ∧
      (∀ x, x ∉ ⋃ i, T.triangle i → toTgt3.symm (pwInterp h f (toSp2 x)) = 0) := by
  classical
  obtain ⟨R, hR, hsupp⟩ := exists_closedBall_tsupport_pwInterp_of_hasCompactSupport hfs hh
  set R' := max (R + h) ρ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * R' / h)
  have hMh' : 2 * R' < M * h := by
    rwa [div_lt_iff₀ hh] at hM
  have hR' : 0 < R' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hMh : 0 < (M : ℝ) * h := by nlinarith
  have hN : 0 < 4 * M := by
    have : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp at hMh
      · exact h0
    omega
  set Mb := bigMesh hMh
  set Rm := Mb.refine (4 * M) hN
  set e := Fintype.equivFin (RIdx 1 (4 * M))
  choose kk σσ hsub using rtri_subset_kuhn hh hMh
  have hunion : (⋃ i, Rm.toRegularPlaneMesh.triangle i) = bigTri h M := by
    change (⋃ i : Fin (Fintype.card (RIdx 1 (4 * M))), Mb.rtri (4 * M) (e.symm i)) = _
    have hu : (⋃ i : Fin (Fintype.card (RIdx 1 (4 * M))), Mb.rtri (4 * M) (e.symm i)) =
        ⋃ r : RIdx 1 (4 * M), Mb.rtri (4 * M) r := by
      apply Set.ext; intro y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨e.symm i, hi⟩
      · rintro ⟨r, hr⟩; exact ⟨e r, by simpa only [Equiv.symm_apply_apply] using hr⟩
    rw [hu, Mb.union_rtri hN]
    apply Set.ext; intro y
    simp [Mb, bigMesh]
  refine ⟨_, _, Rm.toRegularPlaneMesh,
    fun i => kuhnCellLinear h (kk (e.symm i)) (σσ (e.symm i)) f,
    fun i => kuhnCellOffset h (kk (e.symm i)) (σσ (e.symm i)) f, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    exact pwInterp_eq_clm_affine_on_kuhnTriangleCell hf hh _ _ x (hsub (e.symm i) hx)
  · intro i
    exact ⟨kk (e.symm i), σσ (e.symm i), hsub (e.symm i)⟩
  · intro x h0 h1
    rw [hunion]
    exact mem_bigTri_of_abs hMh (r := R') (h0.trans (le_max_right _ _))
      (h1.trans (le_max_right _ _)) hMh'.le
  · intro x hx
    rw [hunion] at hx
    have hnot : toSp2 x ∉ tsupport (pwInterp h f) := by
      intro hmem
      have hb := hsupp hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      apply hx
      refine mem_bigTri_of_abs hMh (r := R') ?_ ?_ hMh'.le
      · have := (norm_le_pi_norm (toSp2 x) 0).trans hb
        exact le_trans (by simpa [Real.norm_eq_abs, toSp2_apply] using this) (le_max_left _ _)
      · have := (norm_le_pi_norm (toSp2 x) 1).trans hb
        exact le_trans (by simpa [Real.norm_eq_abs, toSp2_apply] using this) (le_max_left _ _)
    simp [image_eq_zero_of_notMem_tsupport hnot]

/-- **The Kuhn interpolant of a compactly supported Lipschitz map is in
`Aff^reg_c(ℝ²;ℝ³)`.** -/
theorem affRegC_pwInterp {f : Sp 2 → Tgt 3} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hfs : HasCompactSupport f) {h : ℝ} (hh : 0 < h) :
    AffRegC (fun x : E2 => toTgt3.symm (pwInterp h f (toSp2 x))) := by
  obtain ⟨n, m, T, A, b, haff, -, -, hzero⟩ := exists_kuhn_mesh hf hfs hh 0
  exact ⟨toTgt3.symm.continuous.comp ((lipschitzWith_pwInterp hf hh).continuous.comp
    toSp2.continuous), n, m, T, A, b, haff, hzero⟩

/-- Kuhn cells have diameter at most `2h`. -/
theorem dist_le_of_mem_kuhnTriangleCell {h : ℝ} (hh : 0 < h) {k : Fin 2 → ℤ}
    {σ : Equiv.Perm (Fin 2)} {x y : E2} (hx : x ∈ kuhnTriangleCell h k σ)
    (hy : y ∈ kuhnTriangleCell h k σ) : dist x y ≤ 2 * h := by
  set B : Set E2 := {z | ∀ i, h * k i ≤ z i ∧ z i ≤ h * k i + h}
  have hB : kuhnTriangleCell h k σ ⊆ B := by
    apply convexHull_min
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      intro i
      rcases hz with rfl | rfl | rfl <;>
        · change h * k i ≤ kuhnVertex h k σ _ i ∧ kuhnVertex h k σ _ i ≤ h * k i + h
          simp only [kuhnVertex]
          split_ifs <;> constructor <;> nlinarith
    · intro a ha c hc s t hs ht hst i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      obtain ⟨a1, a2⟩ := ha i
      obtain ⟨c1, c2⟩ := hc i
      constructor
      · calc h * k i = s * (h * k i) + t * (h * k i) := by rw [← add_mul, hst, one_mul]
          _ ≤ s * a i + t * c i := by gcongr
      · calc s * a i + t * c i ≤ s * (h * k i + h) + t * (h * k i + h) := by gcongr
          _ = h * k i + h := by rw [← add_mul, hst, one_mul]
  have hx' := hB hx
  have hy' := hB hy
  rw [dist_eq_norm]
  have hexp := plane_vector_expansion (x - y)
  rw [hexp]
  have hb0 : ‖basisVector 0‖ = 1 := by simp [basisVector]
  have hb1 : ‖basisVector 1‖ = 1 := by simp [basisVector]
  calc ‖(x - y) 0 • basisVector 0 + (x - y) 1 • basisVector 1‖
      ≤ |(x - y) 0| + |(x - y) 1| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, hb0, hb1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
    _ ≤ h + h := by
        gcongr
        · rw [abs_le]; simp only [PiLp.sub_apply]
          constructor <;> linarith [(hx' 0).1, (hx' 0).2, (hy' 0).1, (hy' 0).2]
        · rw [abs_le]; simp only [PiLp.sub_apply]
          constructor <;> linarith [(hx' 1).1, (hx' 1).2, (hy' 1).1, (hy' 1).2]
    _ = 2 * h := by ring

end

end BenBelgacemBennequin
