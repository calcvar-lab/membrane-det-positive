import BenBelgacemBennequin.MeshCombinatorics

/-! Geometry of the open Kuhn simplices and their closed triangular hulls. -/

namespace BenBelgacemBennequin

open Set Finset Homogenization
open scoped NNReal

noncomputable section

private theorem mem_convexHull_of_fin3_weights {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : Fin 3 → E) (μ : Fin 3 → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1) :
    (∑ i, μ i • p i) ∈ convexHull ℝ (range p) := by
  exact (convex_convexHull ℝ (range p)).sum_mem (fun i _ => hμ i) hsum
    (fun i _ => subset_convexHull ℝ (range p) ⟨i, rfl⟩)

/-- Every open two-dimensional Kuhn piece is nonempty: use fractional
coordinates `2/3` and `1/3` in the order specified by the permutation. -/
theorem exists_mem_kuhnPiece {h : ℝ} (hh : 0 < h) (k : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) : ∃ x, x ∈ Homogenization.kuhnPiece h k σ := by
  let x : Sp 2 := fun i => h * ((k i : ℝ) + if i = σ 0 then 2 / 3 else 1 / 3)
  have hy0 : Homogenization.kuhnFrac h k x (σ 0) = 2 / 3 := by
    simp [Homogenization.kuhnFrac, x, hh.ne']
  have hy1 : Homogenization.kuhnFrac h k x (σ 1) = 1 / 3 := by
    simp [Homogenization.kuhnFrac, x, hh.ne']
  refine ⟨x, ?_⟩
  constructor
  · intro i
    have hi : i = σ 0 ∨ i = σ 1 := by
      let q := σ.symm i
      have hq : q = 0 ∨ q = 1 := by
        rcases Fin.eq_zero_or_eq_succ q with hz | ⟨r, hr⟩
        · exact Or.inl hz
        · have : r = 0 := Fin.eq_zero r
          subst r
          exact Or.inr hr
      rcases hq with hq | hq
      · left
        dsimp [q] at hq
        exact (Equiv.apply_symm_apply σ i).symm.trans (congrArg σ hq)
      · right
        dsimp [q] at hq
        exact (Equiv.apply_symm_apply σ i).symm.trans (congrArg σ hq)
    rcases hi with hi | hi
    · rw [hi, hy0]
      norm_num
    · rw [hi, hy1]
      norm_num
  · intro a b hab
    fin_cases a
    · fin_cases b
      · norm_num at hab
      · simpa [hy0, hy1] using (by norm_num : (1 / 3 : ℝ) < 2 / 3)
    · fin_cases b
      · norm_num at hab
      · norm_num at hab

/-- The model-space vertices and barycentric weights of a point in an open
Kuhn simplex. -/
theorem kuhnPiece_mem_modelHull {h : ℝ} (hh : 0 < h) (k : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) {x : Sp 2}
    (hx : x ∈ Homogenization.kuhnPiece h k σ) :
    x ∈ convexHull ℝ
      (range fun j : Fin 3 => Homogenization.kuhnVertex h k σ j.1) := by
  let p : Fin 3 → Sp 2 := fun j => Homogenization.kuhnVertex h k σ j.1
  let μ : Fin 3 → ℝ := fun j =>
    if j.1 = 0 then 1 - Homogenization.kuhnFrac h k x (σ 0)
    else if j.1 = 1 then
      Homogenization.kuhnFrac h k x (σ 0) - Homogenization.kuhnFrac h k x (σ 1)
    else Homogenization.kuhnFrac h k x (σ 1)
  have hμ : ∀ j, 0 ≤ μ j := by
    intro j
    fin_cases j
    · simp [μ]
      linarith [hx.1 (σ 0)]
    · simp [μ]
      have hanti := hx.2 (show (0 : Fin 2) < 1 by decide)
      linarith
    · simp [μ]
      linarith [hx.1 (σ 1)]
  have hsum : ∑ j, μ j = 1 := by
    simp [μ, Fin.sum_univ_succ]
  have hcoord (i : Fin 2) :
      x i = ∑ j : Fin 3, μ j * Homogenization.kuhnVertex h k σ j.1 i := by
    let q := σ.symm i
    have hqi : σ q = i := Equiv.apply_symm_apply σ i
    have hq : q = 0 ∨ q = 1 := by
      rcases Fin.eq_zero_or_eq_succ q with hzero | ⟨r, hr⟩
      · exact Or.inl hzero
      · have hr0 : r = 0 := Fin.eq_zero r
        subst r
        exact Or.inr hr
    rcases hq with hq | hq
    · rw [← hqi, hq]
      simp [μ, Homogenization.kuhnVertex, Homogenization.kuhnFrac, Fin.sum_univ_succ]
      field_simp [hh.ne']
      ring
    · rw [← hqi, hq]
      simp [μ, Homogenization.kuhnVertex, Homogenization.kuhnFrac, Fin.sum_univ_succ]
      field_simp [hh.ne']
      ring
  have hrepr : x = ∑ j, μ j • p j := by
    ext i
    rw [Finset.sum_apply]
    simpa [p, smul_eq_mul] using hcoord i
  rw [hrepr]
  exact mem_convexHull_of_fin3_weights p μ hμ hsum

/-- An open Kuhn simplex is contained in the closed triangle spanned by its
three successive Kuhn vertices. -/
theorem image_kuhnPiece_subset_kuhnTriangleCell {h : ℝ} (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    toSp2.symm '' Homogenization.kuhnPiece h k σ ⊆ kuhnTriangleCell h k σ := by
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hxHull := kuhnPiece_mem_modelHull hh k σ hx
  have hmap : (toSp2.symm : Sp 2 →ₗ[ℝ] E2) x ∈
      (toSp2.symm : Sp 2 →ₗ[ℝ] E2) '' convexHull ℝ
        (range fun j : Fin 3 => Homogenization.kuhnVertex h k σ j.1) :=
    ⟨x, hxHull, rfl⟩
  have hconv := hmap
  rw [LinearMap.image_convexHull] at hconv
  have hrange :
      range (fun j : Fin 3 => toSp2.symm (Homogenization.kuhnVertex h k σ j.1)) =
        ({toSp2.symm (Homogenization.kuhnVertex h k σ 0),
          toSp2.symm (Homogenization.kuhnVertex h k σ 1),
          toSp2.symm (Homogenization.kuhnVertex h k σ 2)} : Set E2) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have himageRange :
      (toSp2.symm : Sp 2 →ₗ[ℝ] E2) ''
          range (fun j : Fin 3 => Homogenization.kuhnVertex h k σ j.1) =
        range (fun j : Fin 3 => toSp2.symm (Homogenization.kuhnVertex h k σ j.1)) := by
    ext z
    constructor
    · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Homogenization.kuhnVertex h k σ j.1, ⟨j, rfl⟩, rfl⟩
  rw [himageRange, hrange] at hconv
  simpa [kuhnTriangleCell] using hconv

/-- Every closed Kuhn triangle has nonempty interior, witnessed by a ball
inside the image of its open Kuhn simplex. -/
theorem kuhnTriangleCell_contains_ball {h : ℝ} (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    ∃ z r, 0 < r ∧ Metric.ball z r ⊆ kuhnTriangleCell h k σ := by
  obtain ⟨x, hx⟩ := exists_mem_kuhnPiece hh k σ
  let V : Set E2 := toSp2.symm '' Homogenization.kuhnPiece h k σ
  have hVo : IsOpen V := by
    dsimp [V]
    exact toSp2.toHomeomorph.symm.isOpenMap
      (Homogenization.kuhnPiece h k σ) (Homogenization.isOpen_kuhnPiece h k σ)
  have hzV : toSp2.symm x ∈ V := ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo (toSp2.symm x) hzV
  refine ⟨toSp2.symm x, r, hr, ?_⟩
  intro y hy
  apply image_kuhnPiece_subset_kuhnTriangleCell hh k σ
  change y ∈ V
  exact hball hy

/-- The affine formula for the Kuhn interpolant extends from the open simplex
to its closure by continuity. -/
theorem pwInterp_eq_affine_on_kuhnClosure {f : Sp 2 → Tgt 3} {h : ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    ∀ x ∈ closure (Homogenization.kuhnPiece h k σ),
      Homogenization.pwInterp h f x =
        f (Homogenization.kuhnVertex h k σ 0) +
          ∑ j : Fin 2, Homogenization.kuhnFrac h k x (σ j) •
            (f (Homogenization.kuhnVertex h k σ (j + 1)) -
              f (Homogenization.kuhnVertex h k σ j)) := by
  let A : Sp 2 → Tgt 3 := fun x =>
    f (Homogenization.kuhnVertex h k σ 0) +
      ∑ j : Fin 2, Homogenization.kuhnFrac h k x (σ j) •
        (f (Homogenization.kuhnVertex h k σ (j + 1)) -
          f (Homogenization.kuhnVertex h k σ j))
  have hfrac (i : Fin 2) :
      Continuous (fun x : Sp 2 => Homogenization.kuhnFrac h k x i) := by
    simp only [Homogenization.kuhnFrac]
    fun_prop (disch := norm_num [hh.ne'])
  have hA : Continuous A := by
    dsimp [A]
    fun_prop
  have hclosed : IsClosed {x | Homogenization.pwInterp h f x = A x} :=
    isClosed_eq (Homogenization.lipschitzWith_pwInterp hf hh).continuous hA
  have hpiece : Homogenization.kuhnPiece h k σ ⊆
      {x | Homogenization.pwInterp h f x = A x} := by
    intro x hx
    exact Homogenization.pwInterp_eq_on_kuhnPiece hx
  intro x hx
  change x ∈ closure (Homogenization.kuhnPiece h k σ) at hx
  have hx' : x ∈ {x | Homogenization.pwInterp h f x = A x} :=
    hclosed.closure_subset_iff.mpr hpiece hx
  simpa [A] using hx'

end

end BenBelgacemBennequin
