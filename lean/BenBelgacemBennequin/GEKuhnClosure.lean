import BenBelgacemBennequin.GEKuhnGeometry

/-! The closed hull of a two dimensional Kuhn simplex is the closure of its
open piece. This identifies the cells on which the affine interpolant formula
holds. -/

namespace BenBelgacemBennequin

open Set Finset Homogenization
open scoped NNReal

noncomputable section

private theorem fin2_perm_index_cases (σ : Equiv.Perm (Fin 2)) (i : Fin 2) :
    i = σ 0 ∨ i = σ 1 := by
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

private def kuhnCenter (h : ℝ) (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) : Sp 2 :=
  fun i => h * ((k i : ℝ) + if i = σ 0 then 2 / 3 else 1 / 3)

private theorem kuhnCenter_frac {h : ℝ} (hh : 0 < h) (k : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) :
    kuhnFrac h k (kuhnCenter h k σ) (σ 0) = 2 / 3 ∧
    kuhnFrac h k (kuhnCenter h k σ) (σ 1) = 1 / 3 := by
  constructor <;> simp [kuhnFrac, kuhnCenter, hh.ne']

private theorem kuhnVertex_fracs {h : ℝ} (hh : 0 < h) (k : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) :
    (kuhnFrac h k (kuhnVertex h k σ 0) (σ 0) = 0 ∧
      kuhnFrac h k (kuhnVertex h k σ 0) (σ 1) = 0) ∧
    (kuhnFrac h k (kuhnVertex h k σ 1) (σ 0) = 1 ∧
      kuhnFrac h k (kuhnVertex h k σ 1) (σ 1) = 0) ∧
    (kuhnFrac h k (kuhnVertex h k σ 2) (σ 0) = 1 ∧
      kuhnFrac h k (kuhnVertex h k σ 2) (σ 1) = 1) := by
  have hσ : σ 0 ≠ σ 1 := fun e => Fin.zero_ne_one (σ.injective e)
  simp [kuhnFrac, kuhnVertex, hσ, hh.ne']

private theorem kuhnFrac_line {h : ℝ} (hh : 0 < h) (k : Fin 2 → ℤ)
    {p x : Sp 2} (t : ℝ) (i : Fin 2) :
    kuhnFrac h k (p + t • (x - p)) i =
      kuhnFrac h k p i + t * (kuhnFrac h k x i - kuhnFrac h k p i) := by
  simp only [kuhnFrac, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  field_simp [hh.ne']
  ring

private theorem kuhnPiece_convex {h : ℝ} (hh : 0 < h) (k : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) : Convex ℝ (kuhnPiece h k σ) := by
  intro x hx y hy a b ha hb hab
  change (∀ i, 0 < kuhnFrac h k (a • x + b • y) i ∧
      kuhnFrac h k (a • x + b • y) i < 1) ∧
    StrictAnti (fun j => kuhnFrac h k (a • x + b • y) (σ j))
  have hcombo (i : Fin 2) :
      kuhnFrac h k (a • x + b • y) i =
        a * kuhnFrac h k x i + b * kuhnFrac h k y i := by
    simp only [kuhnFrac, Pi.add_apply, Pi.smul_apply]
    change (a * x i + b * y i) / h - k i =
      a * (x i / h - k i) + b * (y i / h - k i)
    have hmul : (a + b) * (k i : ℝ) = (k i : ℝ) := by rw [hab]; ring
    calc
      (a * x i + b * y i) / h - k i =
          a * (x i / h) + b * (y i / h) - k i := by rw [add_div]; ring
      _ = a * (x i / h) + b * (y i / h) - (a + b) * k i := by rw [hmul]
      _ = a * (x i / h - k i) + b * (y i / h - k i) := by ring
  constructor
  · intro i
    rw [hcombo]
    constructor
    · have hxi := (hx.1 i).1
      have hyi := (hy.1 i).1
      by_cases ha0 : a = 0
      · subst a
        have hb1 : b = 1 := by linarith
        simpa [hb1] using hyi
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hterm : 0 < a * kuhnFrac h k x i := mul_pos hap hxi
        have hother : 0 ≤ b * kuhnFrac h k y i := mul_nonneg hb hyi.le
        linarith
    · have hxa := (hx.1 i).2
      have hyb := (hy.1 i).2
      by_cases hb0 : b = 0
      · subst b
        have ha1 : a = 1 := by linarith
        simpa [ha1] using hxa
      · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hweak : a * kuhnFrac h k x i ≤ a := by
          calc
            a * kuhnFrac h k x i ≤ a * 1 := mul_le_mul_of_nonneg_left hxa.le ha
            _ = a := mul_one _
        have hstrict : b * kuhnFrac h k y i < b := by
          calc
            b * kuhnFrac h k y i < b * 1 := mul_lt_mul_of_pos_left hyb hbp
            _ = b := mul_one _
        rw [← hab]
        exact add_lt_add_of_le_of_lt hweak hstrict
  · intro i j hij
    change kuhnFrac h k (a • x + b • y) (σ j) <
      kuhnFrac h k (a • x + b • y) (σ i)
    rw [hcombo (σ j), hcombo (σ i)]
    have hxi := hx.2 hij
    have hyi := hy.2 hij
    have hgapx : 0 < kuhnFrac h k x (σ i) - kuhnFrac h k x (σ j) := sub_pos.mpr hxi
    have hgapy : 0 < kuhnFrac h k y (σ i) - kuhnFrac h k y (σ j) := sub_pos.mpr hyi
    have hsum : 0 < a * (kuhnFrac h k x (σ i) - kuhnFrac h k x (σ j)) +
        b * (kuhnFrac h k y (σ i) - kuhnFrac h k y (σ j)) := by
      by_cases ha0 : a = 0
      · subst a
        have hb1 : b = 1 := by linarith
        simpa [hb1] using hgapy
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        exact add_pos_of_pos_of_nonneg (mul_pos hap hgapx)
          (mul_nonneg hb hgapy.le)
    linarith

private theorem kuhnPath_mem_piece {h : ℝ} (hh : 0 < h) (k : Fin 2 → ℤ)
    (σ : Equiv.Perm (Fin 2)) {j : Fin 3} {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    kuhnVertex h k σ j.1 + t •
        (kuhnCenter h k σ - kuhnVertex h k σ j.1) ∈ kuhnPiece h k σ := by
  have hc := kuhnCenter_frac hh k σ
  have hv := kuhnVertex_fracs hh k σ
  have hfrac (i : Fin 2) :
      kuhnFrac h k (kuhnVertex h k σ j.1 + t •
        (kuhnCenter h k σ - kuhnVertex h k σ j.1)) i =
        kuhnFrac h k (kuhnVertex h k σ j.1) i + t *
          (kuhnFrac h k (kuhnCenter h k σ) i -
            kuhnFrac h k (kuhnVertex h k σ j.1) i) :=
    kuhnFrac_line hh k t i
  have hidx : ∀ i : Fin 2, i = σ 0 ∨ i = σ 1 := fin2_perm_index_cases σ
  have h0 : 0 < kuhnFrac h k (kuhnVertex h k σ j.1 +
      t • (kuhnCenter h k σ - kuhnVertex h k σ j.1)) (σ 0) ∧
      kuhnFrac h k (kuhnVertex h k σ j.1 +
      t • (kuhnCenter h k σ - kuhnVertex h k σ j.1)) (σ 0) < 1 := by
    rw [hfrac (σ 0), hc.1]
    fin_cases j <;> simp [hv] <;> constructor <;> nlinarith
  have h1 : 0 < kuhnFrac h k (kuhnVertex h k σ j.1 +
      t • (kuhnCenter h k σ - kuhnVertex h k σ j.1)) (σ 1) ∧
      kuhnFrac h k (kuhnVertex h k σ j.1 +
      t • (kuhnCenter h k σ - kuhnVertex h k σ j.1)) (σ 1) < 1 := by
    rw [hfrac (σ 1), hc.2]
    fin_cases j <;> simp [hv] <;> constructor <;> nlinarith
  constructor
  · intro i
    rcases hidx i with hi | hi
    · simpa [hi] using h0
    · simpa [hi] using h1
  · intro a b hab
    have hab' : a = 0 ∧ b = 1 := by omega
    rcases hab' with ⟨rfl, rfl⟩
    have h0v := hfrac (σ 0)
    have h1v := hfrac (σ 1)
    rw [hc.1] at h0v
    rw [hc.2] at h1v
    fin_cases j <;> simp [hv] at h0v h1v ⊢ <;> nlinarith

private theorem kuhnVertex_mem_closure_piece {h : ℝ} (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) (j : Fin 3) :
    kuhnVertex h k σ j.1 ∈ closure (kuhnPiece h k σ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let p := kuhnVertex h k σ j.1
  let c := kuhnCenter h k σ
  let t := min (1 / 2 : ℝ) (ε / (‖c - p‖ + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z := p + t • (c - p)
  refine ⟨z, kuhnPath_mem_piece hh k σ ht ht1, ?_⟩
  rw [dist_eq_norm, norm_sub_rev, show z - p = t • (c - p) by dsimp [z]; abel, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  dsimp [t]
  have hratio : ε / (‖c - p‖ + 1) * ‖c - p‖ < ε := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [norm_nonneg (c - p), hε]
  have htbound : t ≤ ε / (‖c - p‖ + 1) := min_le_right _ _
  exact (mul_le_mul_of_nonneg_right htbound (norm_nonneg _)).trans_lt hratio

theorem kuhnModelTriangle_subset_closure_piece {h : ℝ} (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    convexHull ℝ (range fun j : Fin 3 => kuhnVertex h k σ j.1) ⊆
      closure (kuhnPiece h k σ) := by
  apply convexHull_min
  · rintro x ⟨j, rfl⟩
    exact kuhnVertex_mem_closure_piece hh k σ j
  · exact (kuhnPiece_convex hh k σ).closure

/-- Conversely, every point in the open simplex lies in the closed hull, and
that hull is closed. -/
theorem kuhnClosure_piece_subset_modelTriangle {h : ℝ} (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    closure (kuhnPiece h k σ) ⊆
      convexHull ℝ (range fun j : Fin 3 => kuhnVertex h k σ j.1) := by
  have hcompact : IsCompact (convexHull ℝ
      (range fun j : Fin 3 => kuhnVertex h k σ j.1)) := by
    apply (Set.finite_range _).isCompact_convexHull ℝ
  apply closure_minimal ?_ hcompact.isClosed
  intro x hx
  exact kuhnPiece_mem_modelHull hh k σ hx

/-- The closure of each open Kuhn simplex is exactly its closed triangular
convex hull. -/
theorem closure_kuhnPiece_eq_modelTriangle {h : ℝ} (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    closure (kuhnPiece h k σ) =
      convexHull ℝ (range fun j : Fin 3 => kuhnVertex h k σ j.1) := by
  apply Set.Subset.antisymm
  · exact kuhnClosure_piece_subset_modelTriangle hh k σ
  · exact kuhnModelTriangle_subset_closure_piece hh k σ

/-- In Euclidean coordinates, the closure of the image of a Kuhn simplex is
the closed triangular cell used by the finite mesh. -/
theorem closure_image_kuhnPiece_eq_kuhnTriangleCell {h : ℝ} (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    closure (toSp2.symm '' kuhnPiece h k σ) = kuhnTriangleCell h k σ := by
  change closure ((toSp2.toHomeomorph.symm) '' kuhnPiece h k σ) = _
  rw [← toSp2.toHomeomorph.symm.image_closure, closure_kuhnPiece_eq_modelTriangle hh k σ]
  change (toSp2.symm : Sp 2 →ₗ[ℝ] E2) ''
      convexHull ℝ (range fun j : Fin 3 => kuhnVertex h k σ j.1) = _
  rw [LinearMap.image_convexHull]
  have hrange :
      range (fun j : Fin 3 => toSp2.symm (kuhnVertex h k σ j.1)) =
        ({toSp2.symm (kuhnVertex h k σ 0),
          toSp2.symm (kuhnVertex h k σ 1),
          toSp2.symm (kuhnVertex h k σ 2)} : Set E2) := by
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
        range (fun j : Fin 3 => kuhnVertex h k σ j.1) =
          range (fun j : Fin 3 => toSp2.symm (kuhnVertex h k σ j.1)) := by
    ext z
    constructor
    · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨kuhnVertex h k σ j.1, ⟨j, rfl⟩, rfl⟩
  rw [himageRange, hrange]
  simpa [kuhnTriangleCell, hrange]

/-- On the entire closed triangle, the interpolant equals the affine formula
specified by the adjacent Kuhn vertex values. -/
theorem pwInterp_eq_formula_on_kuhnTriangleCell {f : Sp 2 → Tgt 3} {h : ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (hh : 0 < h)
    (k : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) (x : E2)
    (hx : x ∈ kuhnTriangleCell h k σ) :
    Homogenization.pwInterp h f (toSp2 x) =
      f (Homogenization.kuhnVertex h k σ 0) +
        ∑ j : Fin 2, Homogenization.kuhnFrac h k (toSp2 x) (σ j) •
          (f (Homogenization.kuhnVertex h k σ (j + 1)) -
            f (Homogenization.kuhnVertex h k σ j)) := by
  have hxcl : x ∈ closure (toSp2.symm '' Homogenization.kuhnPiece h k σ) := by
    rw [closure_image_kuhnPiece_eq_kuhnTriangleCell hh k σ]
    exact hx
  have hxcl' := hxcl
  change x ∈ closure ((toSp2.toHomeomorph.symm) '' Homogenization.kuhnPiece h k σ) at hxcl'
  have hximage : x ∈ toSp2.toHomeomorph.symm '' closure
      (Homogenization.kuhnPiece h k σ) := by
    rwa [← toSp2.toHomeomorph.symm.image_closure] at hxcl'
  rcases hximage with ⟨y, hy, hxy⟩
  have hformula := pwInterp_eq_affine_on_kuhnClosure hf hh k σ y hy
  have hyEq : y = toSp2 x := by
    have h := congrArg toSp2 hxy
    simpa using h
  simpa [hyEq] using hformula

end

end BenBelgacemBennequin
