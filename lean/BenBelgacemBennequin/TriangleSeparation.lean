import BenBelgacemBennequin.CrossProduct
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Conformity of two separated triangles

Two triangles `T₁ = conv(range b₁)` and `T₂ = conv(range b₂)` lying on the two
sides of a line `{f = c}`, such that a vertex of either triangle lying in the
other one is a vertex of it, meet exactly in the convex hull of their common
vertices. This is the geometric core of the conformity of refined meshes.
-/

namespace BenBelgacemBennequin

open Set Finset

noncomputable section

/-- An affine function evaluated through barycentric coordinates. -/
theorem affine_eval_coord {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ E2)
    (f : E2 →ᵃ[ℝ] ℝ) (x : E2) : f x = ∑ l, b.coord l x * f (b l) := by
  have hsum := b.sum_coord_apply_eq_one x
  conv_lhs => rw [← b.affineCombination_coord_eq_self x]
  rw [Finset.map_affineCombination _ _ _ hsum,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  simp [smul_eq_mul, Function.comp]

/-- On a convex combination where `f ≤ c`, a vertex with positive weight
lies on the level set as soon as the point does. -/
theorem level_of_pos_coord {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ E2)
    (f : E2 →ᵃ[ℝ] ℝ) {c : ℝ} (hle : ∀ l, f (b l) ≤ c) {x : E2}
    (hx : x ∈ convexHull ℝ (range b)) (hfx : f x = c) :
    ∀ l, 0 < b.coord l x → f (b l) = c := by
  rw [b.convexHull_eq_nonneg_coord] at hx
  have hsum := b.sum_coord_apply_eq_one x
  have hzero : ∑ l, b.coord l x * (c - f (b l)) = 0 := by
    have h1 : ∑ l, b.coord l x * (c - f (b l)) =
        c * ∑ l, b.coord l x - ∑ l, b.coord l x * f (b l) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, hsum, ← affine_eval_coord, hfx]; ring
  have hnn : ∀ l ∈ (Finset.univ : Finset ι), 0 ≤ b.coord l x * (c - f (b l)) :=
    fun l _ => mul_nonneg (hx l) (sub_nonneg.mpr (hle l))
  intro l hl
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero l (Finset.mem_univ l)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hl.ne'
  · linarith

/-- The kernel of a nonzero linear form on the plane is a line. -/
theorem exists_kernel_direction (g : E2 →ₗ[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ d : E2, d ≠ 0 ∧ ∀ y, g y = 0 → y = (inner ℝ y d / ‖d‖ ^ 2) • d := by
  set e0 : E2 := EuclideanSpace.single 0 1
  set e1 : E2 := EuclideanSpace.single 1 1
  set α := g e0
  set β := g e1
  have hy : ∀ y : E2, y = y 0 • e0 + y 1 • e1 := by
    intro y; ext i; fin_cases i <;> simp [e0, e1]
  have hgy : ∀ y : E2, g y = y 0 * α + y 1 * β := by
    intro y; conv_lhs => rw [hy y]
    simp [α, β, smul_eq_mul]
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push Not at h
    apply hg; ext y; simp [hgy, h.1, h.2]
  set d : E2 := (-β) • e0 + α • e1
  have hd0 : d 0 = -β := by simp [d, e0, e1]
  have hd1 : d 1 = α := by simp [d, e0, e1]
  have hdne : d ≠ 0 := by
    intro h
    rcases hαβ with h' | h'
    · apply h'; rw [← hd1, h]; rfl
    · apply h'; have := hd0; rw [h] at this; simp at this; linarith
  refine ⟨d, hdne, fun y hy0 => ?_⟩
  have hgy0 : y 0 * α + y 1 * β = 0 := by rw [← hgy]; exact hy0
  -- y is a multiple of d
  obtain ⟨t, ht⟩ : ∃ t : ℝ, y = t • d := by
    rcases hαβ with h' | h'
    · refine ⟨y 1 / α, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, hd0]
        field_simp; linarith
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, hd1]
        field_simp
    · refine ⟨-(y 0 / β), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, hd0]
        field_simp
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, hd1]
        field_simp; linarith
  have hnd : ‖d‖ ^ 2 ≠ 0 := by positivity
  rw [ht, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  rw [mul_div_assoc, div_self hnd, mul_one]

/-- Points of a line ordered by a real parameter: a point whose parameter lies
between two others lies on the segment joining them. -/
theorem mem_segment_of_param {x d y z w : E2} {τy τz τw : ℝ}
    (hy : y = x + τy • d) (hz : z = x + τz • d) (hw : w = x + τw • d)
    (h1 : τy ≤ τw) (h2 : τw ≤ τz) : w ∈ segment ℝ y z := by
  rcases h1.lt_or_eq with h1 | h1
  · have hlt : 0 < τz - τy := by linarith
    set s := (τw - τy) / (τz - τy)
    refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hlt]; linarith
    · exact div_nonneg (by linarith) hlt.le
    · rw [hy, hz, hw]
      have : τw = (1 - s) * τy + s * τz := by
        simp only [s]; field_simp; ring
      rw [this]
      simp only [smul_add, smul_smul, add_smul]
      module
  · rw [hw, ← h1, ← hy]; exact left_mem_segment ℝ y z

/-- Along the level line through `x`, each triangle containing `x` has a
vertex on the level line on each side of `x`. -/
theorem exists_level_vertices_both_sides {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ E2)
    (g τa : E2 →ᵃ[ℝ] ℝ) (c' : ℝ) (hle : ∀ l, g (b l) ≤ c') {x : E2}
    (hx : x ∈ convexHull ℝ (range b)) (hgx : g x = c') (hτx : τa x = 0) :
    (∃ l, g (b l) = c' ∧ τa (b l) ≤ 0) ∧ (∃ l, g (b l) = c' ∧ 0 ≤ τa (b l)) := by
  have hpos := level_of_pos_coord b g hle hx hgx
  have hx' := hx
  rw [b.convexHull_eq_nonneg_coord] at hx'
  have hsum := b.sum_coord_apply_eq_one x
  have heval : τa x = ∑ l, b.coord l x * τa (b l) := affine_eval_coord b τa x
  obtain ⟨l₀, hl₀⟩ : ∃ l, 0 < b.coord l x := by
    by_contra h
    push Not at h
    have : ∑ l, b.coord l x ≤ 0 := Finset.sum_nonpos fun l _ => h l
    linarith
  constructor
  · by_contra h
    push Not at h
    have hpos' : 0 < ∑ l, b.coord l x * τa (b l) := by
      apply Finset.sum_pos'
      · intro l _
        rcases (hx' l).lt_or_eq with hl | hl
        · exact (mul_pos hl (h l (hpos l hl))).le
        · rw [← hl, zero_mul]
      · exact ⟨l₀, Finset.mem_univ _, mul_pos hl₀ (h l₀ (hpos l₀ hl₀))⟩
    linarith
  · by_contra h
    push Not at h
    have hneg : ∑ l, b.coord l x * τa (b l) < 0 := by
      apply Finset.sum_neg'
      · intro l _
        rcases (hx' l).lt_or_eq with hl | hl
        · exact (mul_neg_of_pos_of_neg hl (h l (hpos l hl))).le
        · rw [← hl, zero_mul]
      · exact ⟨l₀, Finset.mem_univ _, mul_neg_of_pos_of_neg hl₀ (h l₀ (hpos l₀ hl₀))⟩
    linarith

/-- **Conformity of separated triangles.** -/
theorem inter_subset_convexHull_common {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : AffineBasis ι₁ ℝ E2) (b₂ : AffineBasis ι₂ ℝ E2)
    (f : E2 →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) (c : ℝ)
    (h₁ : ∀ x ∈ convexHull ℝ (range b₁), f x ≤ c)
    (h₂ : ∀ x ∈ convexHull ℝ (range b₂), c ≤ f x)
    (hv₁ : ∀ l, b₁ l ∈ convexHull ℝ (range b₂) → b₁ l ∈ range b₂)
    (hv₂ : ∀ l, b₂ l ∈ convexHull ℝ (range b₁) → b₂ l ∈ range b₁) :
    convexHull ℝ (range b₁) ∩ convexHull ℝ (range b₂) ⊆
      convexHull ℝ (range b₁ ∩ range b₂) := by
  rintro x ⟨hx₁, hx₂⟩
  have hfx : f x = c := le_antisymm (h₁ x hx₁) (h₂ x hx₂)
  obtain ⟨d, hd, hker⟩ := exists_kernel_direction f.linear hf
  set τ : E2 → ℝ := fun z => inner ℝ (z - x) d / ‖d‖ ^ 2
  have hline : ∀ z, f z = c → z = x + τ z • d := by
    intro z hz
    have hlin : f.linear (z - x) = 0 := by
      rw [show z - x = z -ᵥ x from rfl, AffineMap.linearMap_vsub, vsub_eq_sub, hz, hfx, sub_self]
    have := hker _ hlin
    simp only [τ]
    rw [← this]; abel
  have hτx : τ x = 0 := by simp [τ]
  let L : E2 →ₗ[ℝ] ℝ := (1 / ‖d‖ ^ 2) • (innerSL ℝ d).toLinearMap
  let τa : E2 →ᵃ[ℝ] ℝ :=
    { toFun := τ
      linear := L
      map_vadd' := by
        intro z v
        simp only [vadd_eq_add, τ, L, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply, smul_eq_mul]
        rw [add_sub_assoc, inner_add_left, real_inner_comm d v]; ring }
  have hτa : ∀ z, τa z = τ z := fun z => rfl
  have hle₁ : ∀ l, f (b₁ l) ≤ c := fun l => h₁ _ (subset_convexHull ℝ _ ⟨l, rfl⟩)
  have hle₂ : ∀ l, (-f) (b₂ l) ≤ -c := fun l => by
    have := h₂ _ (subset_convexHull ℝ _ ⟨l, rfl⟩); simp only [AffineMap.coe_neg, Pi.neg_apply]
    linarith
  obtain ⟨⟨l₁, hl₁f, hl₁τ⟩, ⟨l₂, hl₂f, hl₂τ⟩⟩ :=
    exists_level_vertices_both_sides b₁ f τa c hle₁ hx₁ hfx hτx
  obtain ⟨⟨m₁, hm₁f, hm₁τ⟩, ⟨m₂, hm₂f, hm₂τ⟩⟩ :=
    exists_level_vertices_both_sides b₂ (-f) τa (-c) hle₂ hx₂ (by simp [hfx]) hτx
  have hm₁f' : f (b₂ m₁) = c := by simp only [AffineMap.coe_neg, Pi.neg_apply] at hm₁f; linarith
  have hm₂f' : f (b₂ m₂) = c := by simp only [AffineMap.coe_neg, Pi.neg_apply] at hm₂f; linarith
  set p := b₁ l₁
  set p' := b₁ l₂
  set q := b₂ m₁
  set q' := b₂ m₂
  have hp := hline p hl₁f
  have hp' := hline p' hl₂f
  have hq := hline q hm₁f'
  have hq' := hline q' hm₂f'
  have hxl : x = x + τ x • d := by rw [hτx, zero_smul, add_zero]
  have hseg₁ : segment ℝ p p' ⊆ convexHull ℝ (range b₁) :=
    segment_subset_convexHull (mem_range_self l₁) (mem_range_self l₂)
  have hseg₂ : segment ℝ q q' ⊆ convexHull ℝ (range b₂) :=
    segment_subset_convexHull (mem_range_self m₁) (mem_range_self m₂)
  -- the lower and upper common endpoints
  obtain ⟨lo, hlo, hloτ, hlo_eq⟩ : ∃ lo, lo ∈ range b₁ ∩ range b₂ ∧ τ lo ≤ 0 ∧
      lo = x + τ lo • d := by
    by_cases h : τ q ≤ τ p
    · refine ⟨p, ⟨⟨l₁, rfl⟩, hv₁ l₁ (hseg₂ ?_)⟩, hl₁τ, hp⟩
      exact mem_segment_of_param hq hq' hp h (hl₁τ.trans hm₂τ)
    · push Not at h
      refine ⟨q, ⟨hv₂ m₁ (hseg₁ ?_), ⟨m₁, rfl⟩⟩, hm₁τ, hq⟩
      exact mem_segment_of_param hp hp' hq h.le (hm₁τ.trans hl₂τ)
  obtain ⟨hi, hhi, hhiτ, hhi_eq⟩ : ∃ hi, hi ∈ range b₁ ∩ range b₂ ∧ 0 ≤ τ hi ∧
      hi = x + τ hi • d := by
    by_cases h : τ p' ≤ τ q'
    · refine ⟨p', ⟨⟨l₂, rfl⟩, hv₁ l₂ (hseg₂ ?_)⟩, hl₂τ, hp'⟩
      exact mem_segment_of_param hq hq' hp' (hm₁τ.trans hl₂τ) h
    · push Not at h
      refine ⟨q', ⟨hv₂ m₂ (hseg₁ ?_), ⟨m₂, rfl⟩⟩, hm₂τ, hq'⟩
      exact mem_segment_of_param hp hp' hq' (hl₁τ.trans hm₂τ) h.le
  have hxseg : x ∈ segment ℝ lo hi :=
    mem_segment_of_param hlo_eq hhi_eq hxl (by rw [hτx]; exact hloτ) (by rw [hτx]; exact hhiτ)
  exact segment_subset_convexHull hlo hhi hxseg

end

end BenBelgacemBennequin
