import BenBelgacemBennequin.LatticeSubdivision

/-!
# Tools for the conformity of refined meshes

* a segment of the plane has empty interior;
* two triangles with disjoint interiors are separated by a line;
* a separating affine function cannot be constant on a triangle;
* a lattice point of one triangle lying on a common face of a second triangle
  is a lattice point of the second.
-/

namespace BenBelgacemBennequin

open Set Finset

noncomputable section

theorem interior_segment_eq_empty (a c : E2) : interior (segment ℝ a c) = ∅ := by
  by_contra h
  have hne : (interior (segment ℝ a c)).Nonempty := Set.nonempty_iff_ne_empty.mpr h
  have hspan := ((convex_segment a c).interior_nonempty_iff_affineSpan_eq_top).mp hne
  have hsub : affineSpan ℝ (segment ℝ a c) ≤ affineSpan ℝ ({a, c} : Set E2) := by
    apply affineSpan_le.mpr
    exact (segment_subset_convexHull (mem_insert a {c}) (mem_insert_of_mem a rfl)).trans
      (convexHull_subset_affineSpan _)
  rw [hspan, top_le_iff] at hsub
  have hcol : Collinear ℝ ({a, c} : Set E2) := collinear_pair ℝ a c
  have := (collinear_iff_finrank_le_one (k := ℝ)).mp hcol
  rw [← direction_affineSpan, hsub, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at this
  norm_num at this

/-- Triangles with disjoint interiors and nonempty interiors are separated by
an affine function with nonzero linear part. -/
theorem exists_separation_of_disjoint_interiors {A B : Set E2} (hAc : Convex ℝ A)
    (hBc : Convex ℝ B) (hAcl : IsClosed A) (hBcl : IsClosed B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty)
    (hdisj : Disjoint (interior A) (interior B)) :
    ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ), f.linear ≠ 0 ∧ (∀ x ∈ A, f x ≤ c) ∧ ∀ x ∈ B, c ≤ f x := by
  obtain ⟨g, u, hgA, hgB⟩ := geometric_hahn_banach_open_open hAc.interior isOpen_interior
    hBc.interior isOpen_interior hdisj
  refine ⟨g.toLinearMap.toAffineMap, u, ?_, ?_, ?_⟩
  · intro h0
    have h0' : ∀ x, g x = 0 := fun x => by
      have := congrArg (fun L : E2 →ₗ[ℝ] ℝ => L x) h0
      simpa using this
    obtain ⟨a, ha⟩ := hAi
    obtain ⟨b', hb'⟩ := hBi
    have h1 := hgA a ha
    have h2 := hgB b' hb'
    rw [h0'] at h1 h2
    linarith
  · intro x hx
    have hcl : x ∈ closure (interior A) := by
      rw [hAc.closure_interior_eq_closure_of_nonempty_interior hAi, hAcl.closure_eq]; exact hx
    have hclosed : IsClosed {y : E2 | g y ≤ u} := isClosed_le g.continuous continuous_const
    exact closure_minimal (fun y hy => (hgA y hy).le) hclosed hcl
  · intro x hx
    have hcl : x ∈ closure (interior B) := by
      rw [hBc.closure_interior_eq_closure_of_nonempty_interior hBi, hBcl.closure_eq]; exact hx
    have hclosed : IsClosed {y : E2 | u ≤ g y} := isClosed_le continuous_const g.continuous
    exact closure_minimal (fun y hy => (hgB y hy).le) hclosed hcl

/-- A separating function with nonzero linear part is not constant on a set
with nonempty interior. -/
theorem not_const_of_interior {f : E2 →ᵃ[ℝ] ℝ} (hf : f.linear ≠ 0) {A : Set E2}
    (hA : (interior A).Nonempty) {c : ℝ} (hc : ∀ x ∈ A, f x = c) : False := by
  obtain ⟨z, hz⟩ := hA
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  apply hf
  ext v
  simp only [LinearMap.zero_apply]
  set t := ε / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hε (by positivity)
  have hmem : z + t • v ∈ A := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have : t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [norm_nonneg v]
    have h2 : t * (‖v‖ + 1) = ε / 2 := by simp only [t]; field_simp
    linarith
  have hzA : z ∈ A := interior_subset hz
  have h1 : f (z + t • v) - f z = t * f.linear v := by
    rw [show z + t • v = (t • v) +ᵥ z from (vadd_eq_add _ _).symm.trans (add_comm _ _).symm,
      f.map_vadd, vadd_eq_add, add_sub_cancel_right, f.linear.map_smul, smul_eq_mul]
  rw [hc _ hmem, hc _ hzA, sub_self] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left ht.ne'

/-- A barycentric coordinate vanishes on the hull of the other vertices. -/
theorem coord_eq_zero_of_mem_hull {b : AffineBasis (Fin 3) ℝ E2} {S : Set E2} {j : Fin 3}
    (hS : S ⊆ range b) (hj : b j ∉ S) {x : E2} (hx : x ∈ convexHull ℝ S) :
    b.coord j x = 0 := by
  have hsub : S ⊆ {y : E2 | b.coord j y = 0} := by
    intro y hy
    obtain ⟨l, rfl⟩ := hS hy
    have hl : l ≠ j := fun h => hj (h ▸ hy)
    exact b.coord_apply_ne hl.symm
  have hconv : Convex ℝ {y : E2 | b.coord j y = 0} := by
    intro y hy z hz a c ha hc hac
    simp only [mem_ofPred_eq] at hy hz ⊢
    rw [Convex.combo_affine_apply hac, hy, hz]; simp
  exact convexHull_min hsub hconv hx

/-- **Lattice transfer.** A lattice point of `b` lying in the hull of vertices
shared with `b'` is a lattice point of `b'`. -/
theorem exists_lattice_of_common_face {N : ℕ} (hN : 0 < N)
    {b b' : AffineBasis (Fin 3) ℝ E2} {S : Set E2} (hS : S ⊆ range b ∩ range b')
    {m : Fin 3 → ℕ} (hm : ∑ j, m j = N) (hx : latticePoint b N m ∈ convexHull ℝ S) :
    ∃ m' : Fin 3 → ℕ, ∑ j, m' j = N ∧ latticePoint b N m = latticePoint b' N m' := by
  classical
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set P := latticePoint b N m
  -- weights vanish off the common face
  have hzero : ∀ j, b j ∉ range b' → m j = 0 := by
    intro j hj
    have hjS : b j ∉ S := fun h => hj (hS h).2
    have h0 := coord_eq_zero_of_mem_hull (fun y hy => (hS hy).1) hjS hx
    rw [coord_latticePoint hN hm] at h0
    have : (m j : ℝ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h hN'
    exact_mod_cast this
  -- coordinates with respect to `b'` are multiples of `1 / N`
  have hcoord : ∀ j', (N : ℝ) * b'.coord j' P =
      ∑ j, (m j : ℝ) * (if b j ∈ range b' ∧ b' j' = b j then 1 else 0) := by
    intro j'
    have hw : ∑ j, (m j : ℝ) / N = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hm, div_self hN']
    have hP : P = ∑ j, ((m j : ℝ) / N) • b j := rfl
    rw [hP, coord_linear_combination _ hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : b j ∈ range b'
    · obtain ⟨l, hl⟩ := hj
      rw [← hl]
      by_cases hlj : j' = l
      · subst hlj; simp [b'.coord_apply_eq]; field_simp
      · rw [b'.coord_apply_ne hlj]
        have : ¬ (b' j' = b' l) := fun h => hlj (b'.ind.injective h)
        simp [this]
    · rw [hzero j hj]; simp
  set m' : Fin 3 → ℕ := fun j' => ∑ j, if b j ∈ range b' ∧ b' j' = b j then m j else 0
  have hm'R : ∀ j', (m' j' : ℝ) = N * b'.coord j' P := by
    intro j'
    rw [hcoord j']
    simp only [m', Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hm' : ∑ j', m' j' = N := by
    have : (∑ j', (m' j' : ℝ)) = N := by
      simp only [hm'R, ← Finset.mul_sum, b'.sum_coord_apply_eq_one, mul_one]
    exact_mod_cast this
  refine ⟨m', hm', ?_⟩
  apply b'.ext_elem
  intro j'
  rw [coord_latticePoint hN hm', hm'R j', mul_div_cancel_left₀ _ hN']

end

end BenBelgacemBennequin
