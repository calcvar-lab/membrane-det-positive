import BenBelgacemBennequin.RefinementConformity
import BenBelgacemBennequin.ArticleConformingMesh

/-!
# Conforming refinement of an article mesh

Every triangle of a conforming article mesh is cut into `N²` lattice triangles.
The result is again a conforming article mesh, with the same piecewise affine
map, the same neighborhood and the same union of triangles, and with mesh size
`O(1/N)`.
-/

namespace BenBelgacemBennequin

open Set Finset Homogenization

noncomputable section

namespace ArticleConformingMesh

variable {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)

theorem exists_cell_enum (i : Fin n) :
    ∃ v : Fin 3 → Fin m, (↑(M.cells i) : Set (Fin m)) = range v := by
  obtain ⟨a, b, c, -, -, -, h⟩ := Finset.card_eq_three.mp (M.cells_card i)
  refine ⟨![a, b, c], ?_⟩
  rw [h]
  ext z
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨l, rfl⟩
    fin_cases l <;> simp

/-- An enumeration of the vertex labels of a cell. -/
def cellEnum (i : Fin n) : Fin 3 → Fin m := (M.exists_cell_enum i).choose

theorem cells_eq_range (i : Fin n) : (↑(M.cells i) : Set (Fin m)) = range (M.cellEnum i) :=
  (M.exists_cell_enum i).choose_spec

/-- The vertices of a cell. -/
def cellPts (i : Fin n) : Fin 3 → E2 := M.position ∘ M.cellEnum i

theorem position_image_cells (i : Fin n) :
    M.position '' (↑(M.cells i) : Set (Fin m)) = range (M.cellPts i) := by
  rw [M.cells_eq_range, cellPts, range_comp]

theorem triangle_eq_hull_pts (i : Fin n) :
    M.triangle i = convexHull ℝ (range (M.cellPts i)) := by
  rw [M.triangle_eq_hull, M.position_image_cells]

theorem interior_triangle_nonempty (i : Fin n) : (interior (M.triangle i)).Nonempty := by
  obtain ⟨z, r, hr, hball⟩ := M.triangle_contains_ball i
  exact ⟨z, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr)⟩

/-- The barycentric basis of a cell. -/
def cellBasis (i : Fin n) : AffineBasis (Fin 3) ℝ E2 :=
  basisOfInterior (M.cellPts i) (by rw [← M.triangle_eq_hull_pts]; exact M.interior_triangle_nonempty i)

theorem range_cellBasis (i : Fin n) : range (M.cellBasis i) = range (M.cellPts i) := by
  simp [cellBasis]

theorem hull_cellBasis (i : Fin n) : convexHull ℝ (range (M.cellBasis i)) = M.triangle i := by
  rw [M.range_cellBasis, M.triangle_eq_hull_pts]

theorem isClosed_triangle (i : Fin n) : IsClosed (M.triangle i) := by
  rw [M.triangle_eq_hull_pts]
  exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range _)).isClosed

theorem convex_triangle (i : Fin n) : Convex ℝ (M.triangle i) := by
  rw [M.triangle_eq_hull_pts]; exact convex_convexHull ℝ _

theorem interiors_disjoint {i j : Fin n} (hij : i ≠ j) :
    Disjoint (interior (M.triangle i)) (interior (M.triangle j)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  rcases M.conforming i j hij with h | ⟨v, -, -, h⟩ | ⟨v, w, -, -, -, -, -, h⟩
  · rw [h, interior_empty]
  · rw [h, ← segment_same ℝ (M.position v)]; exact interior_segment_eq_empty _ _
  · rw [h]; exact interior_segment_eq_empty _ _

end ArticleConformingMesh

/-! ### Small triangles -/

/-- Descriptors of the small triangles of level `N`: up triangles and down triangles. -/
abbrev SmallIdx (N : ℕ) :=
  {k : Fin 3 → Fin N // ∑ j, (k j : ℕ) + 1 = N} ⊕ {k : Fin 3 → Fin N // ∑ j, (k j : ℕ) + 2 = N}

/-- The base point of a small triangle. -/
def SmallIdx.base {N : ℕ} : SmallIdx N → Fin 3 → ℕ
  | .inl k => fun j => (k.1 j : ℕ)
  | .inr k => fun j => (k.1 j : ℕ)

/-- The vertex numerators of a small triangle. -/
def SmallIdx.verts {N : ℕ} : SmallIdx N → Fin 3 → Fin 3 → ℕ
  | .inl k => upVert fun j => (k.1 j : ℕ)
  | .inr k => downVert fun j => (k.1 j : ℕ)

theorem SmallIdx.sum_verts {N : ℕ} (s : SmallIdx N) (l : Fin 3) : ∑ j, s.verts l j = N := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp only [verts]; rw [sum_upVert, hk]
  · simp only [verts]; rw [sum_downVert, hk]

theorem SmallIdx.verts_bounds {N : ℕ} (s : SmallIdx N) (l j : Fin 3) :
    s.base j ≤ s.verts l j ∧ s.verts l j ≤ s.base j + 1 := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact upVert_bounds _ l j
  · exact downVert_bounds _ l j

variable {N : ℕ}

/-- The vertices of a small triangle of an affine basis. -/
def smallPts (b : AffineBasis (Fin 3) ℝ E2) (N : ℕ) (s : SmallIdx N) : Fin 3 → E2 :=
  fun l => latticePoint b N (s.verts l)

theorem interior_small_nonempty (hN : 0 < N) (b : AffineBasis (Fin 3) ℝ E2) (s : SmallIdx N) :
    (interior (convexHull ℝ (range (smallPts b N s)))).Nonempty := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact interior_up_nonempty hN hk
  · exact interior_down_nonempty hN hk

theorem small_slab (hN : 0 < N) (b : AffineBasis (Fin 3) ℝ E2) (s : SmallIdx N) :
    ∀ x ∈ convexHull ℝ (range (smallPts b N s)), ∀ j,
      (s.base j : ℝ) ≤ N * b.coord j x ∧ N * b.coord j x ≤ s.base j + 1 :=
  slab_of_vertices hN s.verts s.sum_verts s.verts_bounds

theorem small_subset (hN : 0 < N) (b : AffineBasis (Fin 3) ℝ E2) (s : SmallIdx N) :
    convexHull ℝ (range (smallPts b N s)) ⊆ convexHull ℝ (range b) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨l, rfl⟩
  rw [b.convexHull_eq_nonneg_coord]
  intro j
  rw [smallPts, coord_latticePoint hN (s.sum_verts l)]
  positivity

/-- A lattice point lying in a small triangle is one of its vertices. -/
theorem mem_range_small_of_lattice (hN : 0 < N) (b : AffineBasis (Fin 3) ℝ E2)
    (s : SmallIdx N) {mm : Fin 3 → ℕ} (hm : ∑ j, mm j = N)
    (hmem : latticePoint b N mm ∈ convexHull ℝ (range (smallPts b N s))) :
    latticePoint b N mm ∈ range (smallPts b N s) := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨l, rfl⟩ := eq_upVert_of_mem hN hk hm hmem
    exact ⟨l, rfl⟩
  · obtain ⟨l, rfl⟩ := eq_downVert_of_mem hN hk hm hmem
    exact ⟨l, rfl⟩

/-- The small triangles cover the triangle. -/
theorem exists_small_mem (hN : 0 < N) (b : AffineBasis (Fin 3) ℝ E2) {x : E2}
    (hx : x ∈ convexHull ℝ (range b)) :
    ∃ s : SmallIdx N, x ∈ convexHull ℝ (range (smallPts b N s)) := by
  have hbound : ∀ (k : Fin 3 → ℕ) (c : ℕ), ∑ j, k j + c = N → 1 ≤ c → ∀ j, k j < N := by
    intro k c hk hc j
    have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  rcases exists_small_of_mem hN hx with ⟨k, hk, hxk⟩ | ⟨k, hk, hxk⟩
  · exact ⟨.inl ⟨fun j => ⟨k j, hbound k 1 hk le_rfl j⟩, hk⟩, hxk⟩
  · exact ⟨.inr ⟨fun j => ⟨k j, hbound k 2 hk (by norm_num) j⟩, hk⟩, hxk⟩

/-- Two distinct small triangles of the same triangle are separated. -/
theorem small_separated (hN : 0 < N) (b : AffineBasis (Fin 3) ℝ E2) {s s' : SmallIdx N}
    (hss : s ≠ s') :
    ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ), f.linear ≠ 0 ∧
      (∀ x ∈ convexHull ℝ (range (smallPts b N s)), f x ≤ c) ∧
      (∀ x ∈ convexHull ℝ (range (smallPts b N s')), c ≤ f x) := by
  -- an index where the base of one is at least one more than the other
  have key : ∀ (t t' : SmallIdx N) (j : Fin 3), t.base j + 1 ≤ t'.base j →
      ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ), f.linear ≠ 0 ∧
        (∀ x ∈ convexHull ℝ (range (smallPts b N t)), f x ≤ c) ∧
        (∀ x ∈ convexHull ℝ (range (smallPts b N t')), c ≤ f x) := by
    intro t t' j hj
    obtain ⟨h1, h2⟩ := separated_of_slabs hN (small_slab hN b t) (small_slab hN b t') hj
    exact ⟨b.coord j, _, coord_linear_ne_zero j, h1, h2⟩
  have flip : ∀ (t t' : SmallIdx N) (j : Fin 3), t'.base j + 1 ≤ t.base j →
      ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ), f.linear ≠ 0 ∧
        (∀ x ∈ convexHull ℝ (range (smallPts b N t)), f x ≤ c) ∧
        (∀ x ∈ convexHull ℝ (range (smallPts b N t')), c ≤ f x) := by
    intro t t' j hj
    obtain ⟨f, c, hf, h1, h2⟩ := key t' t j hj
    refine ⟨-f, -c, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · intro h; apply hf
      have : (-f).linear = -f.linear := rfl
      rw [this, neg_eq_zero] at h; exact h
    · have := h2 x hx; simp only [AffineMap.coe_neg, Pi.neg_apply]; linarith
    · have := h1 x hx; simp only [AffineMap.coe_neg, Pi.neg_apply]; linarith
  -- distinct bases with equal sums differ upward somewhere
  have hup : ∀ (k k' : Fin 3 → Fin N), k ≠ k' →
      (∑ j, (k j : ℕ)) = ∑ j, (k' j : ℕ) → ∃ j, (k j : ℕ) + 1 ≤ k' j := by
    intro k k' hne hsum
    by_contra h
    push Not at h
    apply hne
    funext j
    apply Fin.ext
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    fin_cases j <;> simp <;> omega
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases s' with ⟨k', hk'⟩ | ⟨k', hk'⟩
  · have hne : k ≠ k' := fun h => hss (by subst h; rfl)
    obtain ⟨j, hj⟩ := hup k k' hne (by omega)
    exact key _ _ j hj
  · -- up versus down: the down one is lower somewhere
    obtain ⟨j, hj⟩ : ∃ j, (k' j : ℕ) + 1 ≤ k j := by
      by_contra h
      push Not at h
      rw [Fin.sum_univ_three] at hk hk'
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      omega
    exact flip _ _ j hj
  · obtain ⟨j, hj⟩ : ∃ j, (k j : ℕ) + 1 ≤ k' j := by
      by_contra h
      push Not at h
      rw [Fin.sum_univ_three] at hk hk'
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      omega
    exact key _ _ j hj
  · have hne : k ≠ k' := fun h => hss (by subst h; rfl)
    obtain ⟨j, hj⟩ := hup k k' hne (by omega)
    exact key _ _ j hj

/-! ### The refined mesh -/

/-- Labels of refined triangles. -/
abbrev RIdx (n N : ℕ) := Σ _ : Fin n, SmallIdx N

namespace ArticleConformingMesh

variable {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) {N : ℕ}

/-- Vertices of a refined triangle. -/
def rpts (N : ℕ) (r : RIdx n N) : Fin 3 → E2 := smallPts (M.cellBasis r.1) N r.2

/-- A refined triangle. -/
def rtri (N : ℕ) (r : RIdx n N) : Set E2 := convexHull ℝ (range (M.rpts N r))

theorem rtri_subset (hN : 0 < N) (r : RIdx n N) : M.rtri N r ⊆ M.triangle r.1 := by
  rw [← M.hull_cellBasis]; exact small_subset hN _ _

theorem interior_rtri (hN : 0 < N) (r : RIdx n N) : (interior (M.rtri N r)).Nonempty :=
  interior_small_nonempty hN _ _

/-- The barycentric basis of a refined triangle. -/
def rbasis (hN : 0 < N) (r : RIdx n N) : AffineBasis (Fin 3) ℝ E2 :=
  basisOfInterior (M.rpts N r) (M.interior_rtri hN r)

theorem rpts_injective (hN : 0 < N) (r : RIdx n N) : Function.Injective (M.rpts N r) :=
  (M.rbasis hN r).ind.injective

theorem rsep (hN : 0 < N) {r r' : RIdx n N} (h : r ≠ r') :
    ∃ (f : E2 →ᵃ[ℝ] ℝ) (c : ℝ), f.linear ≠ 0 ∧ (∀ x ∈ M.rtri N r, f x ≤ c) ∧
      ∀ x ∈ M.rtri N r', c ≤ f x := by
  obtain ⟨i, s⟩ := r
  obtain ⟨i', s'⟩ := r'
  by_cases hi : i = i'
  · subst hi
    have hs : s ≠ s' := fun hs => h (by rw [hs])
    exact small_separated hN _ hs
  · obtain ⟨f, c, hf, h1, h2⟩ := exists_separation_of_disjoint_interiors
      (M.convex_triangle i) (M.convex_triangle i') (M.isClosed_triangle i)
      (M.isClosed_triangle i') (M.interior_triangle_nonempty i)
      (M.interior_triangle_nonempty i') (M.interiors_disjoint hi)
    exact ⟨f, c, hf, fun x hx => h1 x (M.rtri_subset hN ⟨i, s⟩ hx),
      fun x hx => h2 x (M.rtri_subset hN ⟨i', s'⟩ hx)⟩

theorem rvert (hN : 0 < N) (r r' : RIdx n N) (l : Fin 3) (hl : M.rpts N r l ∈ M.rtri N r') :
    M.rpts N r l ∈ range (M.rpts N r') := by
  obtain ⟨i, s⟩ := r
  obtain ⟨i', s'⟩ := r'
  by_cases hi : i = i'
  · subst hi
    exact mem_range_small_of_lattice hN _ s' (s.sum_verts l) hl
  · have hT : M.rpts N ⟨i, s⟩ l ∈ M.triangle i ∩ M.triangle i' :=
      ⟨M.rtri_subset hN ⟨i, s⟩ (subset_convexHull ℝ _ ⟨l, rfl⟩), M.rtri_subset hN ⟨i', s'⟩ hl⟩
    have hhull := M.intersection_subset_common_label_hull hi hT
    have hS : M.position '' (↑(M.cells i) ∩ ↑(M.cells i')) ⊆
        range (M.cellBasis i) ∩ range (M.cellBasis i') := by
      rintro _ ⟨v, ⟨hvi, hvi'⟩, rfl⟩
      rw [M.range_cellBasis, M.range_cellBasis, ← M.position_image_cells,
        ← M.position_image_cells]
      exact ⟨⟨v, hvi, rfl⟩, ⟨v, hvi', rfl⟩⟩
    obtain ⟨m', hm', heq⟩ := exists_lattice_of_common_face hN hS (s.sum_verts l) hhull
    change latticePoint (M.cellBasis i) N (s.verts l) ∈ range (smallPts (M.cellBasis i') N s')
    rw [heq]
    apply mem_range_small_of_lattice hN _ s' hm'
    rw [← heq]; exact hl

theorem rinter (hN : 0 < N) {r r' : RIdx n N} (h : r ≠ r') :
    M.rtri N r ∩ M.rtri N r' ⊆ convexHull ℝ (range (M.rpts N r) ∩ range (M.rpts N r')) := by
  obtain ⟨f, c, hf, h1, h2⟩ := M.rsep hN h
  exact inter_subset_convexHull_common (M.rbasis hN r) (M.rbasis hN r') f hf c h1 h2
    (fun l hl => M.rvert hN r r' l hl) (fun l hl => M.rvert hN r' r l hl)

open Classical in
/-- All vertices of the refined mesh. -/
def vset (N : ℕ) : Finset E2 := Finset.univ.biUnion fun r : RIdx n N => Finset.univ.image (M.rpts N r)

theorem mem_vset (r : RIdx n N) (l : Fin 3) : M.rpts N r l ∈ M.vset N := by
  classical
  simp only [vset, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨r, l, rfl⟩

/-- Positions of the refined vertex labels. -/
def rpos (N : ℕ) (l : Fin (M.vset N).card) : E2 := ((M.vset N).equivFin.symm l : E2)

theorem rpos_injective : Function.Injective (M.rpos N) := by
  intro a b h
  exact (M.vset N).equivFin.symm.injective (Subtype.ext h)

theorem rpos_equivFin (p : E2) (hp : p ∈ M.vset N) :
    M.rpos N ((M.vset N).equivFin ⟨p, hp⟩) = p := by
  simp [rpos]

open Classical in
/-- Vertex labels of a refined triangle. -/
def rcells (N : ℕ) (r : RIdx n N) : Finset (Fin (M.vset N).card) :=
  Finset.univ.filter fun l => M.rpos N l ∈ range (M.rpts N r)

theorem rpos_image (r : RIdx n N) :
    M.rpos N '' (↑(M.rcells N r) : Set _) = range (M.rpts N r) := by
  classical
  ext p
  constructor
  · rintro ⟨l, hl, rfl⟩
    simpa [rcells] using hl
  · rintro ⟨l, rfl⟩
    refine ⟨(M.vset N).equivFin ⟨M.rpts N r l, M.mem_vset r l⟩, ?_, M.rpos_equivFin _ _⟩
    simp only [rcells, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    rw [M.rpos_equivFin]; exact ⟨l, rfl⟩

theorem rcells_card (hN : 0 < N) (r : RIdx n N) : (M.rcells N r).card = 3 := by
  classical
  have himg : (M.rcells N r).image (M.rpos N) = Finset.univ.image (M.rpts N r) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, M.rpos_image, Finset.coe_image, Finset.coe_univ, image_univ]
  rw [← Finset.card_image_of_injective _ M.rpos_injective, himg,
    Finset.card_image_of_injective _ (M.rpts_injective hN r), Finset.card_univ, Fintype.card_fin]

theorem rconform (hN : 0 < N) {r r' : RIdx n N} (h : r ≠ r') :
    M.rtri N r ∩ M.rtri N r' = ∅ ∨
    (∃ v, v ∈ M.rcells N r ∧ v ∈ M.rcells N r' ∧ M.rtri N r ∩ M.rtri N r' = {M.rpos N v}) ∨
    (∃ v w, v ≠ w ∧ v ∈ M.rcells N r ∧ w ∈ M.rcells N r ∧
      v ∈ M.rcells N r' ∧ w ∈ M.rcells N r' ∧
      M.rtri N r ∩ M.rtri N r' = segment ℝ (M.rpos N v) (M.rpos N w)) := by
  classical
  set Cf : Finset E2 := Finset.univ.image (M.rpts N r) ∩ Finset.univ.image (M.rpts N r')
  have hCf : (↑Cf : Set E2) = range (M.rpts N r) ∩ range (M.rpts N r') := by
    simp [Cf, Finset.coe_inter, Finset.coe_image]
  have heq : M.rtri N r ∩ M.rtri N r' = convexHull ℝ (↑Cf : Set E2) := by
    apply subset_antisymm
    · rw [hCf]; exact M.rinter hN h
    · apply convexHull_min _ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
      rw [hCf]
      exact fun p hp => ⟨subset_convexHull ℝ _ hp.1, subset_convexHull ℝ _ hp.2⟩
  have hcard : Cf.card ≤ 2 := by
    by_contra hc
    push Not at hc
    have h3 : Cf = Finset.univ.image (M.rpts N r) := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      rw [Finset.card_image_of_injective _ (M.rpts_injective hN r)]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact hc
    have hsub : M.rtri N r ⊆ M.rtri N r' := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro p hp
      have : p ∈ (↑Cf : Set E2) := by
        rw [h3, Finset.coe_image, Finset.coe_univ, image_univ]; exact hp
      rw [hCf] at this
      exact subset_convexHull ℝ _ this.2
    obtain ⟨f, c, hf, h1, h2⟩ := M.rsep hN h
    exact not_const_of_interior hf (M.interior_rtri hN r)
      (fun x hx => le_antisymm (h1 x hx) (h2 x (hsub hx)))
  have hlab : ∀ p ∈ Cf, ∃ v, v ∈ M.rcells N r ∧ v ∈ M.rcells N r' ∧ M.rpos N v = p := by
    intro p hp
    have hp' : p ∈ range (M.rpts N r) ∩ range (M.rpts N r') := by rw [← hCf]; exact hp
    obtain ⟨l, rfl⟩ := hp'.1
    refine ⟨(M.vset N).equivFin ⟨M.rpts N r l, M.mem_vset r l⟩, ?_, ?_, M.rpos_equivFin _ _⟩
    · simp only [rcells, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [M.rpos_equivFin]; exact ⟨l, rfl⟩
    · simp only [rcells, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [M.rpos_equivFin]; exact hp'.2
  rcases (show Cf.card = 0 ∨ Cf.card = 1 ∨ Cf.card = 2 by omega) with h0 | h1 | h2
  · left
    rw [heq, Finset.card_eq_zero.mp h0, Finset.coe_empty, convexHull_empty]
  · right; left
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    obtain ⟨v, hv, hv', hvp⟩ := hlab p (by rw [hp]; exact Finset.mem_singleton_self p)
    refine ⟨v, hv, hv', ?_⟩
    rw [heq, hp, Finset.coe_singleton, convexHull_singleton, hvp]
  · right; right
    obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp h2
    obtain ⟨v, hv, hv', hvp⟩ := hlab p (by rw [hpq']; simp)
    obtain ⟨w, hw, hw', hwq⟩ := hlab q (by rw [hpq']; simp)
    refine ⟨v, w, fun hvw => hpq (by rw [← hvp, ← hwq, hvw]), hv, hw, hv', hw', ?_⟩
    rw [heq, hpq', Finset.coe_insert, Finset.coe_singleton, convexHull_pair, hvp, hwq]

theorem union_rtri (hN : 0 < N) : (⋃ r : RIdx n N, M.rtri N r) = ⋃ i, M.triangle i := by
  apply subset_antisymm
  · exact iUnion_subset fun r => (M.rtri_subset hN r).trans (subset_iUnion _ r.1)
  · refine iUnion_subset fun i x hx => ?_
    rw [← M.hull_cellBasis] at hx
    obtain ⟨s, hs⟩ := exists_small_mem hN (M.cellBasis i) hx
    exact mem_iUnion.mpr ⟨⟨i, s⟩, hs⟩

/-- The refined article mesh. -/
def refine (N : ℕ) (hN : 0 < N) :
    ArticleConformingMesh (Fintype.card (RIdx n N)) (M.vset N).card Ω where
  position := M.rpos N
  position_injective := M.rpos_injective
  cells := fun i' => M.rcells N ((Fintype.equivFin (RIdx n N)).symm i')
  cells_card := fun i' => M.rcells_card hN _
  triangle := fun i' => M.rtri N ((Fintype.equivFin (RIdx n N)).symm i')
  triangle_eq_hull := fun i' => by rw [M.rpos_image]; rfl
  triangle_contains_ball := fun i' => by
    obtain ⟨z, hz⟩ := M.interior_rtri hN ((Fintype.equivFin (RIdx n N)).symm i')
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    exact ⟨z, ε, hε, hball.trans interior_subset⟩
  conforming := fun i' j' hij => M.rconform hN
    (fun h => hij ((Fintype.equivFin (RIdx n N)).symm.injective h))
  φ := M.φ
  φ_cont := M.φ_cont
  linearPart := fun i' => M.linearPart ((Fintype.equivFin (RIdx n N)).symm i').1
  offset := fun i' => M.offset ((Fintype.equivFin (RIdx n N)).symm i').1
  affine_on_cell := fun i' x hx => M.affine_on_cell _ x (M.rtri_subset hN _ hx)
  neighborhood := M.neighborhood
  neighborhood_open := M.neighborhood_open
  closure_in_neighborhood := M.closure_in_neighborhood
  neighborhood_covered := by
    refine M.neighborhood_covered.trans ?_
    rw [← M.union_rtri hN]
    refine iUnion_subset fun r x hx => ?_
    refine mem_iUnion.mpr ⟨Fintype.equivFin (RIdx n N) r, ?_⟩
    show x ∈ M.rtri N _
    rw [Equiv.symm_apply_apply]; exact hx

/-- **Conforming refinement with mesh size `O(1/N)`.** -/
theorem exists_refinement :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 0 < N →
      ∃ (n' m' : ℕ) (M' : ArticleConformingMesh n' m' Ω),
        M'.φ = M.φ ∧ M'.neighborhood = M.neighborhood ∧
        (⋃ i, M'.triangle i) = (⋃ i, M.triangle i) ∧
        (∀ i', ∃ i, M'.triangle i' ⊆ M.triangle i ∧ M'.linearPart i' = M.linearPart i ∧
          M'.offset i' = M.offset i) ∧
        ∀ i' x y, x ∈ M'.triangle i' → y ∈ M'.triangle i' → dist x y ≤ D / N := by
  set D := ∑ i, ∑ j, ‖M.cellBasis i j - M.cellBasis i 0‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨D, hD, fun N hN => ⟨_, _, M.refine N hN, rfl, rfl, ?_, ?_, ?_⟩⟩
  · rw [← M.union_rtri hN]
    apply subset_antisymm
    · exact iUnion_subset fun i' => subset_iUnion (M.rtri N) _
    · refine iUnion_subset fun r x hx => ?_
      refine mem_iUnion.mpr ⟨Fintype.equivFin (RIdx n N) r, ?_⟩
      show x ∈ M.rtri N _
      rw [Equiv.symm_apply_apply]; exact hx
  · intro i'
    exact ⟨_, M.rtri_subset hN _, rfl, rfl⟩
  · intro i' x y hx hy
    set r := (Fintype.equivFin (RIdx n N)).symm i'
    have h1 := dist_le_of_slab hN (small_slab hN (M.cellBasis r.1) r.2 x hx)
      (small_slab hN (M.cellBasis r.1) r.2 y hy)
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
    exact Finset.single_le_sum (f := fun i => ∑ j, ‖M.cellBasis i j - M.cellBasis i 0‖)
      (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ r.1)

end ArticleConformingMesh

end

end BenBelgacemBennequin
