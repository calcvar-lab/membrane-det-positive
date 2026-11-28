import BenBelgacemBennequin.MeshPWAffineBridge

/-! The geometric input mesh of the article, before refinement and before
open injectivity patches have been attached to its cells. -/
namespace BenBelgacemBennequin

open Set Homogenization

/-- A finite, nondegenerate conforming triangulation carrying a continuous
piecewise affine map on a neighborhood of the domain closure. Conformity is
expressed by complete common faces: distinct closed triangles meet in the
empty set, one common labeled vertex, or one full common labeled edge. -/
structure ArticleConformingMesh (n m : ℕ) (Ω : Set (Sp 2)) where
  position : Fin m → E2
  position_injective : Function.Injective position
  cells : Fin n → Finset (Fin m)
  cells_card : ∀ i, (cells i).card = 3
  triangle : Fin n → Set E2
  triangle_eq_hull : ∀ i,
    triangle i = convexHull ℝ (position '' (↑(cells i) : Set (Fin m)))
  triangle_contains_ball : ∀ i, ∃ z r, 0 < r ∧ Metric.ball z r ⊆ triangle i
  conforming : ∀ i j, i ≠ j →
    triangle i ∩ triangle j = ∅ ∨
    (∃ v, v ∈ cells i ∧ v ∈ cells j ∧
      triangle i ∩ triangle j = {position v}) ∨
    (∃ v w, v ≠ w ∧ v ∈ cells i ∧ w ∈ cells i ∧
      v ∈ cells j ∧ w ∈ cells j ∧
      triangle i ∩ triangle j = segment ℝ (position v) (position w))
  φ : E2 → E3
  φ_cont : Continuous φ
  linearPart : Fin n → E2 →L[ℝ] E3
  offset : Fin n → E3
  affine_on_cell : ∀ i x, x ∈ triangle i → φ x = linearPart i x + offset i
  neighborhood : Set E2
  neighborhood_open : IsOpen neighborhood
  closure_in_neighborhood : toSp2.symm '' closure Ω ⊆ neighborhood
  neighborhood_covered : neighborhood ⊆ ⋃ i, triangle i

/-- The mesh triangles cover an open neighborhood of the Euclidean image of
the domain closure, so every point of that closure is interior to their union. -/
theorem ArticleConformingMesh.closure_interior_union
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) :
    toSp2.symm '' closure Ω ⊆ interior (⋃ i, M.triangle i) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  apply interior_maximal M.neighborhood_covered M.neighborhood_open
  exact M.closure_in_neighborhood ⟨y, hy, rfl⟩

/-- Face-by-face conformity implies the convex-hull formulation used by
`MeshConformity`: an intersection lies in the hull of the common vertex
positions. -/
theorem ArticleConformingMesh.intersection_subset_common_label_hull
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    {i j : Fin n} (hij : i ≠ j) :
    M.triangle i ∩ M.triangle j ⊆
      convexHull ℝ (M.position '' (↑(M.cells i) ∩ ↑(M.cells j))) := by
  rcases M.conforming i j hij with hempty | ⟨v, hvi, hvj, hinter⟩ |
      ⟨v, w, hvw, hvi, hwi, hvj, hwj, hinter⟩
  · rw [hempty]
    exact empty_subset _
  · rw [hinter]
    intro x hx
    have hx' : x = M.position v := by simpa using hx
    rw [hx']
    exact subset_convexHull ℝ _ ⟨v, ⟨hvi, hvj⟩, rfl⟩
  · rw [hinter]
    exact segment_subset_convexHull
      (⟨v, ⟨hvi, hvj⟩, rfl⟩ : M.position v ∈
        M.position '' (↑(M.cells i) ∩ ↑(M.cells j)))
      (⟨w, ⟨hwi, hwj⟩, rfl⟩ : M.position w ∈
        M.position '' (↑(M.cells i) ∩ ↑(M.cells j)))

/-- Open injectivity patches attached to the cells of an article mesh. Such
patches are supplied by the adapted refinement stage. -/
structure ArticleInjectivityPatches {n m : ℕ} {Ω : Set (Sp 2)}
    (M : ArticleConformingMesh n m Ω) where
  patch : Fin n → Set E2
  patch_open : ∀ i, IsOpen (patch i)
  triangle_subset : ∀ i, M.triangle i ⊆ patch i
  locally_injective : ∀ i, InjOn M.φ (patch i)

/-- The article mesh together with its refined-cell injectivity patches
defines the affine finite mesh object used by the smoothing construction. -/
noncomputable def ArticleConformingMesh.toAffineFiniteMeshMap
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (P : ArticleInjectivityPatches M) : AffineFiniteMeshMap (Fin n) := by
  classical
  have htriangleCompact (i : Fin n) : IsCompact (M.triangle i) := by
    rw [M.triangle_eq_hull i]
    have hfinite : (M.position '' (↑(M.cells i) : Set (Fin m))).Finite := by
      apply (Set.finite_range M.position).subset
      rintro x ⟨v, -, rfl⟩
      exact ⟨v, rfl⟩
    exact hfinite.isCompact_convexHull ℝ
  have hshape (i : Fin n) : IsTriangleCell (M.triangle i) := by
    obtain ⟨a, b, c, hab, hac, hbc, hcells⟩ := Finset.card_eq_three.mp (M.cells_card i)
    refine ⟨M.position a, M.position b, M.position c, ?_⟩
    rw [M.triangle_eq_hull i, hcells]
    simp [Set.image_insert_eq, Set.image_singleton]
  let mesh : FiniteTriangularMesh (Fin n) := {
    domain := ⋃ i, M.triangle i
    triangles := M.triangle
    triangle_shape := hshape
    patches := P.patch
    triangle_subset_patch := P.triangle_subset
    patch_open := P.patch_open
    cover_domain := subset_rfl
    domain_compact := isCompact_iUnion htriangleCompact }
  exact {
    mesh := mesh
    map := M.φ
    linearPart := M.linearPart
    offset := M.offset
    affine_on_cell := M.affine_on_cell
    cell_contains_ball := M.triangle_contains_ball
    locally_injective_on_patch := P.locally_injective }

/-- The article's vertex labels and triangle labels give the finite incidence
object consumed by the edge and vertex geometry modules. -/
def ArticleConformingMesh.toFiniteTriangleIncidence
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) :
    FiniteTriangleIncidence (Fin n) (Fin m) :=
  { position := M.position
    cells := M.cells
    cells_card := M.cells_card }

@[simp] theorem ArticleConformingMesh.toFiniteTriangleIncidence_position
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) :
    M.toFiniteTriangleIncidence.position = M.position := rfl

@[simp] theorem ArticleConformingMesh.toFiniteTriangleIncidence_cells
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) :
    M.toFiniteTriangleIncidence.cells = M.cells := rfl

theorem ArticleConformingMesh.triangle_eq_hull_incidence
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) (i : Fin n) :
    M.triangle i = convexHull ℝ
      (M.toFiniteTriangleIncidence.position ''
        (↑(M.toFiniteTriangleIncidence.cells i) : Set (Fin m))) := by
  exact M.triangle_eq_hull i

/-- Canonical finite labels for pairs of article triangles sharing exactly
two vertex labels. The strict index order removes duplicate labels. -/
def ArticleConformingMesh.CommonEdgePair
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) :=
  {ij : Fin n × Fin n // ij.1 < ij.2 ∧
    (M.cells ij.1 ∩ M.cells ij.2).card = 2}

/-- A common edge pair determines its two endpoint labels. -/
noncomputable def ArticleConformingMesh.commonEdgeEndpoints
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : Fin m × Fin m :=
  Classical.choose (show ∃ p : Fin m × Fin m,
      p.1 ≠ p.2 ∧ M.cells e.1.1 ∩ M.cells e.1.2 = {p.1, p.2} from by
    rcases Finset.card_eq_two.mp e.2.2 with ⟨a, b, hab, hset⟩
    exact ⟨(a, b), hab, hset⟩)

theorem ArticleConformingMesh.commonEdgeEndpoints_spec
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    let p := M.commonEdgeEndpoints e
    p.1 ≠ p.2 ∧ M.cells e.1.1 ∩ M.cells e.1.2 = {p.1, p.2} := by
  dsimp [commonEdgeEndpoints]
  exact Classical.choose_spec (show ∃ p : Fin m × Fin m,
      p.1 ≠ p.2 ∧ M.cells e.1.1 ∩ M.cells e.1.2 = {p.1, p.2} from by
    rcases Finset.card_eq_two.mp e.2.2 with ⟨a, b, hab, hset⟩
    exact ⟨(a, b), hab, hset⟩)

theorem ArticleConformingMesh.commonEdgeEndpoints_mem_first
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    (M.commonEdgeEndpoints e).1 ∈ M.cells e.1.1 ∧
      (M.commonEdgeEndpoints e).2 ∈ M.cells e.1.1 := by
  have hs := (M.commonEdgeEndpoints_spec e).2
  have h₁ : (M.commonEdgeEndpoints e).1 ∈ M.cells e.1.1 ∩ M.cells e.1.2 := by
    rw [hs]
    simp
  have h₂ : (M.commonEdgeEndpoints e).2 ∈ M.cells e.1.1 ∩ M.cells e.1.2 := by
    rw [hs]
    simp
  exact ⟨(Finset.mem_inter.mp h₁).1, (Finset.mem_inter.mp h₂).1⟩

theorem ArticleConformingMesh.commonEdgeEndpoints_mem_second
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    (M.commonEdgeEndpoints e).1 ∈ M.cells e.1.2 ∧
      (M.commonEdgeEndpoints e).2 ∈ M.cells e.1.2 := by
  have hs := (M.commonEdgeEndpoints_spec e).2
  have h₁ : (M.commonEdgeEndpoints e).1 ∈ M.cells e.1.1 ∩ M.cells e.1.2 := by
    rw [hs]
    simp
  have h₂ : (M.commonEdgeEndpoints e).2 ∈ M.cells e.1.1 ∩ M.cells e.1.2 := by
    rw [hs]
    simp
  exact ⟨(Finset.mem_inter.mp h₁).2, (Finset.mem_inter.mp h₂).2⟩

/-- Every pair of distinct article triangles sharing two labels has a unique
canonical edge-pair label, ordered by the triangle indices. -/
theorem ArticleConformingMesh.exists_commonEdgePair_of_ncard
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (i j : Fin n) (hij : i ≠ j)
    (hcard : Set.ncard ((↑(M.cells i) : Set (Fin m)) ∩ ↑(M.cells j)) = 2) :
    ∃ e : M.CommonEdgePair, e.1 = (i, j) ∨ e.1 = (j, i) := by
  classical
  have hcard' : (M.cells i ∩ M.cells j).card = 2 := by
    simpa only [← Finset.coe_inter, Set.ncard_coe_finset] using hcard
  by_cases horder : i < j
  · refine ⟨⟨(i, j), horder, hcard'⟩, Or.inl rfl⟩
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt horder) (Ne.symm hij)
    have hswap : (M.cells j ∩ M.cells i).card = 2 := by
      simpa [Finset.inter_comm] using hcard'
    exact ⟨⟨(j, i), hji, hswap⟩, Or.inr rfl⟩

/-- The geometric intersection of two cells with exactly two common labels is
the full edge joining those labels. This is the face-to-edge bridge needed
when enumerating the interior-edge geometry. -/
theorem ArticleConformingMesh.commonEdgePair_intersection
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) :
    M.triangle e.1.1 ∩ M.triangle e.1.2 =
      segment ℝ (M.position (M.commonEdgeEndpoints e).1)
        (M.position (M.commonEdgeEndpoints e).2) := by
  classical
  let p := M.commonEdgeEndpoints e
  have hp_spec : p.1 ≠ p.2 ∧
      M.cells e.1.1 ∩ M.cells e.1.2 = {p.1, p.2} := by
    exact M.commonEdgeEndpoints_spec e
  have hp_mem : M.position p.1 ∈ M.triangle e.1.1 ∩ M.triangle e.1.2 := by
    constructor
    · rw [M.triangle_eq_hull]
      exact subset_convexHull ℝ _ ⟨p.1, (M.commonEdgeEndpoints_mem_first e).1, rfl⟩
    · rw [M.triangle_eq_hull]
      exact subset_convexHull ℝ _ ⟨p.1, (M.commonEdgeEndpoints_mem_second e).1, rfl⟩
  have hq_mem : M.position p.2 ∈ M.triangle e.1.1 ∩ M.triangle e.1.2 := by
    constructor
    · rw [M.triangle_eq_hull]
      exact subset_convexHull ℝ _ ⟨p.2, (M.commonEdgeEndpoints_mem_first e).2, rfl⟩
    · rw [M.triangle_eq_hull]
      exact subset_convexHull ℝ _ ⟨p.2, (M.commonEdgeEndpoints_mem_second e).2, rfl⟩
  rcases M.conforming e.1.1 e.1.2 (ne_of_lt e.2.1) with hempty | ⟨v, hvi, hvj, hinter⟩ |
      ⟨a, b, hab, hai, hbi, haj, hbj, hinter⟩
  · rw [hempty] at hp_mem
    simp at hp_mem
  · have hp_eq : M.position p.1 = M.position v := by
      rw [hinter] at hp_mem
      simpa using hp_mem
    have hq_eq : M.position p.2 = M.position v := by
      rw [hinter] at hq_mem
      simpa using hq_mem
    have h₁ : p.1 = v := M.position_injective hp_eq
    have h₂ : p.2 = v := M.position_injective hq_eq
    exact (hp_spec.1 (h₁.trans h₂.symm)).elim
  · have ha_cases : a = p.1 ∨ a = p.2 := by
      have hmem : a ∈ M.cells e.1.1 ∩ M.cells e.1.2 :=
        Finset.mem_inter.mpr ⟨hai, haj⟩
      rw [hp_spec.2] at hmem
      simpa using hmem
    have hb_cases : b = p.1 ∨ b = p.2 := by
      have hmem : b ∈ M.cells e.1.1 ∩ M.cells e.1.2 :=
        Finset.mem_inter.mpr ⟨hbi, hbj⟩
      rw [hp_spec.2] at hmem
      simpa using hmem
    have hseg : segment ℝ (M.position a) (M.position b) =
        segment ℝ (M.position p.1) (M.position p.2) := by
      have ha' : a = p.1 ∨ a = p.2 := ha_cases
      have hb' : b = p.1 ∨ b = p.2 := hb_cases
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · subst a; subst b; exact (hab rfl).elim
      · subst a; subst b; rfl
      · subst a; subst b; exact segment_symm ℝ _ _
      · subst a; subst b; exact (hab rfl).elim
    simpa [p, hseg] using hinter

end BenBelgacemBennequin
