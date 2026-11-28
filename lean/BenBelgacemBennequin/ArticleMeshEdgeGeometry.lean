import BenBelgacemBennequin.ArticleAdaptedRestriction
import BenBelgacemBennequin.ArticleEdgeSeparation
import BenBelgacemBennequin.ArticleMeshNondegenerate
import BenBelgacemBennequin.MeshEdgeGeometry
import BenBelgacemBennequin.MeshVertexFan

/-! Build the finite edge geometry directly from the canonical common-edge
pairs of an article mesh. Side orientation comes from affine separation. -/
namespace BenBelgacemBennequin

open Set Homogenization

noncomputable section

/-- Equality of unordered endpoint pairs on a nondegenerate edge leaves only
the two possible orientations. -/
theorem endpoint_pair_eq_or_swap {α : Type*} [DecidableEq α]
    {a b c d : α} (hcd : c ≠ d)
    (hset : ({a, b} : Set α) = {c, d}) : (a, b) = (c, d) ∨ (a, b) = (d, c) := by
  have hc : c = a ∨ c = b := by
    have hmem : c ∈ ({a, b} : Set α) := by rw [hset]; simp
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hd : d = a ∨ d = b := by
    have hmem : d ∈ ({a, b} : Set α) := by rw [hset]; simp
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  rcases hc with hc | hc
  · subst c
    rcases hd with hd | hd
    · subst d
      exact (hcd rfl).elim
    · subst d
      exact Or.inl rfl
  · subst c
    rcases hd with hd | hd
    · subst d
      exact Or.inr rfl
    · subst d
      exact (hcd rfl).elim

/-- Incidence and edge-frame data compatible with a restricted article mesh.
The compatibility equalities ensure that the smoothing proof uses precisely
its labeled cells, affine map, and patches. -/
structure ArticleMeshSmoothingGeometry {n m : ℕ} {Ω : Set (Sp 2)}
    (R : ArticleConformingMesh n m Ω) (Q : ArticleInjectivityPatches R) where
  edgeType : Type
  [edgeType_fintype : Fintype edgeType]
  mesh : MeshEdgeGeometry (Fin n) (Fin m) edgeType
  conforms : MeshConformity mesh
  vertices_covered : ∀ v : Fin m, ∃ i, v ∈ mesh.incidence.cells i
  nonempty_cells : Nonempty (Fin n)
  affine_eq : mesh.affine = R.toAffineFiniteMeshMap Q
  incidence_eq : mesh.incidence = R.toFiniteTriangleIncidence

/-- The face-intersection axiom implies that distinct triangle indices cannot
carry the same three vertex labels. -/
theorem ArticleConformingMesh.cells_injective
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω) :
    Function.Injective M.cells := by
  intro i j hij
  by_contra hne
  have htri : M.triangle i = M.triangle j := by
    rw [M.triangle_eq_hull i, M.triangle_eq_hull j, hij]
  obtain ⟨x, hx⟩ := M.interior_triangle_nonempty i
  rcases M.conforming i j hne with hempty | ⟨v, hvi, hvj, hinter⟩ |
      ⟨v, w, hvw, hvi, hwi, hvj, hwj, hinter⟩
  · have hxtri : x ∈ M.triangle i := interior_subset hx
    have hxj : x ∈ M.triangle j := by rw [← htri]; exact hxtri
    have hxinter : x ∈ M.triangle i ∩ M.triangle j := ⟨hxtri, hxj⟩
    rw [hempty] at hxinter
    exact hxinter.elim
  · have heq : M.triangle i = {M.position v} := by
      calc
        M.triangle i = M.triangle i ∩ M.triangle j := by
          ext y
          simp [htri]
        _ = {M.position v} := hinter
    have hemptyInt : interior ({M.position v} : Set E2) = ∅ := by
      rw [← segment_same ℝ (M.position v)]
      exact interior_segment_eq_empty _ _
    rw [heq, hemptyInt] at hx
    exact hx.elim
  · have heq : M.triangle i = segment ℝ (M.position v) (M.position w) := by
      calc
        M.triangle i = M.triangle i ∩ M.triangle j := by
          ext y
          simp [htri]
        _ = segment ℝ (M.position v) (M.position w) := hinter
    rw [heq, interior_segment_eq_empty] at hx
    exact hx.elim

/-- Distinct conforming cells that both contain the same two distinct vertex
labels meet in exactly those two labels. -/
theorem ArticleConformingMesh.card_inter_eq_two_of_common_vertices
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    {i j : Fin n} (hij : i ≠ j) {a b : Fin m}
    (hab : a ≠ b) (hai : a ∈ M.cells i) (hbi : b ∈ M.cells i)
    (haj : a ∈ M.cells j) (hbj : b ∈ M.cells j) :
    (M.cells i ∩ M.cells j).card = 2 := by
  let S := M.cells i ∩ M.cells j
  have hp : ({a, b} : Finset (Fin m)) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp [S, hai, haj]
    · simp [S, hbi, hbj]
  have hlow : 2 ≤ S.card := by
    calc
      2 = ({a, b} : Finset (Fin m)).card := by simp [hab]
      _ ≤ S.card := Finset.card_le_card hp
  have hhigh : S.card ≤ 3 := by
    calc
      S.card ≤ (M.cells i).card := Finset.card_le_card (by simp [S])
      _ = 3 := M.cells_card i
  have hnot3 : S.card ≠ 3 := by
    intro h3
    have hsi : S = M.cells i := by
      apply Finset.eq_of_subset_of_card_le (by simp [S])
      rw [h3, M.cells_card]
    have hsj : S = M.cells j := by
      apply Finset.eq_of_subset_of_card_le (by simp [S, Finset.inter_comm])
      rw [h3, M.cells_card]
    apply hij
    exact M.cells_injective (hsi.symm.trans hsj)
  rcases Nat.eq_or_lt_of_le hhigh with hEq | hLt
  · exact (hnot3 hEq).elim
  · exact Nat.le_antisymm (Nat.le_of_lt_succ hLt) hlow

/-- A nondegenerate triangle has a label beyond any two distinct vertex
labels. In particular this applies when the two labels are its edge. -/
theorem ArticleConformingMesh.exists_third_vertex_label
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (i : Fin n) {a b : Fin m} (hab : a ≠ b) :
    ∃ c, c ∈ M.cells i ∧ c ≠ a ∧ c ≠ b := by
  by_contra h
  have hsub : M.cells i ⊆ {a, b} := by
    intro c hc
    by_cases hca : c = a
    · simp [hca]
    · by_cases hcb : c = b
      · simp [hcb]
      · exact False.elim (h ⟨c, hc, hca, hcb⟩)
  have hcard := Finset.card_le_card hsub
  rw [M.cells_card i] at hcard
  simp [hab] at hcard

/-- The endpoint set chosen by a common-edge label is the set of any two
distinct common vertex labels. -/
theorem ArticleConformingMesh.commonEdgeEndpoints_set_eq_of_common_vertices
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) {a b : Fin m} (hab : a ≠ b)
    (hai : a ∈ M.cells e.1.1) (hbi : b ∈ M.cells e.1.1)
    (haj : a ∈ M.cells e.1.2) (hbj : b ∈ M.cells e.1.2) :
    ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} : Set (Fin m)) =
      {a, b} := by
  have hcard := M.card_inter_eq_two_of_common_vertices
    (i := e.1.1) (j := e.1.2) (ne_of_lt e.2.1) hab hai hbi haj hbj
  have hp : ({a, b} : Finset (Fin m)) ⊆ M.cells e.1.1 ∩ M.cells e.1.2 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hai, hbi, haj, hbj]
  have heq : ({a, b} : Finset (Fin m)) = M.cells e.1.1 ∩ M.cells e.1.2 :=
    Finset.eq_of_subset_of_card_le hp (by rw [hcard]; simp [hab])
  have hspec := (M.commonEdgeEndpoints_spec e).2
  have hpair : ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} :
      Finset (Fin m)) = {a, b} := hspec.symm.trans heq.symm
  simpa using congrArg (fun s : Finset (Fin m) => (s : Set (Fin m))) hpair

/-- The oriented frame and the two side inequalities attached to one
article common edge. -/
structure ArticleCommonEdgeFrame {n m : ℕ} {Ω : Set (Sp 2)}
    (M : ArticleConformingMesh n m Ω) (e : M.CommonEdgePair) where
  normal : E2
  normal_unit : ‖normal‖ = 1
  orthogonal : inner ℝ (M.commonEdgeTangent e) normal = 0
  reconstruct : ∀ x : E2,
    x = inner ℝ x (M.commonEdgeTangent e) • M.commonEdgeTangent e +
      inner ℝ x normal • normal
  first_side : ∀ x ∈ M.triangle e.1.1,
    0 ≤ inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) normal
  second_side : ∀ x ∈ M.triangle e.1.2,
    inner ℝ (x - M.position (M.commonEdgeEndpoints e).1) normal ≤ 0

/-- The nondegeneracy of an article triangle upgrades its non-strict side
inequality at the third vertex to a strict one. -/
theorem ArticleCommonEdgeFrame.first_third_vertex_strict
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e : M.CommonEdgePair} (F : ArticleCommonEdgeFrame M e)
    {v : Fin m} (hv : v ∈ M.cells e.1.1)
    (hva : v ≠ (M.commonEdgeEndpoints e).1)
    (hvb : v ≠ (M.commonEdgeEndpoints e).2) :
    0 < inner ℝ (M.position v - M.position (M.commonEdgeEndpoints e).1) F.normal := by
  have hvT : M.position v ∈ M.triangle e.1.1 := by
    rw [M.triangle_eq_hull e.1.1]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hside := F.first_side (M.position v) hvT
  have hdet := M.cell_det2_ne_zero e.1.1
    (M.commonEdgeEndpoints_mem_first e).1
    (M.commonEdgeEndpoints_mem_first e).2 hv
    (M.commonEdgeEndpoints_spec e).1 (Ne.symm hva) (Ne.symm hvb)
  have hnormal : inner ℝ
      (M.position v - M.position (M.commonEdgeEndpoints e).1) F.normal ≠ 0 := by
    intro hz
    have hrec := F.reconstruct
      (M.position v - M.position (M.commonEdgeEndpoints e).1)
    rw [hz, zero_smul, add_zero] at hrec
    have hdet0 : det2
        (M.position (M.commonEdgeEndpoints e).2 -
          M.position (M.commonEdgeEndpoints e).1)
        (M.position v - M.position (M.commonEdgeEndpoints e).1) = 0 := by
      change det2 (M.commonEdgeVector e) _ = 0
      rw [M.commonEdge_vector_eq_length_tangent e, hrec,
        det2_smul_left, det2_smul_right, det2_self]
      simp
    exact hdet hdet0
  exact lt_of_le_of_ne hside (Ne.symm hnormal)

/-- The second incident triangle has a strictly negative normal coordinate at
its third vertex. -/
theorem ArticleCommonEdgeFrame.second_third_vertex_strict
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e : M.CommonEdgePair} (F : ArticleCommonEdgeFrame M e)
    {v : Fin m} (hv : v ∈ M.cells e.1.2)
    (hva : v ≠ (M.commonEdgeEndpoints e).1)
    (hvb : v ≠ (M.commonEdgeEndpoints e).2) :
    inner ℝ (M.position v - M.position (M.commonEdgeEndpoints e).1) F.normal < 0 := by
  have hvT : M.position v ∈ M.triangle e.1.2 := by
    rw [M.triangle_eq_hull e.1.2]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hside := F.second_side (M.position v) hvT
  have hdet := M.cell_det2_ne_zero e.1.2
    (M.commonEdgeEndpoints_mem_second e).1
    (M.commonEdgeEndpoints_mem_second e).2 hv
    (M.commonEdgeEndpoints_spec e).1 (Ne.symm hva) (Ne.symm hvb)
  have hnormal : inner ℝ
      (M.position v - M.position (M.commonEdgeEndpoints e).1) F.normal ≠ 0 := by
    intro hz
    have hrec := F.reconstruct
      (M.position v - M.position (M.commonEdgeEndpoints e).1)
    rw [hz, zero_smul, add_zero] at hrec
    have hdet0 : det2
        (M.position (M.commonEdgeEndpoints e).2 -
          M.position (M.commonEdgeEndpoints e).1)
        (M.position v - M.position (M.commonEdgeEndpoints e).1) = 0 := by
      change det2 (M.commonEdgeVector e) _ = 0
      rw [M.commonEdge_vector_eq_length_tangent e, hrec,
        det2_smul_left, det2_smul_right, det2_self]
      simp
    exact hdet hdet0
  exact lt_of_le_of_ne hside hnormal

/-- A unit normal to a fixed line is determined by the side containing a
point: among the two perpendicular unit vectors, only one has positive inner
product with that point's displacement. -/
theorem unit_normal_eq_of_same_positive_side
    {d w n₁ n₂ : E2} (hd : d ≠ 0)
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (horth₁ : inner ℝ d n₁ = 0) (horth₂ : inner ℝ d n₂ = 0)
    (hpos₁ : 0 < inner ℝ w n₁) (hpos₂ : 0 < inner ℝ w n₂) : n₁ = n₂ := by
  let t := unitDirection d
  let q := quarterTurn t
  have ht : ‖t‖ = 1 := norm_unitDirection hd
  have htq : ‖q‖ = 1 := by simpa [q, ht] using norm_quarterTurn t
  have htn₁ : inner ℝ t n₁ = 0 := by
    dsimp [t, unitDirection]
    simp [inner_smul_left, horth₁]
  have htn₂ : inner ℝ t n₂ = 0 := by
    dsimp [t, unitDirection]
    simp [inner_smul_left, horth₂]
  have hn₁t : inner ℝ n₁ t = 0 := by rw [real_inner_comm, htn₁]
  have hn₂t : inner ℝ n₂ t = 0 := by rw [real_inner_comm, htn₂]
  have hrec₁ := quarterTurn_frame_reconstruct (t := t) (x := n₁) ht
  have hrec₂ := quarterTurn_frame_reconstruct (t := t) (x := n₂) ht
  rw [hn₁t, zero_smul, zero_add] at hrec₁
  rw [hn₂t, zero_smul, zero_add] at hrec₂
  have hc₁ : |inner ℝ n₁ (quarterTurn t)| = 1 := by
    have hnorm : ‖inner ℝ n₁ (quarterTurn t) • quarterTurn t‖ = 1 := by
      rw [← hrec₁, hn₁]
    simpa [norm_smul, Real.norm_eq_abs, norm_quarterTurn, ht] using hnorm
  have hc₂ : |inner ℝ n₂ (quarterTurn t)| = 1 := by
    have hnorm : ‖inner ℝ n₂ (quarterTurn t) • quarterTurn t‖ = 1 := by
      rw [← hrec₂, hn₂]
    simpa [norm_smul, Real.norm_eq_abs, norm_quarterTurn, ht] using hnorm
  rcases eq_or_eq_neg_of_abs_eq hc₁ with hc₁ | hc₁ <;>
    rcases eq_or_eq_neg_of_abs_eq hc₂ with hc₂ | hc₂
  · rw [hrec₁, hrec₂, hc₁, hc₂]

  · exfalso
    rw [hrec₁, hc₁] at hpos₁
    rw [hrec₂, hc₂, neg_smul] at hpos₂
    simp at hpos₁ hpos₂
    linarith
  · exfalso
    rw [hrec₂, hc₂] at hpos₂
    rw [hrec₁, hc₁, neg_smul] at hpos₁
    simp at hpos₁ hpos₂
    linarith
  · rw [hrec₁, hrec₂, hc₁, hc₂]

/-- If two unit normals to the same line point to opposite sides of a test
point, they are negatives of one another. -/
theorem unit_normal_neg_of_opposite_sides
    {d w n₁ n₂ : E2} (hd : d ≠ 0)
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (horth₁ : inner ℝ d n₁ = 0) (horth₂ : inner ℝ d n₂ = 0)
    (hpos : 0 < inner ℝ w n₁) (hneg : inner ℝ w n₂ < 0) : n₁ = -n₂ := by
  have hnegpos : 0 < inner ℝ w (-n₂) := by
    simpa only [inner_neg_right] using neg_pos.mpr hneg
  have h := unit_normal_eq_of_same_positive_side hd hn₁ (by simpa using hn₂)
    horth₁ (by simp [horth₂]) hpos hnegpos
  simpa using h

/-- Frames on two pairs with the same first cell and the same ordered edge
endpoints have the same normal: the first cell lies strictly on the positive
side of both frames. -/
theorem ArticleCommonEdgeFrame.normal_eq_of_same_first_cell
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e e' : M.CommonEdgePair} (F : ArticleCommonEdgeFrame M e)
    (F' : ArticleCommonEdgeFrame M e')
    (hfirst : e.1.1 = e'.1.1)
    (hend : M.commonEdgeEndpoints e = M.commonEdgeEndpoints e')
    {v : Fin m} (hv : v ∈ M.cells e.1.1)
    (hva : v ≠ (M.commonEdgeEndpoints e).1)
    (hvb : v ≠ (M.commonEdgeEndpoints e).2) : F.normal = F'.normal := by
  have hd : M.commonEdgeVector e ≠ 0 := M.commonEdgeVector_ne_zero e
  have horth : inner ℝ (M.commonEdgeVector e) F.normal = 0 := by
    rw [M.commonEdge_vector_eq_length_tangent e, inner_smul_left,
      F.orthogonal]
    simp
  have hvec : M.commonEdgeVector e = M.commonEdgeVector e' := by
    simp [ArticleConformingMesh.commonEdgeVector, hend]
  have horth' : inner ℝ (M.commonEdgeVector e) F'.normal = 0 := by
    rw [hvec, M.commonEdge_vector_eq_length_tangent e', inner_smul_left,
      F'.orthogonal]
    simp
  have hpos := F.first_third_vertex_strict hv hva hvb
  have hv' : v ∈ M.cells e'.1.1 := by rw [← hfirst]; exact hv
  have hva' : v ≠ (M.commonEdgeEndpoints e').1 := by simpa [hend] using hva
  have hvb' : v ≠ (M.commonEdgeEndpoints e').2 := by simpa [hend] using hvb
  have hpos' := F'.first_third_vertex_strict hv' hva' hvb'
  have hpos'' : 0 < inner ℝ
      (M.position v - M.position (M.commonEdgeEndpoints e).1) F'.normal := by
    simpa [hend] using hpos'
  exact unit_normal_eq_of_same_positive_side hd F.normal_unit F'.normal_unit
    horth horth' hpos hpos''

/-- The first-cell normal comparison is independent of which endpoint is
listed first in the two edge-pair labels. -/
theorem ArticleCommonEdgeFrame.normal_eq_of_same_first_cell_of_same_endpoints
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e e' : M.CommonEdgePair} (F : ArticleCommonEdgeFrame M e)
    (F' : ArticleCommonEdgeFrame M e')
    (hfirst : e.1.1 = e'.1.1)
    (hend : ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} :
        Set (Fin m)) =
      {(M.commonEdgeEndpoints e').1, (M.commonEdgeEndpoints e').2})
    {v : Fin m} (hv : v ∈ M.cells e.1.1)
    (hva : v ≠ (M.commonEdgeEndpoints e).1)
    (hvb : v ≠ (M.commonEdgeEndpoints e).2) : F.normal = F'.normal := by
  have horder := endpoint_pair_eq_or_swap
    (M.commonEdgeEndpoints_spec e').1 hend
  rcases horder with horder | horder
  · exact F.normal_eq_of_same_first_cell F' hfirst horder hv hva hvb
  · have hswap : M.commonEdgeEndpoints e' = (M.commonEdgeEndpoints e).swap := by
      exact Prod.ext (congrArg Prod.snd horder).symm
        (congrArg Prod.fst horder).symm
    have hd : M.commonEdgeVector e ≠ 0 := M.commonEdgeVector_ne_zero e
    have horth : inner ℝ (M.commonEdgeVector e) F.normal = 0 := by
      rw [M.commonEdge_vector_eq_length_tangent e, inner_smul_left,
        F.orthogonal]
      simp
    have hvec : M.commonEdgeVector e' = -M.commonEdgeVector e := by
      simp [ArticleConformingMesh.commonEdgeVector, hswap]
    have horth' : inner ℝ (M.commonEdgeVector e) F'.normal = 0 := by
      have hzero : inner ℝ (M.commonEdgeVector e') F'.normal = 0 := by
        rw [M.commonEdge_vector_eq_length_tangent e', inner_smul_left,
          F'.orthogonal]
        simp
      rw [hvec, inner_neg_left] at hzero
      linarith
    have hv' : v ∈ M.cells e'.1.1 := by rw [← hfirst]; exact hv
    have hva' : v ≠ (M.commonEdgeEndpoints e').1 := by
      simpa [hswap] using hvb
    have hvb' : v ≠ (M.commonEdgeEndpoints e').2 := by
      simpa [hswap] using hva
    have hpos := F.first_third_vertex_strict hv hva hvb
    have hpos'raw := F'.first_third_vertex_strict hv' hva' hvb'
    have hbase : M.position v - M.position (M.commonEdgeEndpoints e').1 =
        (M.position v - M.position (M.commonEdgeEndpoints e).1) -
          M.commonEdgeVector e := by
      simp [ArticleConformingMesh.commonEdgeVector, hswap]
    have hbase' : M.position v - M.position (M.commonEdgeEndpoints e).1 =
        (M.position v - M.position (M.commonEdgeEndpoints e').1) +
          M.commonEdgeVector e := by
      rw [hbase]
      abel
    have hpos' : 0 < inner ℝ
        (M.position v - M.position (M.commonEdgeEndpoints e).1) F'.normal := by
      rw [hbase', inner_add_left, horth', add_zero]
      exact hpos'raw
    exact unit_normal_eq_of_same_positive_side hd F.normal_unit F'.normal_unit
      horth horth' hpos hpos'

/-- For two triangles sharing a labeled cell on opposite sides of the pair
ordering, the oriented frame normals are opposite. The result is invariant
under reversal of the stored endpoint order. -/
theorem ArticleCommonEdgeFrame.normal_neg_eq_of_second_first_cell_of_same_endpoints
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e e' : M.CommonEdgePair} (F : ArticleCommonEdgeFrame M e)
    (F' : ArticleCommonEdgeFrame M e')
    (hcell : e.1.2 = e'.1.1)
    (hend : ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} :
        Set (Fin m)) =
      {(M.commonEdgeEndpoints e').1, (M.commonEdgeEndpoints e').2})
    {v : Fin m} (hv : v ∈ M.cells e.1.2)
    (hva : v ≠ (M.commonEdgeEndpoints e).1)
    (hvb : v ≠ (M.commonEdgeEndpoints e).2) : F.normal = -F'.normal := by
  have horder := endpoint_pair_eq_or_swap
    (M.commonEdgeEndpoints_spec e').1 hend
  have hneg := F.second_third_vertex_strict hv hva hvb
  have hv' : v ∈ M.cells e'.1.1 := by rw [← hcell]; exact hv
  rcases horder with horder | horder
  ·
    have he1 : (M.commonEdgeEndpoints e).1 =
        (M.commonEdgeEndpoints e').1 := congrArg Prod.fst horder
    have he2 : (M.commonEdgeEndpoints e).2 =
        (M.commonEdgeEndpoints e').2 := congrArg Prod.snd horder
    have hva' : v ≠ (M.commonEdgeEndpoints e').1 := by
      intro h
      exact hva (h.trans he1.symm)
    have hvb' : v ≠ (M.commonEdgeEndpoints e').2 := by
      intro h
      exact hvb (h.trans he2.symm)
    have hpos := F'.first_third_vertex_strict hv' hva' hvb'
    have hvec : M.commonEdgeVector e = M.commonEdgeVector e' := by
      simp [ArticleConformingMesh.commonEdgeVector, he1, he2]
    have hd : M.commonEdgeVector e ≠ 0 := M.commonEdgeVector_ne_zero e
    have horth : inner ℝ (M.commonEdgeVector e) F.normal = 0 := by
      rw [M.commonEdge_vector_eq_length_tangent e, inner_smul_left,
        F.orthogonal]
      simp
    have horth' : inner ℝ (M.commonEdgeVector e) F'.normal = 0 := by
      rw [hvec, M.commonEdge_vector_eq_length_tangent e', inner_smul_left,
        F'.orthogonal]
      simp
    have hneg' : inner ℝ
        (M.position v - M.position (M.commonEdgeEndpoints e').1) F.normal < 0 := by
      simpa [he1] using hneg
    have heq := unit_normal_neg_of_opposite_sides hd F'.normal_unit F.normal_unit
      horth' horth hpos hneg'
    have h := congrArg (fun x : E2 => -x) heq
    have h' : -F'.normal = F.normal := by simpa using h
    exact h'.symm

  · have hswap : M.commonEdgeEndpoints e' = (M.commonEdgeEndpoints e).swap := by
      exact Prod.ext (congrArg Prod.snd horder).symm
        (congrArg Prod.fst horder).symm
    have hpos'raw := F'.first_third_vertex_strict hv'
      (by simpa [hswap] using hvb) (by simpa [hswap] using hva)
    have hd : M.commonEdgeVector e ≠ 0 := M.commonEdgeVector_ne_zero e
    have hvec : M.commonEdgeVector e' = -M.commonEdgeVector e := by
      simp [ArticleConformingMesh.commonEdgeVector, hswap]
    have horth : inner ℝ (M.commonEdgeVector e) F.normal = 0 := by
      rw [M.commonEdge_vector_eq_length_tangent e, inner_smul_left,
        F.orthogonal]
      simp
    have horth' : inner ℝ (M.commonEdgeVector e) F'.normal = 0 := by
      have hzero : inner ℝ (M.commonEdgeVector e') F'.normal = 0 := by
        rw [M.commonEdge_vector_eq_length_tangent e', inner_smul_left,
          F'.orthogonal]
        simp
      rw [hvec, inner_neg_left] at hzero
      linarith
    have hbase : M.position v - M.position (M.commonEdgeEndpoints e').1 =
        (M.position v - M.position (M.commonEdgeEndpoints e).1) -
          M.commonEdgeVector e := by
      simp [ArticleConformingMesh.commonEdgeVector, hswap]
    have hbase' : M.position v - M.position (M.commonEdgeEndpoints e).1 =
        (M.position v - M.position (M.commonEdgeEndpoints e').1) +
          M.commonEdgeVector e := by
      rw [hbase]
      abel
    have hpos' : 0 < inner ℝ
        (M.position v - M.position (M.commonEdgeEndpoints e).1) F'.normal := by
      rw [hbase', inner_add_left, horth', add_zero]
      exact hpos'raw
    have heq := unit_normal_neg_of_opposite_sides hd F'.normal_unit F.normal_unit
      horth' horth hpos' hneg
    have h := congrArg (fun x : E2 => -x) heq
    have h' : -F'.normal = F.normal := by simpa using h
    exact h'.symm

/-- The corresponding comparison when the common cell is second in both
frames; use the opposite normals so that the third vertex is again on the
positive side. -/
theorem ArticleCommonEdgeFrame.normal_eq_of_same_second_cell
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e e' : M.CommonEdgePair} (F : ArticleCommonEdgeFrame M e)
    (F' : ArticleCommonEdgeFrame M e')
    (hsecond : e.1.2 = e'.1.2)
    (hend : M.commonEdgeEndpoints e = M.commonEdgeEndpoints e')
    {v : Fin m} (hv : v ∈ M.cells e.1.2)
    (hva : v ≠ (M.commonEdgeEndpoints e).1)
    (hvb : v ≠ (M.commonEdgeEndpoints e).2) : F.normal = F'.normal := by
  have hd : M.commonEdgeVector e ≠ 0 := M.commonEdgeVector_ne_zero e
  have horth : inner ℝ (M.commonEdgeVector e) F.normal = 0 := by
    rw [M.commonEdge_vector_eq_length_tangent e, inner_smul_left,
      F.orthogonal]
    simp
  have hvec : M.commonEdgeVector e = M.commonEdgeVector e' := by
    simp [ArticleConformingMesh.commonEdgeVector, hend]
  have horth' : inner ℝ (M.commonEdgeVector e) F'.normal = 0 := by
    rw [hvec, M.commonEdge_vector_eq_length_tangent e', inner_smul_left,
      F'.orthogonal]
    simp
  have hneg := F.second_third_vertex_strict hv hva hvb
  have hv' : v ∈ M.cells e'.1.2 := by rw [← hsecond]; exact hv
  have hva' : v ≠ (M.commonEdgeEndpoints e').1 := by simpa [hend] using hva
  have hvb' : v ≠ (M.commonEdgeEndpoints e').2 := by simpa [hend] using hvb
  have hneg' := F'.second_third_vertex_strict hv' hva' hvb'
  have hpos : 0 < inner ℝ
      (M.position v - M.position (M.commonEdgeEndpoints e).1) (-F.normal) := by
    rw [inner_neg_right]
    linarith
  have hpos' : 0 < inner ℝ
      (M.position v - M.position (M.commonEdgeEndpoints e).1) (-F'.normal) := by
    have hx : 0 < inner ℝ
        (M.position v - M.position (M.commonEdgeEndpoints e').1) (-F'.normal) := by
      rw [inner_neg_right]
      linarith
    simpa [hend] using hx
  have heq := unit_normal_eq_of_same_positive_side hd
    (by simpa using F.normal_unit) (by simpa using F'.normal_unit)
    (by simp [horth]) (by simp [horth']) hpos hpos'
  simpa using heq

/-- The same-second-cell normal comparison also holds when the two endpoint
labels appear in opposite orders. -/
theorem ArticleCommonEdgeFrame.normal_eq_of_same_second_cell_of_same_endpoints
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e e' : M.CommonEdgePair} (F : ArticleCommonEdgeFrame M e)
    (F' : ArticleCommonEdgeFrame M e')
    (hsecond : e.1.2 = e'.1.2)
    (hend : ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} :
        Set (Fin m)) =
      {(M.commonEdgeEndpoints e').1, (M.commonEdgeEndpoints e').2})
    {v : Fin m} (hv : v ∈ M.cells e.1.2)
    (hva : v ≠ (M.commonEdgeEndpoints e).1)
    (hvb : v ≠ (M.commonEdgeEndpoints e).2) : F.normal = F'.normal := by
  have horder := endpoint_pair_eq_or_swap
    (M.commonEdgeEndpoints_spec e').1 hend
  rcases horder with horder | horder
  · have he1 : (M.commonEdgeEndpoints e).1 =
        (M.commonEdgeEndpoints e').1 := congrArg Prod.fst horder
    have he2 : (M.commonEdgeEndpoints e).2 =
        (M.commonEdgeEndpoints e').2 := congrArg Prod.snd horder
    exact F.normal_eq_of_same_second_cell F' hsecond (Prod.ext he1 he2) hv hva hvb
  · have hswap : M.commonEdgeEndpoints e' = (M.commonEdgeEndpoints e).swap := by
      exact Prod.ext (congrArg Prod.snd horder).symm
        (congrArg Prod.fst horder).symm
    have hneg := F.second_third_vertex_strict hv hva hvb
    have hv' : v ∈ M.cells e'.1.2 := by rw [← hsecond]; exact hv
    have he1 : (M.commonEdgeEndpoints e').1 = (M.commonEdgeEndpoints e).2 :=
      congrArg Prod.fst hswap
    have he2 : (M.commonEdgeEndpoints e').2 = (M.commonEdgeEndpoints e).1 :=
      congrArg Prod.snd hswap
    have hva' : v ≠ (M.commonEdgeEndpoints e').1 := by
      intro h
      exact hvb (h.trans he1)
    have hvb' : v ≠ (M.commonEdgeEndpoints e').2 := by
      intro h
      exact hva (h.trans he2)
    have hneg'raw := F'.second_third_vertex_strict hv' hva' hvb'
    have hd : M.commonEdgeVector e ≠ 0 := M.commonEdgeVector_ne_zero e
    have hvec : M.commonEdgeVector e' = -M.commonEdgeVector e := by
      simp [ArticleConformingMesh.commonEdgeVector, hswap]
    have horth : inner ℝ (M.commonEdgeVector e) F.normal = 0 := by
      rw [M.commonEdge_vector_eq_length_tangent e, inner_smul_left,
        F.orthogonal]
      simp
    have horth' : inner ℝ (M.commonEdgeVector e) F'.normal = 0 := by
      have hzero : inner ℝ (M.commonEdgeVector e') F'.normal = 0 := by
        rw [M.commonEdge_vector_eq_length_tangent e', inner_smul_left,
          F'.orthogonal]
        simp
      rw [hvec, inner_neg_left] at hzero
      linarith
    have hbase : M.position v - M.position (M.commonEdgeEndpoints e').1 =
        (M.position v - M.position (M.commonEdgeEndpoints e).1) -
          M.commonEdgeVector e := by
      simp [ArticleConformingMesh.commonEdgeVector, hswap]
    have hbase' : M.position v - M.position (M.commonEdgeEndpoints e).1 =
        (M.position v - M.position (M.commonEdgeEndpoints e').1) +
          M.commonEdgeVector e := by
      rw [hbase]
      abel
    have hpos : 0 < inner ℝ
        (M.position v - M.position (M.commonEdgeEndpoints e).1) (-F.normal) := by
      rw [inner_neg_right]
      linarith
    have hpos' : 0 < inner ℝ
        (M.position v - M.position (M.commonEdgeEndpoints e).1) (-F'.normal) := by
      have hx : 0 < inner ℝ
          (M.position v - M.position (M.commonEdgeEndpoints e').1) (-F'.normal) := by
        rw [inner_neg_right]
        linarith
      rw [hbase', inner_add_left]
      simp [horth']
      linarith
    have heq := unit_normal_eq_of_same_positive_side hd
      (by simpa using F.normal_unit) (by simpa using F'.normal_unit)
      (by simp [horth]) (by simp [horth']) hpos hpos'
    simpa using heq

/-- Three ordered incident-pair frames cannot surround three different cells
along one edge: same-side comparisons force equal normals while the middle
pair forces the opposite normal. -/
theorem no_three_ordered_common_edge_frames
    {n m : ℕ} {Ω : Set (Sp 2)} {M : ArticleConformingMesh n m Ω}
    {e₁₂ e₁₃ e₂₃ : M.CommonEdgePair}
    (F₁₂ : ArticleCommonEdgeFrame M e₁₂)
    (F₁₃ : ArticleCommonEdgeFrame M e₁₃)
    (F₂₃ : ArticleCommonEdgeFrame M e₂₃)
    (h₁ : e₁₂.1.1 = e₁₃.1.1)
    (h₂ : e₁₂.1.2 = e₂₃.1.1)
    (h₃ : e₁₃.1.2 = e₂₃.1.2)
    (hE₁₂ : ({(M.commonEdgeEndpoints e₁₂).1,
        (M.commonEdgeEndpoints e₁₂).2} : Set (Fin m)) =
      {(M.commonEdgeEndpoints e₁₃).1, (M.commonEdgeEndpoints e₁₃).2})
    (hE₂₃ : ({(M.commonEdgeEndpoints e₁₂).1,
        (M.commonEdgeEndpoints e₁₂).2} : Set (Fin m)) =
      {(M.commonEdgeEndpoints e₂₃).1, (M.commonEdgeEndpoints e₂₃).2})
    {v₁ v₂ v₃ : Fin m}
    (hv₁ : v₁ ∈ M.cells e₁₂.1.1)
    (hv₂ : v₂ ∈ M.cells e₁₂.1.2)
    (hv₃ : v₃ ∈ M.cells e₁₃.1.2)
    (h₁a : v₁ ≠ (M.commonEdgeEndpoints e₁₂).1)
    (h₁b : v₁ ≠ (M.commonEdgeEndpoints e₁₂).2)
    (h₂a : v₂ ≠ (M.commonEdgeEndpoints e₁₂).1)
    (h₂b : v₂ ≠ (M.commonEdgeEndpoints e₁₂).2)
    (h₃a : v₃ ≠ (M.commonEdgeEndpoints e₁₃).1)
    (h₃b : v₃ ≠ (M.commonEdgeEndpoints e₁₃).2) : False := by
  have hN₁₃ := F₁₂.normal_eq_of_same_first_cell_of_same_endpoints
    F₁₃ h₁ hE₁₂ hv₁ h₁a h₁b
  have hN₂₃ := F₁₂.normal_neg_eq_of_second_first_cell_of_same_endpoints
    F₂₃ h₂ hE₂₃ hv₂ h₂a h₂b
  have hN₃₃ := F₁₃.normal_eq_of_same_second_cell_of_same_endpoints
    F₂₃ h₃ (hE₁₂.symm.trans hE₂₃) hv₃ h₃a h₃b
  have hself : F₁₂.normal = -F₁₂.normal := by
    calc
      F₁₂.normal = -F₂₃.normal := hN₂₃
      _ = -F₁₃.normal := congrArg (fun x : E2 => -x) hN₃₃.symm
      _ = -F₁₂.normal := congrArg (fun x : E2 => -x) hN₁₃.symm
  have hinner := congrArg (fun x : E2 => inner ℝ F₁₂.normal x) hself
  have hsq : 0 < inner ℝ F₁₂.normal F₁₂.normal := by
    rw [real_inner_self_eq_norm_sq, F₁₂.normal_unit]
    norm_num
  rw [inner_neg_right] at hinner
  linarith

theorem ArticleConformingMesh.exists_commonEdgeFrame
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : Nonempty (ArticleCommonEdgeFrame M e) := by
  obtain ⟨f, c, ν, hf, hp, hq, hker, hfirst, hsecond,
      hνform, hνunit, htn, hrec, hside₁, hside₂⟩ :=
    M.exists_common_edge_frame_sides e
  exact ⟨⟨ν, hνunit, htn, hrec, hside₁, hside₂⟩⟩

noncomputable def ArticleConformingMesh.commonEdgeFrame
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (e : M.CommonEdgePair) : ArticleCommonEdgeFrame M e :=
  Classical.choice (M.exists_commonEdgeFrame e)

/-- Three distinct article triangles cannot all contain the same two vertex
labels: the oriented frames on their pairwise common edges would violate the
preceding normal comparison theorem. -/
theorem ArticleConformingMesh.no_three_cells_share_edge
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    {i j k : Fin n} (hij : i < j) (hjk : j < k)
    {a b : Fin m} (hab : a ≠ b)
    (hai : a ∈ M.cells i) (hbi : b ∈ M.cells i)
    (haj : a ∈ M.cells j) (hbj : b ∈ M.cells j)
    (hak : a ∈ M.cells k) (hbk : b ∈ M.cells k) : False := by
  classical
  let e₁₂ : M.CommonEdgePair := ⟨(i, j), hij,
    M.card_inter_eq_two_of_common_vertices (ne_of_lt hij) hab hai hbi haj hbj⟩
  let e₁₃ : M.CommonEdgePair := ⟨(i, k), lt_trans hij hjk,
    M.card_inter_eq_two_of_common_vertices (ne_of_lt (lt_trans hij hjk))
      hab hai hbi hak hbk⟩
  let e₂₃ : M.CommonEdgePair := ⟨(j, k), hjk,
    M.card_inter_eq_two_of_common_vertices (ne_of_lt hjk) hab haj hbj hak hbk⟩
  let F₁₂ := M.commonEdgeFrame e₁₂
  let F₁₃ := M.commonEdgeFrame e₁₃
  let F₂₃ := M.commonEdgeFrame e₂₃
  have hE₁₂ := M.commonEdgeEndpoints_set_eq_of_common_vertices e₁₂
    hab hai hbi haj hbj
  have hE₁₃ := M.commonEdgeEndpoints_set_eq_of_common_vertices e₁₃
    hab hai hbi hak hbk
  have hE₂₃ := M.commonEdgeEndpoints_set_eq_of_common_vertices e₂₃
    hab haj hbj hak hbk
  obtain ⟨v₁, hv₁, hv₁a, hv₁b⟩ := M.exists_third_vertex_label i hab
  obtain ⟨v₂, hv₂, hv₂a, hv₂b⟩ := M.exists_third_vertex_label j hab
  obtain ⟨v₃, hv₃, hv₃a, hv₃b⟩ := M.exists_third_vertex_label k hab
  have not_endpoint (e : M.CommonEdgePair)
      (hE : ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} :
        Set (Fin m)) = ({a, b} : Set (Fin m)))
      {v : Fin m} (hva : v ≠ a) (hvb : v ≠ b) :
      v ≠ (M.commonEdgeEndpoints e).1 ∧ v ≠ (M.commonEdgeEndpoints e).2 := by
    have hmem1 : (M.commonEdgeEndpoints e).1 ∈ ({a, b} : Set (Fin m)) := by
      have h : (M.commonEdgeEndpoints e).1 ∈
          ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} : Set (Fin m)) := by
        simp
      rw [hE] at h
      exact h
    have hmem2 : (M.commonEdgeEndpoints e).2 ∈ ({a, b} : Set (Fin m)) := by
      have h : (M.commonEdgeEndpoints e).2 ∈
          ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} : Set (Fin m)) := by
        simp
      rw [hE] at h
      exact h
    have hcase1 : (M.commonEdgeEndpoints e).1 = a ∨
        (M.commonEdgeEndpoints e).1 = b := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem1
    have hcase2 : (M.commonEdgeEndpoints e).2 = a ∨
        (M.commonEdgeEndpoints e).2 = b := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem2
    constructor
    · intro hv
      rcases hcase1 with ha' | hb'
      · exact hva (hv.trans ha')
      · exact hvb (hv.trans hb')
    · intro hv
      rcases hcase2 with ha' | hb'
      · exact hva (hv.trans ha')
      · exact hvb (hv.trans hb')
  have hnot₁₂ := not_endpoint e₁₂ hE₁₂ hv₁a hv₁b
  have hnot₂₃ := not_endpoint e₁₂ hE₁₂ hv₂a hv₂b
  have hnot₁₃ := not_endpoint e₁₃ hE₁₃ hv₃a hv₃b
  exact no_three_ordered_common_edge_frames F₁₂ F₁₃ F₂₃ rfl rfl rfl
    (hE₁₂.trans hE₁₃.symm) (hE₁₂.trans hE₂₃.symm)
    hv₁ hv₂ hv₃ hnot₁₂.1 hnot₁₂.2 hnot₂₃.1 hnot₂₃.2 hnot₁₃.1 hnot₁₃.2

/-- The preceding geometric exclusion is independent of the names of the
three cells; pairwise distinct indices can always be ordered. -/
theorem ArticleConformingMesh.no_three_cells_share_edge_of_distinct
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b : Fin m} (hab : a ≠ b)
    (hai : a ∈ M.cells i) (hbi : b ∈ M.cells i)
    (haj : a ∈ M.cells j) (hbj : b ∈ M.cells j)
    (hak : a ∈ M.cells k) (hbk : b ∈ M.cells k) : False := by
  by_cases hij' : i < j
  · by_cases hjk' : j < k
    · exact M.no_three_cells_share_edge hij' hjk' hab hai hbi haj hbj hak hbk
    · have hkj : k < j := by omega
      by_cases hik' : i < k
      · exact M.no_three_cells_share_edge hik' hkj hab hai hbi hak hbk haj hbj
      · have hki : k < i := by omega
        exact M.no_three_cells_share_edge hki hij' hab hak hbk hai hbi haj hbj
  · have hji : j < i := by omega
    by_cases hki : k < i
    · by_cases hjk' : j < k
      · exact M.no_three_cells_share_edge hjk' hki hab haj hbj hak hbk hai hbi
      · have hkj : k < j := by omega
        exact M.no_three_cells_share_edge hkj hji hab hak hbk haj hbj hai hbi
    · have hik' : i < k := by omega
      exact M.no_three_cells_share_edge hji hik' hab haj hbj hai hbi hak hbk

/-- The conforming article mesh assigns at most one canonical triangle pair
to a given unordered pair of endpoint labels. -/
theorem ArticleConformingMesh.commonEdgePair_eq_of_same_endpoints
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    {e e' : M.CommonEdgePair}
    (hend : ({(M.commonEdgeEndpoints e).1, (M.commonEdgeEndpoints e).2} :
        Set (Fin m)) =
      {(M.commonEdgeEndpoints e').1, (M.commonEdgeEndpoints e').2}) : e = e' := by
  classical
  let a := (M.commonEdgeEndpoints e).1
  let b := (M.commonEdgeEndpoints e).2
  have hab : a ≠ b := (M.commonEdgeEndpoints_spec e).1
  have hai : a ∈ M.cells e.1.1 := (M.commonEdgeEndpoints_mem_first e).1
  have hbi : b ∈ M.cells e.1.1 := (M.commonEdgeEndpoints_mem_first e).2
  have haj : a ∈ M.cells e.1.2 := (M.commonEdgeEndpoints_mem_second e).1
  have hbj : b ∈ M.cells e.1.2 := (M.commonEdgeEndpoints_mem_second e).2
  have hcasesA : a = (M.commonEdgeEndpoints e').1 ∨
      a = (M.commonEdgeEndpoints e').2 := by
    have hmem : a ∈ ({(M.commonEdgeEndpoints e').1,
        (M.commonEdgeEndpoints e').2} : Set (Fin m)) := by
      rw [← hend]
      simp [a]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hcasesB : b = (M.commonEdgeEndpoints e').1 ∨
      b = (M.commonEdgeEndpoints e').2 := by
    have hmem : b ∈ ({(M.commonEdgeEndpoints e').1,
        (M.commonEdgeEndpoints e').2} : Set (Fin m)) := by
      rw [← hend]
      simp [b]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hak : a ∈ M.cells e'.1.1 := by
    rcases hcasesA with h | h
    · rw [h]; exact (M.commonEdgeEndpoints_mem_first e').1
    · rw [h]; exact (M.commonEdgeEndpoints_mem_first e').2
  have hbk : b ∈ M.cells e'.1.1 := by
    rcases hcasesB with h | h
    · rw [h]; exact (M.commonEdgeEndpoints_mem_first e').1
    · rw [h]; exact (M.commonEdgeEndpoints_mem_first e').2
  have hal : a ∈ M.cells e'.1.2 := by
    rcases hcasesA with h | h
    · rw [h]; exact (M.commonEdgeEndpoints_mem_second e').1
    · rw [h]; exact (M.commonEdgeEndpoints_mem_second e').2
  have hbl : b ∈ M.cells e'.1.2 := by
    rcases hcasesB with h | h
    · rw [h]; exact (M.commonEdgeEndpoints_mem_second e').1
    · rw [h]; exact (M.commonEdgeEndpoints_mem_second e').2
  by_cases hki : e'.1.1 = e.1.1
  · by_cases hli : e'.1.2 = e.1.2
    · apply Subtype.ext
      exact Prod.ext hki.symm hli.symm
    · have hil : e.1.1 ≠ e'.1.2 := by
        exact ne_of_lt (by simpa [hki] using e'.2.1)
      exact False.elim (M.no_three_cells_share_edge_of_distinct
        (ne_of_lt e.2.1) hil (Ne.symm hli) hab
        hai hbi haj hbj hal hbl)
  · by_cases hkj : e'.1.1 = e.1.2
    · have hjl : e.1.2 < e'.1.2 := by simpa [hkj] using e'.2.1
      exact False.elim (M.no_three_cells_share_edge
        e.2.1 hjl hab hai hbi haj hbj hal hbl)
    · exact False.elim (M.no_three_cells_share_edge_of_distinct
        (ne_of_lt e.2.1) (Ne.symm hki) (Ne.symm hkj) hab
        hai hbi haj hbj hak hbk)
/-- The article mesh, with one edge label for each pair of triangles sharing
exactly two vertices, defines the affine edge geometry consumed by the layout
builder. `MeshConformity` is a separate certificate below. -/
noncomputable def ArticleConformingMesh.toMeshEdgeGeometry
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (P : ArticleInjectivityPatches M) [Fintype M.CommonEdgePair] :
    MeshEdgeGeometry (Fin n) (Fin m) M.CommonEdgePair := by
  classical
  refine {
    affine := M.toAffineFiniteMeshMap P
    incidence := M.toFiniteTriangleIncidence
    triangle_eq_hull := M.triangle_eq_hull_incidence
    endpoints := M.commonEdgeEndpoints
    endpoints_distinct := fun e => (M.commonEdgeEndpoints_spec e).1
    incident := fun e => e.1
    incident_distinct := fun e => ne_of_lt e.2.1
    endpoints_in_first := M.commonEdgeEndpoints_mem_first
    endpoints_in_second := M.commonEdgeEndpoints_mem_second
    shared_edge := M.commonEdgePair_intersection
    edge_complete := ?_
    tangent := M.commonEdgeTangent
    normal := fun e => (M.commonEdgeFrame e).normal
    edgeLength := M.commonEdgeLength
    edgeLength_pos := M.commonEdgeLength_pos
    edge_vector := M.commonEdge_vector_eq_length_tangent
    tangent_unit := M.commonEdgeTangent_unit
    normal_unit := fun e => (M.commonEdgeFrame e).normal_unit
    tangent_normal_orthogonal := fun e => (M.commonEdgeFrame e).orthogonal
    frame_reconstruct := fun e x => by
      let a := M.position (M.commonEdgeEndpoints e).1
      have hrec := (M.commonEdgeFrame e).reconstruct (x - a)
      have hrec' := congrArg (fun z : E2 => a + z) hrec
      have hsub : a + (x - a) = x := by module
      rw [hsub] at hrec'
      simpa [a, edgeChart, M.toFiniteTriangleIncidence_position, add_assoc] using hrec'
    first_triangle_side := fun e x hx => (M.commonEdgeFrame e).first_side x hx
    second_triangle_side := fun e x hx => (M.commonEdgeFrame e).second_side x hx }
  intro i j hij hcard
  obtain ⟨e, he⟩ := M.exists_commonEdgePair_of_ncard i j hij hcard
  exact ⟨e, he⟩

/-- Build `MeshConformity` directly from the article's face conformity and
nondegenerate triangles. Edge-label uniqueness follows from the proved
exclusion of three cells sharing one geometric edge. -/
theorem ArticleConformingMesh.meshConformity_of_article_conformity
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (P : ArticleInjectivityPatches M) [Fintype M.CommonEdgePair] :
    MeshConformity (M.toMeshEdgeGeometry P) := by
  classical
  refine {
    position_injective := ?_
    cells_injective := ?_
    nondegenerate := ?_
    conforming := ?_
    edge_label_unique := ?_ }
  · exact M.position_injective
  · exact M.cells_injective
  · intro i a b c ha hb hc hab hac hbc
    exact M.cell_det2_ne_zero i ha hb hc hab hac hbc
  · intro i j hij x hx
    change x ∈ M.triangle i ∩ M.triangle j at hx
    exact M.intersection_subset_common_label_hull hij hx
  · intro e e' he
    exact M.commonEdgePair_eq_of_same_endpoints he

/-- Package the constructed edge geometry as the certificate consumed by the
final theorem. Every retained vertex label is used; edge labels are unique by
the conformity argument above. -/
theorem ArticleConformingMesh.exists_article_mesh_smoothing_geometry
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (P : ArticleInjectivityPatches M) [Fintype M.CommonEdgePair]
    (hvertices : ∀ v : Fin m, ∃ i, v ∈ M.cells i)
    (hindex : Nonempty (Fin n)) :
    Nonempty (ArticleMeshSmoothingGeometry M P) := by
  classical
  let G := M.toMeshEdgeGeometry P
  have hG : MeshConformity G := M.meshConformity_of_article_conformity P
  exact ⟨{
    edgeType := M.CommonEdgePair
    edgeType_fintype := inferInstance
    mesh := G
    conforms := hG
    vertices_covered := hvertices
    nonempty_cells := hindex
    affine_eq := rfl
    incidence_eq := rfl }⟩

end

end BenBelgacemBennequin
