/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Outils pour la preuve du Lemme 3.12 : raffinement d'un maillage régulier.

Chaque triangle `V = conv{v₀, v₁, v₂}` est l'image du triangle de référence
`T₀ = conv{(0,0), (1,0), (1,1)}` par l'application affine
`triMap v (y) = v₀ + y₁ (v₁ - v₀) + y₂ (v₂ - v₁)`. Le raffinement de pas `1/k` de `V` est
l'image par `triMap v` de la grille de Kuhn de `T₀`.
-/
import Det3D2D.Section3.KuhnMesh

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### L'application affine `T₀ → V` -/

/-- Partie linéaire de `triMap v`. -/
noncomputable def triLin (v : Fin 3 → Sp 2) : Sp 2 →ₗ[ℝ] Sp 2 :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (v 1 - v 0) +
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (v 2 - v 1)

lemma triLin_apply (v : Fin 3 → Sp 2) (y : Sp 2) :
    triLin v y = y 0 • (v 1 - v 0) + y 1 • (v 2 - v 1) := rfl

/-- `triMap v (y) = v₀ + y₁ (v₁ - v₀) + y₂ (v₂ - v₁)`. -/
noncomputable def triMap (v : Fin 3 → Sp 2) : Sp 2 →ᵃ[ℝ] Sp 2 where
  toFun y := v 0 + triLin v y
  linear := triLin v
  map_vadd' p w := by
    simp only [vadd_eq_add, map_add]
    abel

lemma triMap_apply (v : Fin 3 → Sp 2) (y : Sp 2) :
    triMap v y = v 0 + (y 0 • (v 1 - v 0) + y 1 • (v 2 - v 1)) := rfl

lemma triMap_refCorner (v : Fin 3 → Sp 2) (i : Fin 3) : triMap v (refCorner i) = v i := by
  fin_cases i <;> simp [triMap_apply, refCorner]

lemma triMap_image_refTri (v : Fin 3 → Sp 2) : triMap v '' refTri = closedTri v := by
  rw [← convexHull_refCorner, AffineMap.image_convexHull, closedTri, ← range_comp,
    show ⇑(triMap v) ∘ refCorner = v from funext (triMap_refCorner v)]

/-- `triMap v` est injective si `v` est affinement indépendant. -/
lemma triMap_injective {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) :
    Function.Injective (triMap v) := by
  intro y y' hyy
  simp only [triMap_apply, add_right_inj] at hyy
  -- `(y - y')` donne une combinaison de poids nuls.
  set a := y 0 - y' 0
  set b := y 1 - y' 1
  have hcomb : (-a) • v 0 + (a - b) • v 1 + b • v 2 = 0 := by
    have : (y 0 - y' 0) • (v 1 - v 0) + (y 1 - y' 1) • (v 2 - v 1) = 0 := by
      rw [sub_smul, sub_smul]
      rw [← sub_eq_zero] at hyy
      rw [← hyy]; abel
    rw [← this]
    simp only [a, b, smul_sub, sub_smul, neg_smul]
    abel
  have hz := hv.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := ![-a, a - b, b])
    (by simp [Fin.sum_univ_three]; ring) (by simpa [Fin.sum_univ_three] using hcomb)
  have ha : a = 0 := by simpa using hz 0 (Finset.mem_univ _)
  have hb : b = 0 := by simpa using hz 2 (Finset.mem_univ _)
  funext i
  fin_cases i
  · exact sub_eq_zero.1 ha
  · exact sub_eq_zero.1 hb

/-! ### Triangles raffinés -/

/-- Les sommets de Kuhn sont affinement indépendants. -/
lemma affineIndependent_kuhnVertex {h : ℝ} (hh : h ≠ 0) (κ : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    AffineIndependent ℝ (fun m : Fin 3 => kuhnVertex h κ σ m) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  rcases perm_fin_two σ with rfl | rfl
  · simp [kuhnVertex, Fin.sum_univ_three, Equiv.Perm.one_def] at h0 h1
    have hw' : w 0 + w 1 + w 2 = 0 := by simpa [Fin.sum_univ_three] using hw
    have e0 : h * (w 1 + w 2) = 0 := by linear_combination h0 - (κ 0 : ℝ) * h * hw'
    have e1 : h * w 2 = 0 := by linear_combination h1 - (κ 1 : ℝ) * h * hw'
    have hw2 : w 2 = 0 := by
      rcases mul_eq_zero.1 e1 with h' | h'
      · exact absurd h' hh
      · exact h'
    have hw1 : w 1 = 0 := by
      rcases mul_eq_zero.1 e0 with h' | h'
      · exact absurd h' hh
      · linarith
    intro i; fin_cases i <;> simp <;> linarith
  · simp [kuhnVertex, Fin.sum_univ_three, Equiv.symm_swap] at h0 h1
    have hw' : w 0 + w 1 + w 2 = 0 := by simpa [Fin.sum_univ_three] using hw
    have e0 : h * w 2 = 0 := by linear_combination h0 - (κ 0 : ℝ) * h * hw'
    have e1 : h * (w 1 + w 2) = 0 := by linear_combination h1 - (κ 1 : ℝ) * h * hw'
    have hw2 : w 2 = 0 := by
      rcases mul_eq_zero.1 e0 with h' | h'
      · exact absurd h' hh
      · exact h'
    have hw1 : w 1 = 0 := by
      rcases mul_eq_zero.1 e1 with h' | h'
      · exact absurd h' hh
      · linarith
    intro i; fin_cases i <;> simp <;> linarith

/-- Sommets du triangle raffiné d'indice `p` de `V = conv v`. -/
noncomputable def refVert (v : Fin 3 → Sp 2) (k : ℕ) (p : RefIdx k) : Fin 3 → Sp 2 :=
  fun m => triMap v (kuhnVertex (1 / (k : ℝ)) p.corner p.1.2 m)

lemma range_refVert (v : Fin 3 → Sp 2) (k : ℕ) (p : RefIdx k) :
    range (refVert v k p) = triMap v '' kuhnVerts (1 / (k : ℝ)) p.corner p.1.2 := by
  rw [kuhnVerts, ← range_comp]; rfl

lemma closedTri_refVert (v : Fin 3 → Sp 2) (k : ℕ) (p : RefIdx k) :
    closedTri (refVert v k p) = triMap v '' p.simplex := by
  rw [closedTri, range_refVert, RefIdx.simplex, kuhnSimplex, AffineMap.image_convexHull]

lemma affineIndependent_refVert {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {k : ℕ}
    (hk : 0 < k) (p : RefIdx k) : AffineIndependent ℝ (refVert v k p) := by
  have hk' : (1 / (k : ℝ)) ≠ 0 := by positivity
  exact (affineIndependent_kuhnVertex hk' p.corner p.1.2).map' (triMap v) (triMap_injective hv)

lemma closedTri_refVert_subset (v : Fin 3 → Sp 2) {k : ℕ} (hk : 0 < k) (p : RefIdx k) :
    closedTri (refVert v k p) ⊆ closedTri v := by
  rw [closedTri_refVert, ← triMap_image_refTri]
  exact image_mono (p.simplex_subset hk)

lemma closedTri_subset_iUnion_refVert (v : Fin 3 → Sp 2) {k : ℕ} (hk : 0 < k) :
    closedTri v ⊆ ⋃ p : RefIdx k, closedTri (refVert v k p) := by
  rw [← triMap_image_refTri]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp⟩ := mem_iUnion.1 (refTri_subset_iUnion hk hy)
  exact mem_iUnion.2 ⟨p, by rw [closedTri_refVert]; exact mem_image_of_mem _ hp⟩

/-- Deux triangles raffinés d'un même triangle se coupent suivant l'enveloppe convexe de leurs
sommets communs. -/
lemma closedTri_refVert_inter {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {k : ℕ}
    (hk : 0 < k) (p p' : RefIdx k) :
    closedTri (refVert v k p) ∩ closedTri (refVert v k p') =
      convexHull ℝ (range (refVert v k p) ∩ range (refVert v k p')) := by
  have hinj := triMap_injective hv
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  rw [closedTri_refVert, closedTri_refVert, ← image_inter hinj, RefIdx.simplex, RefIdx.simplex,
    kuhnSimplex_inter hk', AffineMap.image_convexHull, image_inter hinj, range_refVert,
    range_refVert]

/-! ### Points de grille sur les arêtes et aux sommets du triangle de référence -/

lemma refCorner_mem (a : Fin 3) (i : Fin 2) : refCorner a i = 0 ∨ refCorner a i = 1 := by
  fin_cases a <;> fin_cases i <;> simp [refCorner]

lemma refCorner_sub_sign {a a' : Fin 3} (h : a ≠ a') :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, (refCorner a' - refCorner a) i = 0 ∨
      (refCorner a' - refCorner a) i = s := by
  by_cases hlt : a < a'
  · refine ⟨1, Or.inl rfl, fun i => ?_⟩
    fin_cases a <;> fin_cases a' <;> fin_cases i <;> simp_all [refCorner]
  · refine ⟨-1, Or.inr rfl, fun i => ?_⟩
    fin_cases a <;> fin_cases a' <;> fin_cases i <;> simp_all [refCorner]

/-- `⌈n - t⌉ = n` pour `n` entier et `t ∈ ]0,1[`. -/
lemma ceil_intCast_sub {n : ℤ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ⌈(n : ℝ) - t⌉ = n := by
  rw [Int.ceil_eq_iff]; constructor <;> linarith [ht.1, ht.2]

/-- Arrondi d'un point d'une arête du triangle de référence. -/
noncomputable def edgeRound (s u t : ℝ) : ℤ := if s = 1 then ⌈u - t⌉ else ⌊u + t⌋

lemma gridPt_edge {k : ℕ} (hk : 0 < k) {c d : Sp 2} (hc : ∀ i, c i = 0 ∨ c i = 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hd : ∀ i, d i = 0 ∨ d i = s) (μ : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    gridPt (1 / (k : ℝ)) (c + μ • d) t = c + ((edgeRound s (k * μ) t : ℝ) / k) • d := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  funext i
  simp only [gridPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hci : ∃ n : ℤ, (k : ℝ) * c i = n := by
    rcases hc i with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨k, by simp [h]⟩
  obtain ⟨n, hn⟩ := hci
  have e : (c i + μ * d i) / (1 / (k : ℝ)) - t = (k * μ * d i - t) + (n : ℤ) := by
    rw [← hn]; field_simp; ring
  rw [e, Int.ceil_add_intCast]
  push_cast
  have hci' : c i = n / k := by field_simp; linarith
  rcases hd i with h0 | h1
  · rw [h0]
    simp only [mul_zero, zero_sub, mul_zero, add_zero]
    have : ⌈-t⌉ = 0 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ht.1, ht.2]
    rw [this, hci']; push_cast; field_simp; ring
  · rw [h1]
    rcases hs with rfl | rfl
    · simp only [edgeRound, if_true, mul_one]
      rw [hci']; field_simp; ring
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [edgeRound, if_neg hne, mul_neg, mul_one]
      have : ⌈-(k * μ) - t⌉ = -⌊k * μ + t⌋ := by
        rw [show -((k : ℝ) * μ) - t = -(k * μ + t) by ring, Int.ceil_neg]
      rw [this, hci']; push_cast; field_simp; ring

/-- Les deux arrondis `⌊u⌋` et `⌈u⌉` sont atteints. -/
lemma exists_edgeRound_eq {s : ℝ} (hs : s = 1 ∨ s = -1) (u : ℝ) {n : ℤ}
    (hn : n = ⌊u⌋ ∨ n = ⌈u⌉) : ∃ t ∈ Ioo (0 : ℝ) 1, edgeRound s u t = n := by
  by_cases hint : ∃ m : ℤ, u = m
  · obtain ⟨m, rfl⟩ := hint
    have hn' : n = m := by rcases hn with h | h <;> simp [h]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rcases hs with rfl | rfl
    · simp only [edgeRound, if_true, hn']
      exact ceil_intCast_sub ⟨by norm_num, by norm_num⟩
    · simp only [edgeRound, show (-1 : ℝ) ≠ 1 by norm_num, if_false, hn']
      rw [Int.floor_eq_iff]; constructor <;> norm_num
  · push Not at hint
    have hfr0 : 0 < Int.fract u := by
      rcases (Int.fract_nonneg u).lt_or_eq with h | h
      · exact h
      · exact absurd (by linarith [Int.floor_add_fract u]) (hint ⌊u⌋)
    have hfr1 := Int.fract_lt_one u
    have hceil : ⌈u⌉ = ⌊u⌋ + 1 := by
      rw [Int.ceil_eq_iff]; push_cast
      constructor <;> linarith [Int.floor_add_fract u]
    rcases hs with rfl | rfl
    · rcases hn with rfl | rfl
      · refine ⟨(Int.fract u + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [edgeRound, if_true]
        rw [Int.ceil_eq_iff]
        constructor <;> linarith [Int.floor_add_fract u]
      · refine ⟨Int.fract u / 2, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [edgeRound, if_true, hceil]
        rw [Int.ceil_eq_iff]; push_cast
        constructor <;> linarith [Int.floor_add_fract u]
    · simp only [edgeRound, show (-1 : ℝ) ≠ 1 by norm_num, if_false]
      rcases hn with rfl | rfl
      · refine ⟨(1 - Int.fract u) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [Int.floor_eq_iff]
        constructor <;> linarith [Int.floor_add_fract u]
      · refine ⟨(2 - Int.fract u) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hceil, Int.floor_eq_iff]; push_cast
        constructor <;> linarith [Int.floor_add_fract u]

/-- Si un simplexe de Kuhn contient un point `z = (1-μ) c_a + μ c_{a'}` d'une arête du triangle de
référence, il contient comme sommets les deux points de grille de l'arête qui encadrent `z`. -/
lemma edge_gridPoint_mem_kuhnVerts {k : ℕ} (hk : 0 < k) (p : RefIdx k) {a a' : Fin 3}
    (haa : a ≠ a') {μ : ℝ}
    (hz : (1 - μ) • refCorner a + μ • refCorner a' ∈ p.simplex) {n : ℤ}
    (hn : n = ⌊k * μ⌋ ∨ n = ⌈k * μ⌉) :
    (1 - n / (k : ℝ)) • refCorner a + (n / (k : ℝ)) • refCorner a' ∈
      kuhnVerts (1 / (k : ℝ)) p.corner p.1.2 := by
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  obtain ⟨s, hs, hd⟩ := refCorner_sub_sign haa
  obtain ⟨t, ht, htn⟩ := exists_edgeRound_eq hs (k * μ) hn
  have hz' : (1 - μ) • refCorner a + μ • refCorner a' =
      refCorner a + μ • (refCorner a' - refCorner a) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [RefIdx.simplex, kuhnSimplex_eq_kuhnClosed hk', hz'] at hz
  have := gridPt_mem_kuhnVerts hz ht.1 ht.2
  rw [gridPt_edge hk (refCorner_mem a) hs hd μ ht, htn] at this
  convert this using 1
  rw [smul_sub, sub_smul, one_smul]; abel

/-- Un sommet du triangle de référence contenu dans un simplexe de Kuhn en est un sommet. -/
lemma refCorner_mem_kuhnVerts {k : ℕ} (hk : 0 < k) (p : RefIdx k) {a : Fin 3}
    (hz : refCorner a ∈ p.simplex) : refCorner a ∈ kuhnVerts (1 / (k : ℝ)) p.corner p.1.2 := by
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  rw [RefIdx.simplex, kuhnSimplex_eq_kuhnClosed hk'] at hz
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := gridPt_mem_kuhnVerts hz ht.1 ht.2
  have hg : gridPt (1 / (k : ℝ)) (refCorner a) (1 / 2) = refCorner a := by
    have h0 := gridPt_edge hk (refCorner_mem a) (Or.inl rfl) (d := 0)
      (fun i => Or.inl rfl) 0 ht
    simpa using h0
  rwa [hg] at this

/-! ### Intérieurs -/

lemma interior_convexHull_pair (p q : Sp 2) : interior (convexHull ℝ ({p, q} : Set (Sp 2))) = ∅ := by
  by_contra h
  have hne := nonempty_iff_ne_empty.2 h
  rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull]
    at hne
  have hd := congrArg AffineSubspace.direction hne
  rw [direction_affineSpan, AffineSubspace.direction_top, vectorSpan_pair] at hd
  have h1 : Module.finrank ℝ (ℝ ∙ (p -ᵥ q)) ≤ 1 := by
    simpa using finrank_span_le_card ({p -ᵥ q} : Set (Sp 2))
  rw [hd, finrank_top, Module.finrank_fin_fun] at h1
  omega

lemma interior_convexHull_eq_empty_of_subset_pair {C : Set (Sp 2)} {p q : Sp 2}
    (h : C ⊆ {p, q}) : interior (convexHull ℝ C) = ∅ :=
  eq_empty_of_subset_empty ((interior_mono (convexHull_mono h)).trans
    (interior_convexHull_pair p q).subset)

lemma interior_closedTri_nonempty {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) :
    (interior (closedTri v)).Nonempty := by
  rw [closedTri, (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_convexHull]
  exact hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)

/-! ### Recollement des grilles de deux triangles voisins -/

lemma triMap_combo (v : Fin 3 → Sp 2) (μ : ℝ) (y y' : Sp 2) :
    triMap v ((1 - μ) • y + μ • y') = (1 - μ) • triMap v y + μ • triMap v y' := by
  simp only [triMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  module

/-- Un sommet de `V` contenu dans un triangle raffiné en est un sommet. -/
lemma vert_mem_range_refVert {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {k : ℕ}
    (hk : 0 < k) (p : RefIdx k) {a : Fin 3} (hx : v a ∈ closedTri (refVert v k p)) :
    v a ∈ range (refVert v k p) := by
  rw [closedTri_refVert] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [← triMap_refCorner v a] at hyx
  have := triMap_injective hv hyx
  subst this
  rw [range_refVert, ← triMap_refCorner v a]
  exact mem_image_of_mem _ (refCorner_mem_kuhnVerts hk p hy)

/-- Les points de grille d'une arête `[v_a, v_{a'}]` qui encadrent un point `x` d'un triangle
raffiné sont des sommets de ce triangle. -/
lemma edge_mem_range_refVert {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) {k : ℕ}
    (hk : 0 < k) (p : RefIdx k) {a a' : Fin 3} (haa : a ≠ a') {μ : ℝ}
    (hx : (1 - μ) • v a + μ • v a' ∈ closedTri (refVert v k p)) {n : ℤ}
    (hn : n = ⌊k * μ⌋ ∨ n = ⌈k * μ⌉) :
    (1 - n / (k : ℝ)) • v a + (n / (k : ℝ)) • v a' ∈ range (refVert v k p) := by
  rw [closedTri_refVert] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [← triMap_refCorner v a, ← triMap_refCorner v a', ← triMap_combo] at hyx
  have := triMap_injective hv hyx
  subst this
  rw [range_refVert, ← triMap_refCorner v a, ← triMap_refCorner v a', ← triMap_combo]
  exact mem_image_of_mem _ (edge_gridPoint_mem_kuhnVerts hk p haa hy hn)

/-- `x = (1-μ) u + μ w` appartient au segment joignant les deux points de grille qui
l'encadrent. -/
lemma mem_convexHull_gridPoints (u w : Sp 2) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    (1 - μ) • u + μ • w ∈ convexHull ℝ
      {(1 - (⌊k * μ⌋ : ℝ) / k) • u + ((⌊k * μ⌋ : ℝ) / k) • w,
        (1 - (⌈k * μ⌉ : ℝ) / k) • u + ((⌈k * μ⌉ : ℝ) / k) • w} := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [convexHull_pair, segment_eq_image']
  have hfl := Int.floor_le ((k : ℝ) * μ)
  have hce := Int.le_ceil ((k : ℝ) * μ)
  by_cases heq : (⌈(k : ℝ) * μ⌉ : ℝ) = ⌊(k : ℝ) * μ⌋
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have he : (⌊(k : ℝ) * μ⌋ : ℝ) = k * μ := le_antisymm hfl (heq ▸ hce)
    have hμ : μ = (⌊(k : ℝ) * μ⌋ : ℝ) / k := by
      rw [he]; field_simp
    simp only [zero_smul, add_zero]
    rw [← hμ]
  · have hc1 : (⌈(k : ℝ) * μ⌉ : ℝ) = ⌊(k : ℝ) * μ⌋ + 1 := by
      have h1 : ⌈(k : ℝ) * μ⌉ ≤ ⌊(k : ℝ) * μ⌋ + 1 := Int.ceil_le_floor_add_one _
      have h2 : ⌊(k : ℝ) * μ⌋ ≤ ⌈(k : ℝ) * μ⌉ := Int.floor_le_ceil _
      have h3 : ⌈(k : ℝ) * μ⌉ ≠ ⌊(k : ℝ) * μ⌋ := fun h => heq (by exact_mod_cast h)
      have : ⌈(k : ℝ) * μ⌉ = ⌊(k : ℝ) * μ⌋ + 1 := by omega
      exact_mod_cast this
    refine ⟨k * μ - ⌊(k : ℝ) * μ⌋, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hc1]
    match_scalars <;> field_simp <;> ring

/-- **Recollement** : deux triangles raffinés de triangles distincts d'un maillage régulier se
coupent suivant l'enveloppe convexe de leurs sommets communs. -/
theorem closedTri_refVert_inter_of_ne {n : ℕ} {vert : Fin n → Fin 3 → Sp 2}
    (hM : IsRegularMesh vert) {k : ℕ} (hk : 0 < k) {j l : Fin n} (hjl : j ≠ l)
    (p p' : RefIdx k) :
    closedTri (refVert (vert j) k p) ∩ closedTri (refVert (vert l) k p') =
      convexHull ℝ (range (refVert (vert j) k p) ∩ range (refVert (vert l) k p')) := by
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hx1, hx2⟩
  have hxj := closedTri_refVert_subset _ hk p hx1
  have hxl := closedTri_refVert_subset _ hk p' hx2
  have hface : x ∈ convexHull ℝ (range (vert j) ∩ range (vert l)) := by
    rw [← hM.face j l hjl]; exact ⟨hxj, hxl⟩
  have hinjj := (hM.nondeg j).injective
  have hinjl := (hM.nondeg l).injective
  set A := Finset.univ.filter (fun a : Fin 3 => vert j a ∈ range (vert l)) with hA
  have hC : range (vert j) ∩ range (vert l) = (vert j) '' (A : Set (Fin 3)) := by
    ext y
    simp only [mem_inter_iff, mem_range, mem_image, Finset.coe_filter, Finset.mem_univ,
      true_and, A]
    constructor
    · rintro ⟨⟨a, rfl⟩, hb⟩; exact ⟨a, hb, rfl⟩
    · rintro ⟨a, hb, rfl⟩; exact ⟨⟨a, rfl⟩, hb⟩
  rw [hC] at hface
  have hcard : A.card ≤ 3 := by simpa using Finset.card_le_univ A
  obtain h | h | h | h : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  · -- Pas de sommet commun.
    rw [Finset.card_eq_zero] at h
    simp [h] at hface
  · -- Un sommet commun.
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha] at hface
    simp only [Finset.coe_singleton, image_singleton, convexHull_singleton,
      mem_singleton_iff] at hface
    subst hface
    have haA : a ∈ A := by rw [ha]; exact Finset.mem_singleton_self a
    obtain ⟨b, hb⟩ : vert j a ∈ range (vert l) := (Finset.mem_filter.1 haA).2
    refine subset_convexHull ℝ _ ⟨vert_mem_range_refVert (hM.nondeg j) hk p hx1, ?_⟩
    rw [← hb] at hx2 ⊢
    exact vert_mem_range_refVert (hM.nondeg l) hk p' hx2
  · -- Une arête commune.
    obtain ⟨a, a', haa, ha⟩ := Finset.card_eq_two.1 h
    rw [ha] at hface
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
      convexHull_pair, segment_eq_image, mem_image] at hface
    obtain ⟨μ, -, rfl⟩ := hface
    have haA : a ∈ A := by rw [ha]; simp
    have ha'A : a' ∈ A := by rw [ha]; simp
    obtain ⟨b, hb⟩ : vert j a ∈ range (vert l) := (Finset.mem_filter.1 haA).2
    obtain ⟨b', hb'⟩ : vert j a' ∈ range (vert l) := (Finset.mem_filter.1 ha'A).2
    have hbb : b ≠ b' := fun e => haa (hinjj (by rw [← hb, ← hb', e]))
    refine convexHull_mono ?_ (mem_convexHull_gridPoints (vert j a) (vert j a') hk μ)
    intro y hy
    rcases hy with rfl | rfl
    · refine ⟨edge_mem_range_refVert (hM.nondeg j) hk p haa hx1 (Or.inl rfl), ?_⟩
      rw [← hb, ← hb'] at hx2 ⊢
      exact edge_mem_range_refVert (hM.nondeg l) hk p' hbb hx2 (Or.inl rfl)
    · refine ⟨edge_mem_range_refVert (hM.nondeg j) hk p haa hx1 (Or.inr rfl), ?_⟩
      rw [← hb, ← hb'] at hx2 ⊢
      exact edge_mem_range_refVert (hM.nondeg l) hk p' hbb hx2 (Or.inr rfl)
  · -- Trois sommets communs : impossible (intérieurs disjoints).
    exfalso
    have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using h)
    have hsub : range (vert j) ⊆ range (vert l) := by
      rintro _ ⟨a, rfl⟩
      have : a ∈ A := by rw [hAu]; exact Finset.mem_univ a
      exact (Finset.mem_filter.1 this).2
    have hint : interior (closedTri (vert j)) ⊆ interior (closedTri (vert l)) :=
      interior_mono (convexHull_mono hsub)
    obtain ⟨z, hz⟩ := interior_closedTri_nonempty (hM.nondeg j)
    exact Set.disjoint_left.1 (hM.disjoint hjl) hz (hint hz)

/-! ### Le maillage raffiné est régulier -/

lemma range_inter_subset_pair {u : Fin 3 → Sp 2} {T : Set (Sp 2)} {m : Fin 3} (hm : u m ∉ T) :
    range u ∩ T ⊆ {u (m + 1), u (m + 2)} := by
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  have him : i ≠ m := fun e => hm (e ▸ hi)
  fin_cases m <;> fin_cases i <;> simp_all

/-- Si deux triangles se coupent suivant l'enveloppe convexe de leurs sommets communs et n'ont
pas le même ensemble de sommets, leurs intérieurs sont disjoints. -/
lemma disjoint_interior_of_face {u u' : Fin 3 → Sp 2}
    (hface : closedTri u ∩ closedTri u' = convexHull ℝ (range u ∩ range u'))
    (hne : range u ≠ range u') :
    Disjoint (interior (closedTri u)) (interior (closedTri u')) := by
  rw [Set.disjoint_iff]
  rintro z ⟨hz, hz'⟩
  have hz2 : z ∈ interior (convexHull ℝ (range u ∩ range u')) := by
    rw [← hface, interior_inter]; exact ⟨hz, hz'⟩
  have hpair : ∃ q q' : Sp 2, range u ∩ range u' ⊆ {q, q'} := by
    by_cases h1 : range u ⊆ range u'
    · have h2 : ¬ range u' ⊆ range u := fun h2 => hne (Subset.antisymm h1 h2)
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_subset.1 h2
      exact ⟨_, _, (inter_comm _ _).subset.trans (range_inter_subset_pair hm)⟩
    · obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_subset.1 h1
      exact ⟨_, _, range_inter_subset_pair hm⟩
  obtain ⟨q, q', hqq⟩ := hpair
  rw [interior_convexHull_eq_empty_of_subset_pair hqq] at hz2
  exact hz2

lemma kuhnVertex_sum (h : ℝ) (κ : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) (m : Fin 3) :
    kuhnVertex h κ σ m 0 + kuhnVertex h κ σ m 1 = h * (κ 0 + κ 1 + (m : ℕ)) := by
  rcases perm_fin_two σ with rfl | rfl <;> fin_cases m <;>
    simp [kuhnVertex, Equiv.Perm.one_def, Equiv.symm_swap] <;> ring

lemma kuhnVertex_zero (h : ℝ) (κ : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) :
    kuhnVertex h κ σ 0 = fun i => h * κ i := by
  funext i; simp [kuhnVertex]

lemma kuhnVertex_one_apply (h : ℝ) (κ : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)) (i : Fin 2) :
    kuhnVertex h κ σ 1 i = h * (κ i + if i = σ 0 then 1 else 0) := by
  simp only [kuhnVertex]
  congr 2
  have : ((σ.symm i : Fin 2) : ℕ) < 1 ↔ i = σ 0 := by
    constructor
    · intro h1
      have : σ.symm i = 0 := Fin.ext (by omega)
      rw [← this, Equiv.apply_symm_apply]
    · rintro rfl; simp
  by_cases hi : i = σ 0
  · rw [if_pos (this.2 hi), if_pos hi]
  · rw [if_neg (fun h' => hi (this.1 h')), if_neg hi]

/-- Un simplexe de Kuhn du triangle de référence détermine son indice. -/
lemma RefIdx.eq_of_kuhnVerts_eq {k : ℕ} (hk : 0 < k) {p p' : RefIdx k}
    (h : kuhnVerts (1 / (k : ℝ)) p.corner p.1.2 = kuhnVerts (1 / (k : ℝ)) p'.corner p'.1.2) :
    p = p' := by
  have hk' : (1 / (k : ℝ)) ≠ 0 := by positivity
  set hh := 1 / (k : ℝ)
  have mem : ∀ {q q' : RefIdx k}, kuhnVerts hh q.corner q.1.2 = kuhnVerts hh q'.corner q'.1.2 →
      ∀ m : Fin 3, ∃ m' : Fin 3, kuhnVertex hh q.corner q.1.2 m = kuhnVertex hh q'.corner q'.1.2 m' := by
    intro q q' hq m
    have : kuhnVertex hh q.corner q.1.2 m ∈ kuhnVerts hh q'.corner q'.1.2 := by
      rw [← hq]; exact ⟨m, rfl⟩
    obtain ⟨m', hm'⟩ := this
    exact ⟨m', hm'.symm⟩
  have sumeq : ∀ {q q' : RefIdx k} {m m' : Fin 3},
      kuhnVertex hh q.corner q.1.2 m = kuhnVertex hh q'.corner q'.1.2 m' →
      (q.corner 0 + q.corner 1 + (m : ℕ) : ℝ) = q'.corner 0 + q'.corner 1 + (m' : ℕ) := by
    intro q q' m m' he
    have := congrArg (fun v : Sp 2 => v 0 + v 1) he
    simp only [kuhnVertex_sum] at this
    exact mul_left_cancel₀ hk' this
  obtain ⟨m1, hm1⟩ := mem h 0
  obtain ⟨m2, hm2⟩ := mem h.symm 0
  have e1 := sumeq hm1
  have e2 := sumeq hm2
  have hm10 : (m1 : ℕ) = 0 := by
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at e1 e2
    have : ((m1 : ℕ) : ℝ) + (m2 : ℕ) = 0 := by linarith
    have h0 : ((m1 : ℕ) : ℝ) = 0 := by
      have := Nat.cast_nonneg (α := ℝ) (m1 : ℕ); have := Nat.cast_nonneg (α := ℝ) (m2 : ℕ)
      linarith
    exact_mod_cast h0
  have hm1' : m1 = 0 := Fin.ext hm10
  rw [hm1'] at hm1
  simp only [Fin.val_zero] at hm1
  rw [kuhnVertex_zero, kuhnVertex_zero] at hm1
  have hcorner : p.corner = p'.corner := by
    funext i
    have := congrFun hm1 i
    exact_mod_cast mul_left_cancel₀ hk' this
  obtain ⟨m3, hm3⟩ := mem h 1
  have e3 := sumeq hm3
  rw [hcorner] at e3
  have hm3' : m3 = 1 := by
    apply Fin.ext
    have : ((m3 : ℕ) : ℝ) = 1 := by simp at e3; linarith
    exact_mod_cast this
  rw [hm3', hcorner] at hm3
  simp only [Fin.val_one] at hm3
  have hσ0 : p.1.2 0 = p'.1.2 0 := by
    have h0 := congrFun hm3 (p.1.2 0)
    rw [kuhnVertex_one_apply, kuhnVertex_one_apply, if_pos rfl] at h0
    by_contra hne
    rw [if_neg hne] at h0
    have := mul_left_cancel₀ hk' h0
    linarith
  have hσ : p.1.2 = p'.1.2 := by
    rcases perm_fin_two p.1.2 with h1 | h1 <;> rcases perm_fin_two p'.1.2 with h2 | h2 <;>
      rw [h1, h2] at hσ0 ⊢ <;> simp_all
  obtain ⟨⟨⟨κ0, κ1⟩, σ⟩, _⟩ := p
  obtain ⟨⟨⟨κ0', κ1'⟩, σ'⟩, _⟩ := p'
  have c0 := congrFun hcorner 0
  have c1 := congrFun hcorner 1
  simp only [RefIdx.corner, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at c0 c1
  simp only at hσ
  subst hσ
  have : κ0 = κ0' := Fin.ext c0
  have : κ1 = κ1' := Fin.ext c1
  subst κ0' κ1'
  rfl

/-- Sommets du maillage raffiné (indexé par `Fin n × RefIdx k`). -/
noncomputable def refMeshVert {n : ℕ} (vert : Fin n → Fin 3 → Sp 2) (k : ℕ) :
    Fin n × RefIdx k → Fin 3 → Sp 2 := fun q => refVert (vert q.1) k q.2

lemma refMesh_face {n : ℕ} {vert : Fin n → Fin 3 → Sp 2} (hM : IsRegularMesh vert) {k : ℕ}
    (hk : 0 < k) (q q' : Fin n × RefIdx k) :
    closedTri (refMeshVert vert k q) ∩ closedTri (refMeshVert vert k q') =
      convexHull ℝ (range (refMeshVert vert k q) ∩ range (refMeshVert vert k q')) := by
  obtain ⟨j, p⟩ := q
  obtain ⟨l, p'⟩ := q'
  by_cases hjl : j = l
  · subst hjl; exact closedTri_refVert_inter (hM.nondeg j) hk p p'
  · exact closedTri_refVert_inter_of_ne hM hk hjl p p'

lemma refMesh_range_ne {n : ℕ} {vert : Fin n → Fin 3 → Sp 2} (hM : IsRegularMesh vert) {k : ℕ}
    (hk : 0 < k) {q q' : Fin n × RefIdx k} (hqq : q ≠ q') :
    range (refMeshVert vert k q) ≠ range (refMeshVert vert k q') := by
  obtain ⟨j, p⟩ := q
  obtain ⟨l, p'⟩ := q'
  intro hr
  by_cases hjl : j = l
  · subst hjl
    have hpp : p ≠ p' := fun e => hqq (by rw [e])
    simp only [refMeshVert, range_refVert] at hr
    exact hpp (RefIdx.eq_of_kuhnVerts_eq hk
      ((image_injective.2 (triMap_injective (hM.nondeg j))) hr))
  · have hT : closedTri (refMeshVert vert k (j, p)) = closedTri (refMeshVert vert k (l, p')) := by
      simp only [closedTri, hr]
    obtain ⟨z, hz⟩ := interior_closedTri_nonempty (affineIndependent_refVert (hM.nondeg j) hk p)
    have hzj : z ∈ interior (closedTri (vert j)) :=
      interior_mono (closedTri_refVert_subset _ hk p) hz
    have hz' : z ∈ interior (closedTri (refVert (vert l) k p')) := by
      have := hz; simp only [refMeshVert] at hT; rwa [hT] at this
    have hzl : z ∈ interior (closedTri (vert l)) :=
      interior_mono (closedTri_refVert_subset _ hk p') hz'
    exact Set.disjoint_left.1 (hM.disjoint hjl) hzj hzl

/-- **Le maillage raffiné est régulier.** -/
theorem isRegularMesh_refine {n : ℕ} {vert : Fin n → Fin 3 → Sp 2} (hM : IsRegularMesh vert)
    {k : ℕ} (hk : 0 < k) :
    IsRegularMesh (fun i : Fin (Fintype.card (Fin n × RefIdx k)) =>
      refMeshVert vert k ((Fintype.equivFin _).symm i)) := by
  set e := (Fintype.equivFin (Fin n × RefIdx k)).symm
  refine ⟨fun i => affineIndependent_refVert (hM.nondeg _) hk _, fun i i' hii => ?_,
    fun i i' hii => refMesh_face hM hk _ _⟩
  have hne : e i ≠ e i' := fun h => hii (e.injective h)
  exact disjoint_interior_of_face (refMesh_face hM hk _ _) (refMesh_range_ne hM hk hne)

/-- Le maillage raffiné recouvre la même réunion de triangles. -/
lemma iUnion_refMesh {n : ℕ} (vert : Fin n → Fin 3 → Sp 2) {k : ℕ} (hk : 0 < k) :
    (⋃ i : Fin (Fintype.card (Fin n × RefIdx k)),
      closedTri (refMeshVert vert k ((Fintype.equivFin _).symm i))) = ⋃ j, closedTri (vert j) := by
  apply Subset.antisymm
  · refine iUnion_subset fun i => ?_
    exact (closedTri_refVert_subset _ hk _).trans
      (subset_iUnion (fun j => closedTri (vert j)) _)
  · refine iUnion_subset fun j => ?_
    intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.1 (closedTri_subset_iUnion_refVert (vert j) hk hx)
    refine mem_iUnion.2 ⟨Fintype.equivFin _ (j, p), ?_⟩
    simpa [refMeshVert] using hp

end Sec3

end Det3D2D
