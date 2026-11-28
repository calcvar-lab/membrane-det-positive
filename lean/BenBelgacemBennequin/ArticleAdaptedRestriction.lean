import BenBelgacemBennequin.ArticleConformingMesh
import BenBelgacemBennequin.ArticleInjectivityScale
import BenBelgacemBennequin.ArticleRefinement

/-! Restrict an article mesh to cells meeting a chosen open set, then attach
the cell injectivity patches obtained from an adapted refinement scale. -/
namespace BenBelgacemBennequin

open Set Homogenization

noncomputable section

/-- Retaining precisely the cells meeting `W` preserves the article mesh
structure and makes `W` its covered neighborhood. The optional data `P`
records an injectivity patch for each retained cell. -/
theorem ArticleConformingMesh.restrict_to_open_with_patches
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (W : Set E2) (hWopen : IsOpen W)
    (hKW : toSp2.symm '' closure Ω ⊆ W)
    (hWsub : W ⊆ M.neighborhood)
    (P : ∀ i : Fin n, (M.triangle i ∩ W).Nonempty →
      ∃ U : Set E2, IsOpen U ∧ InjOn M.φ U ∧ M.triangle i ⊆ U) :
    ∃ (n' : ℕ) (R : ArticleConformingMesh n' m Ω)
      (Q : ArticleInjectivityPatches R),
      R.neighborhood = W ∧ R.φ = M.φ ∧
      (∀ i : Fin n', ∃ j : Fin n, R.triangle i ⊆ M.triangle j ∧
        R.linearPart i = M.linearPart j ∧ R.offset i = M.offset j) := by
  classical
  let ι := {i : Fin n // (M.triangle i ∩ W).Nonempty}
  letI : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let R : ArticleConformingMesh (Fintype.card ι) m Ω := {
    position := M.position
    position_injective := M.position_injective
    cells := fun i => M.cells (e.symm i).1
    cells_card := fun i => M.cells_card (e.symm i).1
    triangle := fun i => M.triangle (e.symm i).1
    triangle_eq_hull := fun i => M.triangle_eq_hull (e.symm i).1
    triangle_contains_ball := fun i => M.triangle_contains_ball (e.symm i).1
    conforming := fun i j hij => M.conforming (e.symm i).1 (e.symm j).1 (by
      intro h
      apply hij
      exact e.symm.injective (Subtype.ext h))
    φ := M.φ
    φ_cont := M.φ_cont
    linearPart := fun i => M.linearPart (e.symm i).1
    offset := fun i => M.offset (e.symm i).1
    affine_on_cell := fun i x hx => M.affine_on_cell (e.symm i).1 x hx
    neighborhood := W
    neighborhood_open := hWopen
    closure_in_neighborhood := hKW
    neighborhood_covered := by
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (M.neighborhood_covered (hWsub hx))
      let j' : ι := ⟨j, ⟨x, hj, hx⟩⟩
      have hj' : x ∈ M.triangle (e.symm (e j')).1 := by
        rw [Equiv.symm_apply_apply]
        exact hj
      exact Set.mem_iUnion.mpr ⟨e j', hj'⟩ }
  let Q : ArticleInjectivityPatches R := {
    patch := fun i => Classical.choose (P (e.symm i).1 (e.symm i).2)
    patch_open := fun i => (Classical.choose_spec (P (e.symm i).1 (e.symm i).2)).1
    triangle_subset := fun i => (Classical.choose_spec (P (e.symm i).1 (e.symm i).2)).2.2
    locally_injective := fun i => (Classical.choose_spec (P (e.symm i).1 (e.symm i).2)).2.1 }
  exact ⟨Fintype.card ι, R, Q, rfl, rfl,
    fun i => ⟨(e.symm i).1, fun x hx => hx, rfl, rfl⟩⟩

/-- If every cell meeting a neighborhood of the compact domain closure is
small enough to fit in a local injectivity patch, the retained mesh has the
open patches required by the affine smoothing interface. -/
theorem ArticleConformingMesh.exists_restricted_adapted_mesh
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (W : Set E2) (hWopen : IsOpen W)
    (hKW : toSp2.symm '' closure Ω ⊆ W)
    (hWsub : W ⊆ M.neighborhood)
    (hpatch : ∀ i : Fin n, (M.triangle i ∩ W).Nonempty →
      ∃ U : Set E2, IsOpen U ∧ InjOn M.φ U ∧ M.triangle i ⊆ U) :
    ∃ (n' : ℕ) (R : ArticleConformingMesh n' m Ω)
      (Q : ArticleInjectivityPatches R),
      R.neighborhood = W ∧ R.φ = M.φ := by
  obtain ⟨n', R, Q, hW, hφ, _⟩ :=
    M.restrict_to_open_with_patches W hWopen hKW hWsub hpatch
  exact ⟨n', R, Q, hW, hφ⟩

/-- Pointwise local injectivity on a compact set gives patches for every cell
meeting a sufficiently thin open neighborhood of that set, provided the
refined mesh cells have small diameter. -/
theorem ArticleConformingMesh.exists_thickened_cell_patches
    {n m : ℕ} {Ω : Set (Sp 2)} (R : ArticleConformingMesh n m Ω)
    {K : Set E2}
    (hKneigh : K ⊆ R.neighborhood)
    {dmesh : ℝ}
    (hdiam : ∀ i x y, x ∈ R.triangle i → y ∈ R.triangle i →
      dist x y ≤ dmesh)
    (hsmall : ∃ r : ℝ, 0 < r ∧ dmesh < r / 2 ∧
      ∀ y ∈ K, InjOn R.φ (Metric.ball y r)) :
    ∃ W : Set E2, IsOpen W ∧ K ⊆ W ∧ W ⊆ R.neighborhood ∧
      ∀ i : Fin n, (R.triangle i ∩ W).Nonempty →
        ∃ U : Set E2, IsOpen U ∧ InjOn R.φ U ∧ R.triangle i ⊆ U := by
  obtain ⟨r, hr, hdsmall, hinj⟩ := hsmall
  let W : Set E2 := R.neighborhood ∩ ⋃ y : K, Metric.ball (y : E2) (r / 4)
  have hWopen : IsOpen W := by
    apply R.neighborhood_open.inter
    exact isOpen_iUnion fun y => Metric.isOpen_ball
  have hKW : K ⊆ W := by
    intro y hy
    refine ⟨hKneigh hy, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩⟩
    exact Metric.mem_ball_self (by linarith)
  refine ⟨W, hWopen, hKW, fun x hx => hx.1, ?_⟩
  intro i hi
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hyx⟩ := Set.mem_iUnion.mp hx.2.2
  have hyK : (y : E2) ∈ K := y.property
  refine ⟨Metric.ball (y : E2) r, Metric.isOpen_ball, hinj y hyK, ?_⟩
  intro z hz
  apply Metric.mem_ball.mpr
  have hxclose : dist (y : E2) x < r / 4 := by
    simpa [Metric.mem_ball, dist_comm] using hyx
  have hxz : dist x z ≤ dmesh := hdiam i x z hx.1 hz
  have hyz : dist (y : E2) z ≤ dist (y : E2) x + dist x z := dist_triangle _ _ _
  have hyz_lt : dist (y : E2) z < r := by linarith
  simpa [dist_comm] using hyz_lt

/-- Starting from the article's pointwise local-injectivity assumption, the
explicit refinement family supplies a level and an open restriction whose
retained cells all carry injectivity patches. The returned cells retain their
original affine formulas. -/
theorem ArticleConformingMesh.exists_refined_restricted_patches
    {n m : ℕ} {Ω : Set (Sp 2)} (M : ArticleConformingMesh n m Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hinj : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      InjOn M.φ (Metric.ball (toSp2.symm x) r)) :
    ∃ (n' m' : ℕ) (R : ArticleConformingMesh n' m' Ω)
      (Q : ArticleInjectivityPatches R) (W : Set E2),
      IsOpen W ∧ toSp2.symm '' closure Ω ⊆ W ∧
      W ⊆ M.neighborhood ∧ R.neighborhood = W ∧ R.φ = M.φ ∧
      (∀ i', ∃ i, R.triangle i' ⊆ M.triangle i ∧
        R.linearPart i' = M.linearPart i ∧ R.offset i' = M.offset i) := by
  classical
  let K : Set E2 := toSp2.symm '' closure Ω
  have hpre : IsCompact (toSp2.toHomeomorph ⁻¹' closure Ω) :=
    toSp2.toHomeomorph.isCompact_preimage.mpr hΩb.isCompact_closure
  have hK : IsCompact K := by
    rw [show K = toSp2.toHomeomorph ⁻¹' closure Ω by
      ext y
      change (∃ x ∈ closure Ω, toSp2.symm x = y) ↔ toSp2 y ∈ closure Ω
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨toSp2 y, hy, by simp⟩]
    exact hpre
  have hlocK : ∀ y ∈ K, ∃ r : ℝ, 0 < r ∧ InjOn M.φ (Metric.ball y r) := by
    rintro y ⟨x, hx, rfl⟩
    exact hinj x hx
  obtain ⟨r, hr, hinjK⟩ := exists_uniform_vertex_injectivity_radius hK (by
    intro y hy
    obtain ⟨s, hs, hs_inj⟩ := hlocK y hy
    exact ⟨Metric.ball y s, Metric.isOpen_ball, Metric.mem_ball_self hs, hs_inj⟩)
  obtain ⟨D, hD, href⟩ := M.exists_refinement
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D / r)
  have hNpos : 0 < N := by
    by_contra h
    have hNzero : N = 0 := Nat.eq_zero_of_not_pos h
    subst N
    norm_num at hN
    have : 0 ≤ 2 * D / r := div_nonneg (by positivity) hr.le
    linarith
  have hNreal : 2 * D / r < (N : ℝ) := hN
  have hDN : D / N < r / 2 := by
    have hNc : 0 < (N : ℝ) := by exact_mod_cast hNpos
    have hscaled : 2 * D < (N : ℝ) * r := (div_lt_iff₀ hr).mp hNreal
    rw [div_lt_iff₀ hNc]
    nlinarith [hscaled]
  obtain ⟨n₀, m₀, R₀, hφ₀, hnbhd₀, hunion₀, hcells₀, hdiam₀⟩ := href N hNpos
  have hKneigh : K ⊆ R₀.neighborhood := by
    rw [hnbhd₀]
    exact M.closure_in_neighborhood
  have hsmall : ∃ s : ℝ, 0 < s ∧ D / N < s / 2 ∧
      ∀ y ∈ K, InjOn R₀.φ (Metric.ball y s) := by
    refine ⟨r, hr, hDN, ?_⟩
    intro y hy
    rw [hφ₀]
    exact hinjK y hy
  have hdiam : ∀ i x y, x ∈ R₀.triangle i → y ∈ R₀.triangle i →
      dist x y ≤ D / N := hdiam₀
  obtain ⟨W, hWopen, hKW, hWsub, hpatch⟩ := R₀.exists_thickened_cell_patches
    hKneigh hdiam hsmall
  obtain ⟨n₁, R₁, Q, hRnbhd, hRφ, hsubcells⟩ := R₀.restrict_to_open_with_patches
    W hWopen (by simpa [K] using hKW) hWsub hpatch
  refine ⟨n₁, m₀, R₁, Q, W, hWopen, ?_, ?_, hRnbhd, ?_, ?_⟩
  · simpa [K] using hKW
  · rw [hnbhd₀] at hWsub
    exact hWsub
  · rw [hRφ, hφ₀]
  · intro i'
    obtain ⟨j', hj'⟩ := hsubcells i'
    obtain ⟨i, hcell, hlin, hoff⟩ := hcells₀ j'
    exact ⟨i, hj'.1.trans hcell, hj'.2.1.trans hlin, hj'.2.2.trans hoff⟩

end

end BenBelgacemBennequin
