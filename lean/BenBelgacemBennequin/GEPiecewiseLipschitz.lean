import BenBelgacemBennequin.GEImmersion
import BenBelgacemBennequin.MeshJacobian

/-!
# Piecewise affine maps close to a linear map are injective

A continuous map which is affine on each of finitely many closed convex sets
covering a convex set `U`, with linear parts within `c` of a fixed linear map
`L`, differs from `L` by a `c`-Lipschitz map on `U` (one-sided mean value
inequality along segments). If `m ‖z‖ ≤ ‖L z‖` with `c < m`, it is injective on
`U`. This is the local injectivity mechanism of Proposition ElementsFinisProp.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric

noncomputable section

/-- A positive Jacobian forces injectivity. -/
theorem injective_of_jacobian2Linear_pos {A : E2 →L[ℝ] E3} (hA : 0 < jacobian2Linear A) :
    Function.Injective A := by
  have hc : cross (A (basisVector 0)) (A (basisVector 1)) ≠ 0 := by
    intro h0; simp [jacobian2Linear, h0] at hA
  intro x y hxy
  set v := x - y
  have hv : A v = 0 := by simp [v, hxy]
  have hexp := plane_vector_expansion v
  have hAv : v 0 • A (basisVector 0) + v 1 • A (basisVector 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hexp, hv]
  have h0 : v 0 • cross (A (basisVector 0)) (A (basisVector 1)) = 0 := by
    have : cross (v 0 • A (basisVector 0) + v 1 • A (basisVector 1)) (A (basisVector 1)) = 0 := by
      rw [hAv]; simp
    simpa using this
  have h1 : v 1 • cross (A (basisVector 0)) (A (basisVector 1)) = 0 := by
    have : cross (A (basisVector 0)) (v 0 • A (basisVector 0) + v 1 • A (basisVector 1)) = 0 := by
      rw [hAv]; simp
    simpa using this
  have hv0 : v 0 = 0 := (smul_eq_zero.mp h0).resolve_right hc
  have hv1 : v 1 = 0 := (smul_eq_zero.mp h1).resolve_right hc
  have : v = 0 := by rw [hexp, hv0, hv1]; simp
  exact sub_eq_zero.mp this

variable {n : ℕ} {T : Fin n → Set E2}

/-- Along a ray, some closed convex piece contains an initial segment. -/
theorem exists_piece_initial_segment (hTc : ∀ i, IsClosed (T i)) (hTv : ∀ i, Convex ℝ (T i))
    {x v : E2} {t : ℝ} (ht : t < 1)
    (hcov : ∀ s ∈ Icc t 1, x + s • v ∈ ⋃ i, T i) :
    ∃ i, ∃ ε > 0, ∀ s ∈ Icc t (t + ε), x + s • v ∈ T i := by
  by_contra hcon
  push Not at hcon
  set S : Fin n → Set ℝ := fun i => (fun s : ℝ => x + s • v) ⁻¹' T i
  have hcontS : Continuous fun s : ℝ => x + s • v := by fun_prop
  have hSc : ∀ i, IsClosed (S i) := fun i => (hTc i).preimage hcontS
  have hgap : ∀ i, ∃ ε > 0, ∀ s ∈ Ioo t (t + ε), s ∉ S i := by
    intro i
    by_cases hti : t ∈ S i
    · refine ⟨1, one_pos, fun s hs hsS => ?_⟩
      obtain ⟨s', hs', hs'T⟩ := hcon i (s - t) (by linarith [hs.1])
      apply hs'T
      have hseg : s' ∈ segment ℝ t s := by
        rw [segment_eq_Icc (by linarith [hs.1])]
        exact ⟨hs'.1, by linarith [hs'.2]⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
      have := hTv i hti hsS ha hb hab
      convert this using 1
      simp only [smul_eq_mul, smul_add, smul_smul]
      rw [show a • x + (a * t) • v + (b • x + (b * s) • v) =
          (a + b) • x + ((a * t) • v + (b * s) • v) by rw [add_smul]; abel, hab, one_smul,
        add_smul]
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hSc i).isOpen_compl t hti
      refine ⟨ε, hε, fun s hs hsS => ?_⟩
      apply hball _ hsS
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs.1], hs.2⟩
  choose ε hε hεS using hgap
  have hn : Nonempty (Fin n) := by
    obtain ⟨_, hi⟩ := mem_iUnion.mp (hcov t ⟨le_rfl, ht.le⟩)
    exact ⟨‹Fin n›⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
  set δ := min (ε i₀) (1 - t)
  have hδ : 0 < δ := lt_min (hε i₀) (by linarith)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (t + δ / 2)
    ⟨by linarith, by linarith [min_le_right (ε i₀) (1 - t)]⟩)
  exact hεS i (t + δ / 2) ⟨by linarith,
    by linarith [min_le_left (ε i₀) (1 - t), hi₀ i (Finset.mem_univ _)]⟩ hi

/-- **Piecewise affine perturbation of a linear map is Lipschitz.** -/
theorem norm_sub_linear_le_of_piecewise_affine (hTc : ∀ i, IsClosed (T i))
    (hTv : ∀ i, Convex ℝ (T i)) {U : Set E2} (hU : Convex ℝ U)
    (hUT : U ⊆ ⋃ i, T i) {g : E2 → E3} (hg : Continuous g)
    {A : Fin n → E2 →L[ℝ] E3} {b : Fin n → E3} (haff : ∀ i x, x ∈ T i → g x = A i x + b i)
    {L : E2 →L[ℝ] E3} {c : ℝ} (hc : ∀ i, (T i ∩ U).Nonempty → ‖A i - L‖ ≤ c)
    {x y : E2} (hx : x ∈ U) (hy : y ∈ U) :
    ‖(g y - L y) - (g x - L x)‖ ≤ c * ‖y - x‖ := by
  set v := y - x
  set φ : ℝ → E3 := fun s => g (x + s • v) - L (x + s • v)
  have hmemU : ∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∈ U := by
    intro s hs
    have := hU.add_smul_sub_mem hx hy hs
    simpa [v] using this
  have hcov : ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Icc t 1, x + s • v ∈ ⋃ i, T i :=
    fun t ht s hs => hUT (hmemU s ⟨ht.1.trans hs.1, hs.2⟩)
  haveI : Nonempty (Fin n) := by
    obtain ⟨i, -⟩ := mem_iUnion.mp (hUT hx); exact ⟨i⟩
  choose! I ε hε hIε using fun t (ht : t ∈ Ico (0 : ℝ) 1) =>
    exists_piece_initial_segment hTc hTv ht.2 (hcov t ht)
  have hφc : ContinuousOn φ (Icc 0 1) := by
    apply Continuous.continuousOn
    have : Continuous fun s : ℝ => x + s • v := by fun_prop
    exact (hg.comp this).sub (L.continuous.comp this)
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt φ ((A (I t) - L) v) (Ici t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => (A (I t) - L) x + b (I t) + s • (A (I t) - L) v)
        ((A (I t) - L) v) t := by
      simpa using (hasDerivAt_id t).smul_const ((A (I t) - L) v) |>.const_add
        ((A (I t) - L) x + b (I t))
    refine hlin.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE (show t < t + ε t from by linarith [hε t ht])]
        with s hs
      simp only [φ]
      rw [haff (I t) _ (hIε t ht s hs)]
      simp only [map_add, map_smul, ContinuousLinearMap.sub_apply]
      module
    · simp only [φ]
      rw [haff (I t) _ (hIε t ht t ⟨le_rfl, by linarith [hε t ht]⟩)]
      simp only [map_add, map_smul, ContinuousLinearMap.sub_apply]
      module
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(A (I t) - L) v‖ ≤ c * ‖v‖ := by
    intro t ht
    have hne : (T (I t) ∩ U).Nonempty :=
      ⟨x + t • v, hIε t ht t ⟨le_rfl, by linarith [hε t ht]⟩, hmemU t ⟨ht.1, ht.2.le⟩⟩
    exact ((A (I t) - L).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hc _ hne) (norm_nonneg _))
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hφc hderiv hbound 1
    ⟨zero_le_one, le_rfl⟩
  simpa [φ, v] using this

/-- **Injectivity of a piecewise affine perturbation of an injective linear map.** -/
theorem injOn_of_piecewise_affine (hTc : ∀ i, IsClosed (T i))
    (hTv : ∀ i, Convex ℝ (T i)) {U : Set E2} (hU : Convex ℝ U)
    (hUT : U ⊆ ⋃ i, T i) {g : E2 → E3} (hg : Continuous g)
    {A : Fin n → E2 →L[ℝ] E3} {b : Fin n → E3} (haff : ∀ i x, x ∈ T i → g x = A i x + b i)
    {L : E2 →L[ℝ] E3} {c m : ℝ} (hc : ∀ i, (T i ∩ U).Nonempty → ‖A i - L‖ ≤ c)
    (hm : ∀ z, m * ‖z‖ ≤ ‖L z‖) (hcm : c < m) : InjOn g U := by
  intro x hx y hy hxy
  by_contra hne
  have h := norm_sub_linear_le_of_piecewise_affine hTc hTv hU hUT hg haff hc hx hy
  rw [hxy] at h
  have h' : ‖L (y - x)‖ ≤ c * ‖y - x‖ := by
    have : (g y - L y) - (g y - L x) = -(L (y - x)) := by simp [map_sub]
    rw [this, norm_neg] at h; exact h
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have := hm (y - x)
  nlinarith

end

end BenBelgacemBennequin
