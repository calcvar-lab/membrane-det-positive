/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Lemme 3.12, outils pour l'étape de lamination sur un élément de `Aff^reg_li`.
-/
import Det3D2D.Section3.LamGlobal

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {N : ℕ} {vert : Fin N → Fin 3 → Sp 2}

/-- Partition (à un ensemble négligeable près) de `S ⊆ ⋃ V_j` par les `S ∩ int V_j`. -/
theorem lintegral_eq_sum_interior (hM : IsRegularMesh vert) {S : Set (Sp 2)}
    (hS : MeasurableSet S) (hcov : S ⊆ ⋃ j, closedTri (vert j)) (h : Sp 2 → ℝ≥0∞) :
    ∫⁻ x in S, h x = ∑ j, ∫⁻ x in S ∩ interior (closedTri (vert j)), h x := by
  have hae : S =ᵐ[volume] ⋃ j, S ∩ interior (closedTri (vert j)) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (t := ⋃ j, frontier (closedTri (vert j))) (fun x hx => ?_)
        (measure_iUnion_null fun j => (convex_convexHull ℝ _).addHaar_frontier _)
      obtain ⟨hxS, hxn⟩ := hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hxS)
      refine mem_iUnion.2 ⟨j, subset_closure hj, fun hint => hxn ?_⟩
      exact mem_iUnion.2 ⟨j, hxS, hint⟩
    · rw [sdiff_eq_empty.2 (iUnion_subset fun j => inter_subset_left), measure_empty]
  rw [setLIntegral_congr hae, lintegral_iUnion (fun j => hS.inter isOpen_interior.measurableSet),
    tsum_fintype]
  intro j l hjl
  exact Disjoint.mono inter_subset_right inter_subset_right (hM.disjoint hjl)

/-- Si `ψ` est localement injective sur `E` et nulle hors des triangles, alors `E ⊆ ⋃ V_j`. -/
lemma subset_iUnion_of_locInjOn {ψ : Sp 2 → Tgt 3} {E : Set (Sp 2)} (hinj : LocInjOn ψ E)
    (hψ0 : ∀ x ∉ ⋃ j, closedTri (vert j), ψ x = 0) : E ⊆ ⋃ j, closedTri (vert j) := by
  intro x hxE
  by_contra hx
  have hclosed : IsClosed (⋃ j, closedTri (vert j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_closedTri (vert j)).isClosed
  obtain ⟨ρ, hρ, hρinj⟩ := hinj x hxE
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl x hx
  set s := min ρ r / 2
  have hs : 0 < s := by positivity
  set y : Sp 2 := x + Pi.single 0 s
  have hxy : dist y x = s := by
    rw [dist_eq_norm, show y - x = Pi.single 0 s by simp [y], Pi.norm_single,
      Real.norm_eq_abs, abs_of_pos hs]
  have hs' : s = min ρ r / 2 := rfl
  have hm := lt_min hρ hr
  have hy1 : y ∈ Metric.ball x ρ := by
    rw [Metric.mem_ball, hxy]; linarith [min_le_left ρ r]
  have hy2 : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, hxy]; linarith [min_le_right ρ r]
  have := hρinj (Metric.mem_ball_self hρ) hy1
    (by rw [hψ0 x hx, hψ0 y (hball hy2)])
  have h0 : (Pi.single 0 s : Sp 2) = 0 := by
    have : y - x = 0 := by rw [← this, sub_self]
    simpa [y] using this
  have := congrFun h0 0
  simp at this
  linarith

/-- Si `ξ` est injective, `ξ₁ ∧ ξ₂ ≠ 0`. -/
lemma wedge_ne_zero_of_injective {ξ : M32} (hξ : Function.Injective ξ) : wedge ξ ≠ 0 := by
  rw [wedge, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  intro s t hst
  have : ξ ![s, t] = 0 := by
    rw [apply_eq_col]; simpa using hst
  have h0 := hξ (this.trans (map_zero ξ).symm)
  exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩

/-- Si `ψ = c + ξ ·` sur un ouvert `U` et `ψ` est injective sur une boule centrée en `x ∈ U`,
alors `ξ` est injective. -/
lemma injective_of_injOn_affine {ψ : Sp 2 → Tgt 3} {U : Set (Sp 2)} (hU : IsOpen U) {c : Tgt 3}
    {ξ : M32} (hψ : ∀ y ∈ U, ψ y = c + ξ y) {x : Sp 2} (hx : x ∈ U) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : InjOn ψ (Metric.ball x ρ)) : Function.Injective ξ := by
  suffices H : ∀ y, ξ y = 0 → y = 0 by
    intro y y' hyy
    exact sub_eq_zero.1 (H _ (by rw [map_sub, hyy, sub_self]))
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  by_contra hy0
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set s := min ρ r / (2 * ‖y‖)
  have hs : 0 < s := by positivity
  have hdist : dist (x + s • y) x = min ρ r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    simp only [s]
    field_simp
  have h1 : x + s • y ∈ Metric.ball x ρ := by
    rw [Metric.mem_ball, hdist]; linarith [min_le_left ρ r, lt_min hρ hr]
  have h2 : x + s • y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, hdist]; linarith [min_le_right ρ r, lt_min hρ hr]
  have heq : ψ x = ψ (x + s • y) := by
    rw [hψ x hx, hψ _ (hball h2), map_add, map_smul]
    have : ξ y = 0 := hy
    simp [this]
  have := hinj (Metric.mem_ball_self hρ) h1 heq
  have : s • y = 0 := by
    have h := congrArg (fun z => z - x) this
    simpa using h.symm
  rcases smul_eq_zero.1 this with h | h
  · exact hs.ne' h
  · exact hy0 h

/-- `ψ = c + ξ ·` sur un ouvert ⇒ `∇ψ = ξ`. -/
lemma hasFDerivAt_of_eq_affine {ψ : Sp 2 → Tgt 3} {U : Set (Sp 2)} (hU : IsOpen U) {c : Tgt 3}
    {ξ : M32} (hψ : ∀ y ∈ U, ψ y = c + ξ y) {x : Sp 2} (hx : x ∈ U) : HasFDerivAt ψ ξ x := by
  have : HasFDerivAt (fun y => c + ξ y) ξ x := by
    simpa using (hasFDerivAt_const c x).add ξ.hasFDerivAt
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hψ y hy

/-- Majoration uniforme de `R_i W₀` sur `{ξ + L ⊗ b : ‖L ⊗ b‖ ≤ K}`. -/
lemma exists_bound_Rseq {p : ℝ} (hp : 0 < p) {W : M33 → ℝ≥0∞} (hgrowth : GrowthDetPos p W)
    (i : ℕ) (ξ : M32) {b : V3} (hb : b ≠ 0) (hξb : wedge ξ ⬝ᵥ b ≠ 0) (K : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ L : Sp 2 →L[ℝ] ℝ, ‖L.smulRight b‖ ≤ K →
      Rseq (W0 W) i (ξ + L.smulRight b) ≤ C := by
  have hδ : 0 < |wedge ξ ⬝ᵥ b| / (3 * ‖b‖) := by
    have := norm_pos_iff.2 hb
    positivity
  obtain ⟨c, hc, hcW⟩ := W0_growth hp hgrowth _ hδ
  refine ⟨ENNReal.ofReal (c * (1 + (‖ξ‖ + max K 0) ^ p)), ENNReal.ofReal_ne_top, fun L hL => ?_⟩
  refine (Rseq_antitone (W0 W) (Nat.zero_le i) _).trans ?_
  rw [Rseq_zero]
  refine (hcW _ (norm_wedge_add_smulRight_ge ξ L hb)).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  exact (norm_add_le _ _).trans (by linarith [le_max_left K 0])

lemma lamPhi_zero_right {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v) (a : Sp 2) (t : ℝ)
    (n k : ℕ) (d₀ : ℝ) : lamPhi hv a 0 t n k d₀ = 0 := by
  funext x; simp [lamPhi]

/-- **Données de lamination sur un triangle**, avec l'estimation d'énergie correspondante. -/
theorem exists_data_triangle {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hgrowth : GrowthDetPos p W) (i : ℕ) {v : Fin 3 → Sp 2} (hv : AffineIndependent ℝ v)
    {E : Set (Sp 2)} (hE : MeasurableSet E) (hEV : E ⊆ closedTri v) (ξ : M32)
    (hact : E.Nonempty → wedge ξ ≠ 0 ∧ Rseq (W0 W) (i + 1) ξ ≠ ∞) {ε₀ : ℝ≥0∞} (hε₀ : 0 < ε₀) :
    ∃ (a : Sp 2) (b : V3) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (b = 0 ∨ (wedge ξ ≠ 0 ∧ wedge ξ ⬝ᵥ b ≠ 0)) ∧
      ∀ᶠ d₀ in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
        ∫⁻ x in E, Rseq (W0 W) i (ξ + fderiv ℝ (lamPhi hv a b t n k d₀) x) ≤
          Rseq (W0 W) (i + 1) ξ * volume E + ε₀ := by
  set f := Rseq (W0 W) i
  have hg : Rseq (W0 W) (i + 1) = KSstep f := rfl
  -- cas trivial : pas de lamination
  have htriv : ∀ (a : Sp 2) (t : ℝ), f ξ * volume E ≤ Rseq (W0 W) (i + 1) ξ * volume E + ε₀ →
      ∀ᶠ d₀ in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
        ∫⁻ x in E, f (ξ + fderiv ℝ (lamPhi hv a 0 t n k d₀) x) ≤
          Rseq (W0 W) (i + 1) ξ * volume E + ε₀ := by
    intro a t h
    refine Eventually.of_forall fun d₀ => Eventually.of_forall fun n =>
      Eventually.of_forall fun k => ?_
    rw [lamPhi_zero_right]
    simp only [fderiv_zero, Pi.zero_apply, add_zero, setLIntegral_const]
    exact h
  rcases E.eq_empty_or_nonempty with hE0 | hEne
  · refine ⟨0, 0, 0, le_rfl, zero_le_one, Or.inl rfl, htriv 0 0 ?_⟩
    simp [hE0]
  obtain ⟨hw, hfin⟩ := hact hEne
  have hEf : volume E ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedTri v).measure_lt_top.ne (measure_mono hEV)
  have hε2 : 0 < ε₀ / 2 := ENNReal.half_pos hε₀.ne'
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_mul_lt hEf hε2.ne'
  have hfin' : KSstep f ξ ≠ ∞ := hg ▸ hfin
  rcases exists_lam_data (upperSemicontinuous_Rseq hW i) hw hfin' hε'0 with hle |
    ⟨a, b, t, ha, hb, ht0, ht1, hA, hB, hval⟩
  · refine ⟨0, 0, 0, le_rfl, zero_le_one, Or.inl rfl, htriv 0 0 ?_⟩
    calc f ξ * volume E ≤ (KSstep f ξ + ε') * volume E := by gcongr
      _ = KSstep f ξ * volume E + ε' * volume E := add_mul _ _ _
      _ ≤ Rseq (W0 W) (i + 1) ξ * volume E + ε₀ := by
          rw [hg]; gcongr; exact hε'.le.trans ENNReal.half_le_self
  · have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨C, hCtop, hC⟩ := exists_bound_Rseq hp0 hgrowth i ξ hb0 hb (lamK hv a b)
    refine ⟨a, b, t, ht0, ht1, Or.inr ⟨hw, hb⟩, ?_⟩
    filter_upwards [eventually_lintegral_lam_le hv hE hEV ξ ha b ht0 ht1 f hCtop hC hA hB hε2]
      with d₀ hd₀
    filter_upwards [hd₀] with n hn
    filter_upwards [hn] with k hk
    refine hk.trans ?_
    calc (ENNReal.ofReal (1 - t) * f (ξ - t • rankOne b a) +
          ENNReal.ofReal t * f (ξ + (1 - t) • rankOne b a)) * volume E + ε₀ / 2
        ≤ (KSstep f ξ + ε') * volume E + ε₀ / 2 := by gcongr
      _ = KSstep f ξ * volume E + (ε' * volume E + ε₀ / 2) := by ring
      _ ≤ KSstep f ξ * volume E + (ε₀ / 2 + ε₀ / 2) := by gcongr
      _ = Rseq (W0 W) (i + 1) ξ * volume E + ε₀ := by rw [ENNReal.add_halves, hg]

end Sec3

end Det3D2D
