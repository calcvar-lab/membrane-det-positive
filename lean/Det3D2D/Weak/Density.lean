/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Densité des fonctions lisses à support compact dans `Ω` dans `L^q(Ω)`, `q < ∞`
(`exists_smooth_eLpNorm_sub_le_of_open`) : exhaustion de `Ω` par des compacts, approximation
globale (Mathlib) et troncature lisse (Urysohn lisse).
-/
import Det3D2D.Weak.Bounded
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Lp.SmoothApprox

open Set Filter Topology MeasureTheory Metric Homogenization
open scoped ENNReal NNReal Manifold

namespace Det3D2D

namespace Weak

variable {N : ℕ}

/-- **Troncature lisse** : pour `K` compact dans l'ouvert `Ω`, il existe `χ` lisse, à valeurs
dans `[0,1]`, égale à `1` sur `K`, de support compact contenu dans `Ω`. -/
theorem exists_smooth_cutoff {Ω K : Set (Sp N)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ χ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hd : Disjoint (thickening δ K)ᶜ K := by
    rw [disjoint_compl_left_iff_subset]; exact self_subset_thickening hδ K
  obtain ⟨χ, hχ, hrange, h0, h1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (I := 𝓘(ℝ, Sp N)) (n := (⊤ : ℕ∞)) isOpen_thickening.isClosed_compl hK.isClosed hd
  have hsupp : tsupport χ ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    have : x ∈ thickening δ K := by
      by_contra h; exact hx ((h0 x).1 h)
    exact thickening_subset_cthickening δ K this
  refine ⟨χ, contMDiff_iff_contDiff.1 hχ, ?_, hsupp.trans hδΩ, fun x => ?_, fun x hx => (h1 x).1 hx⟩
  · exact HasCompactSupport.intro' (hK.cthickening (r := δ)) isClosed_cthickening fun x hx => by
      by_contra h
      exact hx (thickening_subset_cthickening δ K (by
        by_contra h'; exact h ((h0 x).1 h')))
  · have := hrange (mem_range_self x)
    exact ⟨this.1, this.2⟩

/-- L'exhaustion `K_j = (thickening (1/(j+1)) Ωᶜ)ᶜ ∩ B̄(0, j)`. -/
def exhaust (Ω : Set (Sp N)) (j : ℕ) : Set (Sp N) :=
  (thickening (1 / ((j : ℝ) + 1)) Ωᶜ)ᶜ ∩ closedBall 0 j

lemma isCompact_exhaust (Ω : Set (Sp N)) (j : ℕ) : IsCompact (exhaust Ω j) :=
  (isCompact_closedBall 0 j).inter_left isOpen_thickening.isClosed_compl

lemma exhaust_subset (Ω : Set (Sp N)) (j : ℕ) : exhaust Ω j ⊆ Ω := by
  intro x ⟨hx, _⟩
  by_contra h
  exact hx (self_subset_thickening (by positivity) _ h)

lemma exhaust_mono (Ω : Set (Sp N)) : Monotone (exhaust Ω) := by
  intro j j' hjj x ⟨hx, hb⟩
  have h : (j : ℝ) ≤ j' := by exact_mod_cast hjj
  refine ⟨fun h' => hx ?_, ?_⟩
  · exact thickening_mono (one_div_le_one_div_of_le (by positivity) (by linarith)) _ h'
  · exact closedBall_subset_closedBall h hb

lemma iUnion_exhaust {Ω : Set (Sp N)} (hΩ : IsOpen Ω) : (⋃ j, exhaust Ω j) = Ω := by
  refine Subset.antisymm (iUnion_subset (exhaust_subset Ω)) fun x hx => ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  obtain ⟨j1, hj1⟩ := exists_nat_one_div_lt hρ
  obtain ⟨j2, hj2⟩ := exists_nat_ge ‖x‖
  refine mem_iUnion.2 ⟨max j1 j2, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 h
    have hj : (j1 : ℝ) ≤ (max j1 j2 : ℕ) := by exact_mod_cast le_max_left j1 j2
    have : (1 : ℝ) / ((max j1 j2 : ℕ) + 1) ≤ 1 / ((j1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hy (hball (by rw [mem_ball, dist_comm]; linarith))
  · rw [mem_closedBall, dist_zero_right]
    exact hj2.trans (by exact_mod_cast le_max_right j1 j2)

/-- **Densité** des fonctions lisses à support compact dans `Ω` dans `L^q(Ω)`. -/
theorem exists_smooth_eLpNorm_sub_le_of_open {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (Sp N)} (hΩ : IsOpen Ω) {q : ℝ≥0∞} (hq : q ≠ ∞) (hq1 : 1 ≤ q)
    {Φ : Sp N → F} (hΦ : MemLp Φ q (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Sp N → F, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      eLpNorm (Φ - g) q (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  have hΩm := hΩ.measurableSet
  have hε2 : 0 < ε / 2 := half_pos hε
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  -- (1) exhaustion
  have hfΦ : MemLp (Ω.indicator Φ) q volume :=
    (memLp_indicator_iff_restrict (f := Φ) (μ := volume) (p := q) hΩm).2 hΦ
  have hlim : Tendsto (fun j => eLpNorm ((Ω \ exhaust Ω j).indicator Φ) q volume) atTop
      (𝓝 0) := by
    have hint : Tendsto (fun j => ∫⁻ x, (Ω \ exhaust Ω j).indicator
        (fun x => ‖Φ x‖ₑ ^ q.toReal) x) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence' (μ := volume) (f := fun _ => 0)
        (F := fun j => (Ω \ exhaust Ω j).indicator fun x => ‖Φ x‖ₑ ^ q.toReal)
        (Ω.indicator fun x => ‖Φ x‖ₑ ^ q.toReal)
        (fun j => (aemeasurable_indicator_iff (hΩm.diff
          (isCompact_exhaust Ω j).isClosed.measurableSet)).2
          ((hΦ.1.enorm.pow_const _).mono_measure (Measure.restrict_mono sdiff_subset le_rfl)))
        (fun j => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Ω \ exhaust Ω j
          · rw [indicator_of_mem hx, indicator_of_mem hx.1]
          · rw [indicator_of_notMem hx]; exact zero_le)
        (by
          rw [lintegral_indicator hΩm]
          have := hΦ.eLpNorm_lt_top
          show ∫⁻ x in Ω, ‖Φ x‖ₑ ^ q.toReal ≠ ∞
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq] at this
          exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 this |>.ne)
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ Ω
          · rw [← iUnion_exhaust hΩ] at hx
            obtain ⟨j0, hj0⟩ := mem_iUnion.1 hx
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop j0] with j hj
            show 0 = (Ω \ exhaust Ω j).indicator (fun x => ‖Φ x‖ₑ ^ q.toReal) x
            rw [indicator_of_notMem fun h : x ∈ Ω \ exhaust Ω j => h.2 (exhaust_mono Ω hj hj0)]
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
            show 0 = (Ω \ exhaust Ω j).indicator (fun x => ‖Φ x‖ₑ ^ q.toReal) x
            rw [indicator_of_notMem fun h : x ∈ Ω \ exhaust Ω j => hx h.1])
      simpa using h
    have hcont := ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0).comp hint
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at hcont
    refine hcont.congr fun j => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq]
    simp only [Function.comp_apply, one_div]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ω \ exhaust Ω j
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hr]
  obtain ⟨j, hj⟩ := (hlim.eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2)
    by positivity))).exists
  set K := exhaust Ω j
  have hKc := isCompact_exhaust Ω j
  have hKΩ := exhaust_subset Ω j
  -- (2) approximation globale
  have hKΦ : MemLp (K.indicator Φ) q volume := by
    have : K.indicator Φ = K.indicator (Ω.indicator Φ) := by
      rw [indicator_indicator, inter_eq_left.2 hKΩ]
    rw [this]; exact hfΦ.indicator hKc.isClosed.measurableSet
  obtain ⟨g₀, hg₀c, hg₀s, hg₀⟩ := hKΦ.exist_eLpNorm_sub_le (μ := volume) hq hq1 hε2
  -- (3) troncature
  obtain ⟨χ, hχs, hχc, hχΩ, hχ01, hχ1⟩ := exists_smooth_cutoff hΩ hKc hKΩ
  refine ⟨fun x => χ x • g₀ x, hχs.smul hg₀s, hχc.smul_right, ?_, ?_⟩
  · exact (tsupport_smul_subset_left _ _).trans hχΩ
  · have hsplit : ∀ x ∈ Ω, Φ x - χ x • g₀ x =
        (Ω \ K).indicator Φ x + χ x • (K.indicator Φ x - g₀ x) := by
      intro x hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_notMem (fun h : x ∈ Ω \ K => h.2 hxK), indicator_of_mem hxK, hχ1 x hxK,
          one_smul, zero_add, one_smul]
      · rw [indicator_of_mem (show x ∈ Ω \ K from ⟨hx, hxK⟩), indicator_of_notMem hxK, zero_sub,
          smul_neg]
        abel
    have hm1 : AEStronglyMeasurable ((Ω \ K).indicator Φ) (volume.restrict Ω) :=
      (hΦ.1.indicator (hΩm.diff hKc.isClosed.measurableSet))
    have hm2 : AEStronglyMeasurable (fun x => χ x • (K.indicator Φ x - g₀ x))
        (volume.restrict Ω) :=
      (hχs.continuous.aestronglyMeasurable.smul
        ((hKΦ.1.sub hg₀s.continuous.aestronglyMeasurable).mono_measure
          Measure.restrict_le_self))
    calc eLpNorm (Φ - fun x => χ x • g₀ x) q (volume.restrict Ω)
        = eLpNorm (fun x => (Ω \ K).indicator Φ x + χ x • (K.indicator Φ x - g₀ x)) q
            (volume.restrict Ω) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem hΩm] with x hx
          exact hsplit x hx
      _ ≤ eLpNorm ((Ω \ K).indicator Φ) q (volume.restrict Ω) +
            eLpNorm (fun x => χ x • (K.indicator Φ x - g₀ x)) q (volume.restrict Ω) :=
          eLpNorm_add_le hm1 hm2 hq1
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          gcongr
          · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hj
          · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
            refine (eLpNorm_mono fun x => ?_).trans hg₀
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1, Pi.sub_apply]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

end Weak

end Det3D2D
