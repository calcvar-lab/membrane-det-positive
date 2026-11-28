import BenBelgacemBennequin.LayoutBandEstimates
import BenBelgacemBennequin.EdgeFrameMeasure
import BenBelgacemBennequin.ConcentrationLp

/-!
# Supports of the modifications on a layout

The assembled map differs from `φ` only on the closed set `modSet c η`: thin
closed bands of width `edgeWidth c η` along the edges and closed balls of
radius `η/4` around the vertices. Its measure tends to zero with `η`.
-/

namespace BenBelgacemBennequin

open Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace SmoothingLayout

variable {ε κ : Type*} [Fintype ε] [Fintype κ] (L : SmoothingLayout ε κ)

/-- Thin closed band of edge `e`. -/
def thinBand (c η : ℝ) (e : ε) : Set E2 :=
  {x | 0 ≤ (L.chart e x).1 ∧ (L.chart e x).1 ≤ L.ℓ e ∧
    |(L.chart e x).2| ≤ edgeWidth c η (L.ℓ e) (L.chart e x).1}

/-- The closed set carrying all modifications. -/
def modSet (c η : ℝ) : Set E2 := (⋃ e, L.thinBand c η e) ∪ ⋃ k, closedBall (L.v k) (η / 4)

theorem continuous_edgeWidth_fun {c η ℓ : ℝ} : Continuous (edgeWidth c η ℓ) := by
  unfold edgeWidth
  exact continuous_const.mul ((contDiff_widthMu.continuous).comp
    ((continuous_id.min (continuous_const.sub continuous_id)).div_const η))

theorem isClosed_thinBand (c η : ℝ) (e : ε) : IsClosed (L.thinBand c η e) := by
  have h1 : Continuous fun x => (L.chart e x).1 := continuous_fst.comp (L.continuous_chart e)
  have h2 : Continuous fun x => (L.chart e x).2 := continuous_snd.comp (L.continuous_chart e)
  exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
    (isClosed_le h2.abs (continuous_edgeWidth_fun.comp h1)))

theorem isClosed_modSet (c η : ℝ) : IsClosed (L.modSet c η) :=
  (isClosed_iUnion_of_finite fun e => L.isClosed_thinBand c η e).union
    (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

theorem volume_thinBand_le {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (e : ε) :
    volume (L.thinBand c η e) ≤ ENNReal.ofReal (L.ℓ e) * ENNReal.ofReal (3 * c * η) := by
  have hsub : L.thinBand c η e ⊆ L.chart e ⁻¹' (Icc 0 (L.ℓ e) ×ˢ
      Icc (-(3 / 2 * c * η)) (3 / 2 * c * η)) := by
    intro x hx
    have hw := edgeWidth_le (ℓ := L.ℓ e) (x := (L.chart e x).1) hc hη
    exact ⟨⟨hx.1, hx.2.1⟩, abs_le.mp (hx.2.2.trans hw)⟩
  have hmp := measurePreserving_edgeChart (L.s e) (L.t_unit e) (L.n_unit e) (L.tn_orth e)
  calc volume (L.thinBand c η e)
      ≤ volume (L.chart e ⁻¹' (Icc 0 (L.ℓ e) ×ˢ Icc (-(3 / 2 * c * η)) (3 / 2 * c * η))) :=
        measure_mono hsub
    _ = volume (Icc 0 (L.ℓ e) ×ˢ Icc (-(3 / 2 * c * η)) (3 / 2 * c * η)) :=
        hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    _ = ENNReal.ofReal (L.ℓ e) * ENNReal.ofReal (3 * c * η) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> ring

theorem tendsto_volume_modSet {c : ℝ} (hc : 0 ≤ c) {η : ℕ → ℝ} (hη : ∀ n, 0 < η n)
    (hlim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => volume (L.modSet c (η n))) atTop (𝓝 0) := by
  have hbound : ∀ n, volume (L.modSet c (η n)) ≤
      (∑ e, ENNReal.ofReal (L.ℓ e) * ENNReal.ofReal (3 * c * η n)) +
        ∑ k, volume (closedBall (L.v k) (η n / 4)) := by
    intro n
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun e _ => L.volume_thinBand_le hc (hη n) e)
    · exact measure_iUnion_fintype_le _ _
  have h1 : Tendsto (fun n => ∑ e, ENNReal.ofReal (L.ℓ e) * ENNReal.ofReal (3 * c * η n))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ e : ε, ENNReal.ofReal (L.ℓ e) * 0 by simp]
    refine tendsto_finsetSum _ fun e _ => ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    have : Tendsto (fun n => 3 * c * η n) atTop (𝓝 (3 * c * 0)) := hlim.const_mul _
    rw [mul_zero] at this
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rw [ENNReal.ofReal_zero] at h
    exact h
  have h2 : Tendsto (fun n => ∑ k, volume (closedBall (L.v k) (η n / 4))) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ k : κ, 0 by simp]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hr : Tendsto (fun n => η n / 4) atTop (𝓝 0) := by simpa using hlim.div_const 4
    have := tendsto_volume_ball_E2_zero (L.v k) hr
    simpa only [EuclideanSpace.volume_closedBall_fin_two, volume_ball_E2] using this
  have := h1.add h2
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
    (fun n => zero_le) hbound

/-- Off the modification set, the assembled map is `φ`. -/
theorem fullAssembly_eq_phi {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (G : κ → E2 → E3) {x : E2}
    (hx : x ∉ L.modSet c η) :
    fullAssembly L.φ L.rhombus (L.band c η) L.v (η / 4) G x = L.φ x := by
  have hb : ∀ k, x ∉ ball (L.v k) (η / 4) := fun k hk =>
    hx (Or.inr (mem_iUnion.mpr ⟨k, ball_subset_closedBall hk⟩))
  rw [AssemblyHyp.fullAssembly_eq_of_not_mem hb]
  by_cases hR : ∃ e, x ∈ L.rhombus e
  · obtain ⟨e, he⟩ := hR
    rw [L.bandAssembly_of_mem he]
    apply L.band_eq_phi hc hη he
    by_contra hlt
    push Not at hlt
    exact hx (Or.inl (mem_iUnion.mpr ⟨e, he.1.le, he.2.1.le, hlt.le⟩))
  · push Not at hR
    exact AssemblyHyp.bandAssembly_eq_of_not_mem hR

end SmoothingLayout

end

end BenBelgacemBennequin
