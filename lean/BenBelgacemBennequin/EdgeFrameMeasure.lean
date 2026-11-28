import BenBelgacemBennequin.EdgeFrame
import BenBelgacemBennequin.VertexWindows
import BenBelgacemBennequin.EdgeBandMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! Lebesgue measure under an orthonormal edge chart. -/
namespace BenBelgacemBennequin

open MeasureTheory
open scoped RealInnerProductSpace

/-- The tangent and normal vectors of an edge form an orthonormal basis. -/
noncomputable def edgeOrthonormalBasis {t n : E2}
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0) :
    OrthonormalBasis (Fin 2) ℝ E2 := by
  let v : Fin 2 → E2 := ![t, n]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, ht, hn, htn, real_inner_comm]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    have htmem : t ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨0, by simp [v]⟩
    have hnmem : n ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨1, by simp [v]⟩
    rw [plane_orthonormal_expansion ht hn htn x]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ htmem)
      (Submodule.smul_mem _ _ hnmem)
  exact OrthonormalBasis.mk hon hsp

theorem edgeOrthonormalBasis_zero {t n : E2}
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0) :
    edgeOrthonormalBasis ht hn htn 0 = t := by
  unfold edgeOrthonormalBasis
  simp [OrthonormalBasis.coe_mk]

theorem edgeOrthonormalBasis_one {t n : E2}
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0) :
    edgeOrthonormalBasis ht hn htn 1 = n := by
  unfold edgeOrthonormalBasis
  simp [OrthonormalBasis.coe_mk]

/-- The edge chart is the coordinate representation in this orthonormal
basis, followed by the standard identification of two coordinates with a pair. -/
theorem edgeChart_eq_basis_repr (s : E2) {t n : E2}
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0) (x : E2) :
    edgeChart s t n x =
      MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
        (WithLp.ofLp ((edgeOrthonormalBasis ht hn htn).repr (x - s))) := by
  let b := edgeOrthonormalBasis ht hn htn
  change (⟪x - s, t⟫, ⟪x - s, n⟫) =
    (b.repr (x - s) 0, b.repr (x - s) 1)
  rw [b.repr_apply_apply, b.repr_apply_apply,
    edgeOrthonormalBasis_zero ht hn htn, edgeOrthonormalBasis_one ht hn htn]
  simp only [real_inner_comm]

/-- An orthonormal edge chart preserves planar Lebesgue measure. -/
theorem measurePreserving_edgeChart (s : E2) {t n : E2}
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0) :
    MeasurePreserving (edgeChart s t n) volume volume := by
  let b := edgeOrthonormalBasis ht hn htn
  have htrans : MeasurePreserving (fun x : E2 => x - s) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-s)
  have hrepr := b.measurePreserving_repr.comp htrans
  have hlp := (PiLp.volume_preserving_ofLp (Fin 2)).comp hrepr
  have hpair := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp hlp
  have hfun : edgeChart s t n = fun x =>
      MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
        (WithLp.ofLp (b.repr (x - s))) := by
    funext x
    exact edgeChart_eq_basis_repr s ht hn htn x
  rw [hfun]
  exact hpair

/-- The physical band in an orthonormal edge frame has the same area bound as
its coordinate model. -/
theorem volume_edge_band_in_frame_le (s : E2) {t n : E2}
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫ = 0)
    {c ε ℓ : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    volume {x : E2 | 0 < (edgeChart s t n x).1 ∧
      (edgeChart s t n x).1 < ℓ ∧
      |(edgeChart s t n x).2| < edgeWidth c ε ℓ (edgeChart s t n x).1} ≤
      ENNReal.ofReal (4 * c * ε * ℓ) := by
  let strip : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) ℓ ×ˢ Set.Icc (-(2 * c * ε)) (2 * c * ε)
  have hsubset : {x : E2 | 0 < (edgeChart s t n x).1 ∧
      (edgeChart s t n x).1 < ℓ ∧
      |(edgeChart s t n x).2| < edgeWidth c ε ℓ (edgeChart s t n x).1} ⊆
      (edgeChart s t n) ⁻¹' strip := by
    intro x hx
    exact edge_band_subset_strip hc hε hx
  have hstrip : MeasurableSet strip :=
    (measurableSet_Icc.prod measurableSet_Icc)
  calc
    volume {x : E2 | 0 < (edgeChart s t n x).1 ∧
      (edgeChart s t n x).1 < ℓ ∧
      |(edgeChart s t n x).2| < edgeWidth c ε ℓ (edgeChart s t n x).1} ≤
        volume ((edgeChart s t n) ⁻¹' strip) := measure_mono hsubset
    _ = volume strip :=
      (measurePreserving_edgeChart s ht hn htn).measure_preimage
        hstrip.nullMeasurableSet
    _ = ENNReal.ofReal (4 * c * ε * ℓ) := by
      dsimp [strip]
      rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      simp only [sub_zero, sub_neg_eq_add]
      rw [show 2 * c * ε + 2 * c * ε = 4 * c * ε by ring]
      rw [← ENNReal.ofReal_mul' (by positivity : 0 ≤ 4 * c * ε)]
      congr 1
      ring

end BenBelgacemBennequin
