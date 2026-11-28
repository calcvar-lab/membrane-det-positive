import BenBelgacemBennequin.EdgeFrame
import BenBelgacemBennequin.WindowGluing

/-!
# The cone at a vertex after edge smoothing

Data of a vertex cone: a homogeneous continuous injective map `F` which, in
the sector of half-slope `τ` around each edge direction `t e` (normal `n e`),
is the edge cone `edgeCone (ξ e) (a e) (b e)` in the coordinates
`(⟨x, t e⟩, ⟨x, n e⟩)`. Its edge smoothing with homogeneous width `c x₁` is
`F + ∑ₑ Dₑ`, where `Dₑ` is the correction of edge `e`, supported in the band
`|x₂| < c x₁`.
-/

namespace BenBelgacemBennequin

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

/-- Edge coordinates centred at the vertex. -/
def vcoord (t n x : E2) : ℝ × ℝ := (⟪x, t⟫, ⟪x, n⟫)

/-- Data of a cone at a vertex with its edges. -/
structure VertexConeData (ι : Type*) [Fintype ι] where
  F : E2 → E3
  hom : ∀ a : ℝ, 0 < a → ∀ x, F (a • x) = a • F x
  cont : Continuous F
  inj : Function.Injective F
  t : ι → E2
  n : ι → E2
  t_unit : ∀ e, ‖t e‖ = 1
  n_unit : ∀ e, ‖n e‖ = 1
  tn_orth : ∀ e, ⟪t e, n e⟫ = 0
  ξ : ι → E3
  a : ι → E3
  b : ι → E3
  nplus_ne : ∀ e, cross (ξ e) (a e) ≠ 0
  nminus_ne : ∀ e, cross (ξ e) (b e) ≠ 0
  τ : ℝ
  τ_pos : 0 < τ
  local_form : ∀ e x, 0 < ⟪x, t e⟫ → |⟪x, n e⟫| < τ * ⟪x, t e⟫ →
    F x = edgeCone (ξ e) (a e) (b e) (vcoord (t e) (n e) x)
  sectors_disjoint : ∀ e e', e ≠ e' → ∀ x, 0 < ⟪x, t e⟫ → |⟪x, n e⟫| < τ * ⟪x, t e⟫ →
    ¬ (0 < ⟪x, t e'⟫ ∧ |⟪x, n e'⟫| < τ * ⟪x, t e'⟫)
  smooth_off_edges : ∀ x : E2, x ≠ 0 → (∀ e, ¬ (0 < ⟪x, t e⟫ ∧ ⟪x, n e⟫ = 0)) →
    ContDiffAt ℝ 1 F x
  jac_off_edges : ∀ x : E2, x ≠ 0 → (∀ e, ¬ (0 < ⟪x, t e⟫ ∧ ⟪x, n e⟫ = 0)) →
    0 < jacobian2 F x

namespace VertexConeData

variable {ι : Type*} [Fintype ι] (V : VertexConeData ι)

/-- Smoothing of edge `e` with homogeneous width `c x₁`. -/
def edgeMap (c : ℝ) (e : ι) (y : ℝ × ℝ) : E3 :=
  edgeSmooth (V.ξ e) (V.a e) (V.b e) (fun s => c * s) y

/-- Correction of edge `e`. -/
def corr (c : ℝ) (e : ι) (x : E2) : E3 :=
  if 0 < ⟪x, V.t e⟫ then
    V.edgeMap c e (vcoord (V.t e) (V.n e) x) - edgeCone (V.ξ e) (V.a e) (V.b e)
      (vcoord (V.t e) (V.n e) x)
  else 0

/-- The vertex cone after edge smoothing. -/
def smoothed (c : ℝ) (x : E2) : E3 := V.F x + ∑ e, V.corr c e x

/-- The band of edge `e`. -/
def InBand (c : ℝ) (e : ι) (x : E2) : Prop := 0 < ⟪x, V.t e⟫ ∧ |⟪x, V.n e⟫| < c * ⟪x, V.t e⟫

theorem corr_eq_zero_of_not_band {c : ℝ} (hc : 0 < c) {e : ι} {x : E2}
    (h : ¬ V.InBand c e x) : V.corr c e x = 0 := by
  unfold corr
  split_ifs with hx
  · have hb : c * ⟪x, V.t e⟫ ≤ |⟪x, V.n e⟫| := by
      by_contra hlt; exact h ⟨hx, not_le.mp hlt⟩
    rw [edgeMap, edgeSmooth_eq_edgeCone (by simp only [vcoord]; positivity) (by simpa [vcoord]),
      sub_self]
  · rfl

theorem not_band_of_not_sector {c : ℝ} (hcτ : c ≤ V.τ) {e : ι} {x : E2}
    (h : ¬ (0 < ⟪x, V.t e⟫ ∧ |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫)) : ¬ V.InBand c e x := by
  rintro ⟨h1, h2⟩
  exact h ⟨h1, h2.trans_le (mul_le_mul_of_nonneg_right hcτ h1.le)⟩

/-- On the sector of `e`, the smoothed cone is the smoothed edge cone. -/
theorem smoothed_eq_on_sector {c : ℝ} (hc : 0 < c) (hcτ : c ≤ V.τ) {e : ι} {x : E2}
    (h1 : 0 < ⟪x, V.t e⟫) (h2 : |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫) :
    V.smoothed c x = V.edgeMap c e (vcoord (V.t e) (V.n e) x) := by
  unfold smoothed
  rw [Finset.sum_eq_single e]
  · rw [corr, if_pos h1, V.local_form e x h1 h2]; abel
  · intro e' _ he'
    exact V.corr_eq_zero_of_not_band hc
      (V.not_band_of_not_sector hcτ (V.sectors_disjoint e e' (Ne.symm he') x h1 h2))
  · intro h; exact absurd (Finset.mem_univ e) h

/-- Off all sectors, the smoothed cone is the cone. -/
theorem smoothed_eq_off_sectors {c : ℝ} (hc : 0 < c) (hcτ : c ≤ V.τ) {x : E2}
    (h : ∀ e, ¬ (0 < ⟪x, V.t e⟫ ∧ |⟪x, V.n e⟫| < V.τ * ⟪x, V.t e⟫)) :
    V.smoothed c x = V.F x := by
  unfold smoothed
  rw [Finset.sum_eq_zero fun e _ =>
    V.corr_eq_zero_of_not_band hc (V.not_band_of_not_sector hcτ (h e)), add_zero]

theorem vcoord_smul (t n : E2) (r : ℝ) (x : E2) :
    vcoord t n (r • x) = (r * (vcoord t n x).1, r * (vcoord t n x).2) := by
  simp [vcoord, inner_smul_left]

theorem edgeCone_smul (ξ a b : E3) {r : ℝ} (hr : 0 < r) (y : ℝ × ℝ) :
    edgeCone ξ a b (r * y.1, r * y.2) = r • edgeCone ξ a b y := by
  simp only [edgeCone, smul_add, smul_smul, brokenLine_smul hr]

theorem edgeMap_smul {c : ℝ} (hc : 0 < c) (e : ι) {r : ℝ} (hr : 0 < r) {y : ℝ × ℝ}
    (hy : 0 < y.1) : V.edgeMap c e (r * y.1, r * y.2) = r • V.edgeMap c e y := by
  simp only [edgeMap, edgeSmooth, smul_add, smul_smul]
  rw [show r * y.2 / (c * (r * y.1)) = y.2 / (c * y.1) by field_simp,
    show c * (r * y.1) = r * (c * y.1) by ring]

theorem corr_smul {c : ℝ} (hc : 0 < c) (e : ι) {r : ℝ} (hr : 0 < r) (x : E2) :
    V.corr c e (r • x) = r • V.corr c e x := by
  unfold corr
  have hpos : (0 < ⟪r • x, V.t e⟫) ↔ 0 < ⟪x, V.t e⟫ := by
    rw [inner_smul_left]; simp only [conj_trivial]; exact mul_pos_iff_of_pos_left hr
  by_cases hx : 0 < ⟪x, V.t e⟫
  · rw [if_pos (hpos.mpr hx), if_pos hx, vcoord_smul, V.edgeMap_smul hc e hr hx,
      edgeCone_smul _ _ _ hr, smul_sub]
  · rw [if_neg (fun h => hx (hpos.mp h)), if_neg hx, smul_zero]

theorem smoothed_smul {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) (x : E2) :
    V.smoothed c (r • x) = r • V.smoothed c x := by
  simp only [smoothed, V.hom r hr, V.corr_smul hc _ hr, smul_add, Finset.smul_sum]

/-- Uniform bound on the correction. -/
theorem norm_corr_le {c : ℝ} (hc : 0 < c) (e : ι) {x : E2} (hx : ‖x‖ ≤ 1) :
    ‖V.corr c e x‖ ≤ c * ((‖V.a e‖ + ‖V.b e‖) / 4) := by
  unfold corr
  split_ifs with h
  · have hf : 0 < c * (vcoord (V.t e) (V.n e) x).1 := by simp only [vcoord]; positivity
    refine (norm_edgeSmooth_sub_edgeCone_le (f := fun s => c * s) hf).trans ?_
    have h1 : ⟪x, V.t e⟫ ≤ 1 := by
      have := real_inner_le_norm x (V.t e)
      rw [V.t_unit e, mul_one] at this; linarith
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [vcoord]
    nlinarith
  · simp only [norm_zero]; positivity

end VertexConeData

end

end BenBelgacemBennequin
