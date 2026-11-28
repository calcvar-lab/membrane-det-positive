import BenBelgacemBennequin.IntroStatement
import Homogenization.Jensen
import Homogenization.Domains
import Homogenization.USCIneq

/-!
# Introduction: convexity and Jensen's inequality

This module adapts Homogenization's `[0,∞]`-valued Jensen inequality to the
open unit cube used by `IntroStatement`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- The open cube `(0,1)^N` is the centered unit cube translated by its center. -/
theorem unitCube_eq_cube_one_center (N : ℕ) :
    unitCube N = cube 1 (fun _ : Fin N => (1 / 2 : ℝ)) := by
  ext x
  simp only [unitCube, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
  constructor
  · intro h i
    rcases h i with ⟨hlo, hhi⟩
    constructor <;> linarith
  · intro h i
    rcases h i with ⟨hlo, hhi⟩
    constructor <;> linarith

/-- The binary convexity convention of `IntroStatement` implies
Homogenization's endpoint-inclusive convexity predicate. -/
theorem isConvexW_to_convexENN {W : Mat m N → ℝ≥0∞} (hW : IsConvexW W) :
    ConvexENN W := by
  intro F G t ht
  by_cases h0 : t = 0
  · simp [h0]
  by_cases h1 : t = 1
  · simp [h1]
  have ht0 : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
  have ht1nn : t < 1 := lt_of_le_of_ne ht h1
  have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht1nn
  have hc := hW F G (t : ℝ) ht0 ht1
  have hreal : (1 : ℝ) - (t : ℝ) = ((1 - t : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub ht]
    simp
  have hc' := hc
  rw [hreal] at hc'
  rw [ENNReal.ofReal_coe_nnreal] at hc'
  simpa using hc'

/-- Convexity gives the quasiconvex integral inequality for the piecewise-affine
`Aff0` test class. This adapts `Homogenization.ConvexENN.volume_mul_le_lintegral`. -/
theorem convex_integral_inequality_of_mem_Aff0 {W : Mat m N → ℝ≥0∞}
    (hW : IsConvexW W) (F : Mat m N) {φ : Sp N → Tgt m}
    (hφ : φ ∈ (Homogenization.Aff0 (unitCube N) : Set (Sp N → Tgt m))) :
    W F ≤ ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
  have hcube : unitCube N = cube 1 (fun _ : Fin N => (1 / 2 : ℝ)) :=
    unitCube_eq_cube_one_center N
  have hvol : volume (cube 1 (fun _ : Fin N => (1 / 2 : ℝ))) = 1 := by
    rw [volume_cube]
    simp
  have hfront : volume (frontier (cube 1
      (fun _ : Fin N => (1 / 2 : ℝ)))) = 0 :=
    volume_frontier_cube 1 _
  have h := (isConvexW_to_convexENN hW).volume_mul_le_lintegral
    (isBounded_cube 1 _) hfront (by rw [hvol]; simp)
    (by simpa [hcube] using hφ) F
  have h' : W F ≤ ∫⁻ y in cube 1 (fun _ : Fin N => (1 / 2 : ℝ)),
      W (F + fderiv ℝ φ y) := by
    rw [hvol] at h
    simpa using h
  simpa [hcube] using h'

/-- A Lipschitz zero-boundary perturbation on the bounded cube is an admissible
`W^{1,1}_0` corrector. This adapts `DacorognaRelax.incl_lip`. -/
theorem mem_W1p0_of_mem_W1inf0 {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) :
    (φ, fderiv ℝ φ) ∈ Homogenization.W1p0 (ENNReal.ofReal (1 : ℝ)) (unitCube N) := by
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨⟨K, hK⟩, hzero⟩ := hφ
  have hU : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le,
        fun i => (hy i (mem_univ i)).2.le⟩
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.intro hU.isCompact_closure fun y hy =>
      hzero y (fun h => hy (subset_closure h))
  refine ⟨hzero, hK.continuous.memLp_of_hasCompactSupport hcs, ?_,
    LipschitzWith.hasWeakGrad hK univ⟩
  exact (hcs.fderiv (𝕜 := ℝ)).memLp_of_bound
    (measurable_fderiv ℝ φ).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hK)

/-- Jensen's inequality for the full Lipschitz test class at points in the
interior of the effective domain of the convex integrand. -/
theorem convex_integral_inequality_of_mem_W1inf0_of_interior
    {W : Mat m N → ℝ≥0∞} (hW : IsConvexW W) (F : Mat m N)
    (hF : F ∈ interior (Homogenization.dom W)) {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m))) :
    W F ≤ ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  have hU : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le,
        fun i => (hy i (mem_univ i)).2.le⟩
  have hfront : volume (frontier (unitCube N)) = 0 := by
    rw [unitCube_eq_cube_one_center N]
    exact volume_frontier_cube 1 _
  have hUo : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center N]
    exact isOpen_cube 1 _
  have h := (isConvexW_to_convexENN hW).volume_mul_le_lintegral_W1p0
    (p := (1 : ℝ)) hUo hU hfront
    (mem_W1p0_of_mem_W1inf0 hφ) hF
  have hvol : volume (unitCube N) = 1 := by
    rw [unitCube_eq_cube_one_center N, volume_cube]
    simp
  simpa [hvol] using h

/-- Conditional form of convexity implying quasiconvexity when the effective
domain is open. Interior points follow from Sobolev Jensen; outside the domain,
the integral is infinite by separation. -/
theorem convex_imp_quasiconvex_of_open_dom :
    ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), Measurable W → IsConvexW W →
      IsOpen (Homogenization.dom W) → IsQuasiconvex W := by
  intro m N W hWm hWc hdom
  intro F φ hφ
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  have hconv : Homogenization.ConvexENN W := isConvexW_to_convexENN hWc
  have hU : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le,
        fun i => (hy i (mem_univ i)).2.le⟩
  have hfront : volume (frontier (unitCube N)) = 0 := by
    rw [unitCube_eq_cube_one_center N]
    exact volume_frontier_cube 1 _
  have hUo : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center N]
    exact isOpen_cube 1 _
  have hvol : volume (unitCube N) = 1 := by
    rw [unitCube_eq_cube_one_center N, volume_cube]
    simp
  by_cases hF : F ∈ Homogenization.dom W
  · exact convex_integral_inequality_of_mem_W1inf0_of_interior hWc F
      (by simpa [hdom.interior_eq] using hF) hφ
  · have htop : ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) = ⊤ :=
      Homogenization.ConvexENN.lintegral_W1p0_eq_top_of_not_mem_dom_of_isOpen
        (p := (1 : ℝ)) hconv hdom hUo hU hfront (by rw [hvol]; simp)
        (mem_W1p0_of_mem_W1inf0 hφ) hF
    rw [htop]
    exact le_top

/-- In particular, every finite measurable convex `[0,∞]`-valued integrand is
quasiconvex for the test class of `IntroStatement`. -/
theorem convex_imp_quasiconvex_of_finite :
    ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), Measurable W → IsConvexW W →
      (∀ F, W F ≠ ⊤) → IsQuasiconvex W := by
  intro m N W hWm hWc hfinite
  apply convex_imp_quasiconvex_of_open_dom m N W hWm hWc
  have hdom : Homogenization.dom W = univ := by
    ext F
    simp only [Homogenization.dom, mem_setOf_eq, mem_univ, iff_true]
    exact (lt_top_iff_ne_top).2 (hfinite F)
  rw [hdom]
  exact isOpen_univ

end

end BenBelgacemBennequin
