import BenBelgacemBennequin.Scaling
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of locally C¹ maps by a smooth cutoff

A map which is C¹ on an open set `V` containing a compact `K` agrees, on an
open neighbourhood of `K`, with a map which is C¹ on the whole plane.
-/

namespace BenBelgacemBennequin

open Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

theorem exists_cutoff_extension {G : E2 → E3} {V K : Set E2} (hV : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hG : ∀ x ∈ V, ContDiffAt ℝ 1 G x) :
    ∃ ψ : E2 → E3, ContDiff ℝ 1 ψ ∧ ∃ U : Set E2, IsOpen U ∧ K ⊆ U ∧ EqOn ψ G U := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E2)
    (n := 1) hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.mpr hKV)
  have hfC : ContDiff ℝ 1 (f : E2 → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
  classical
  let ψ : E2 → E3 := fun x => if x ∈ V then (f x) • G x else 0
  obtain ⟨N0, hN0o, hN0s, hN0f⟩ := mem_nhdsSet_iff_exists.mp hf0
  obtain ⟨N1, hN1o, hN1s, hN1f⟩ := mem_nhdsSet_iff_exists.mp hf1
  refine ⟨ψ, contDiff_iff_contDiffAt.mpr fun x => ?_, N1 ∩ V, hN1o.inter hV,
    fun x hx => ⟨hN1s hx, hKV hx⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ V
    · have heq : ψ =ᶠ[𝓝 x] fun y => (f y) • G y := by
        filter_upwards [hV.mem_nhds hx] with y hy
        simp [ψ, hy]
      exact ((hfC.contDiffAt).smul (hG x hx)).congr_of_eventuallyEq heq
    · have heq : ψ =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        filter_upwards [hN0o.mem_nhds (hN0s hx)] with y hy
        by_cases hyV : y ∈ V
        · have : f y = 0 := hN0f hy
          simp [ψ, hyV, this]
        · simp [ψ, hyV]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · have : f x = 1 := hN1f hx.1
    simp [ψ, hx.2, this]

end

end BenBelgacemBennequin
