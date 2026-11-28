import BenBelgacemBennequin.IntroStatement
import BenBelgacemBennequin.IntroPeriodicCell

open MeasureTheory Filter
open Topology
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

/-- Subtracting a fixed function from a weakly convergent sequence is valid in the
dual-test definition of weak `Lᵖ` convergence. -/
theorem weakLpTendsto_sub_const_of_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} {g : ℕ → Sp N → E} {c : Sp N → E}
    (hc : MemLp c p (volume.restrict Ω))
    (hgm : ∀ n, MemLp (g n) p (volume.restrict Ω))
    (hg : WeakLpTendsto p Ω (fun n x => c x + g n x) c) :
    WeakLpTendsto p Ω g 0 := by
  intro q ℓ hconj hℓ
  letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
  have hprod (f : Sp N → E) (hf : MemLp f p (volume.restrict Ω)) :
      Integrable (fun x => ℓ x (f x)) (volume.restrict Ω) := by
    have hmem : MemLp (fun x => ℓ x (f x)) 1 (volume.restrict Ω) := by
      refine MemLp.of_bilin (fun L : E →L[ℝ] ℝ => fun z : E => L z)
        1 hℓ hf
        ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
          hℓ.1 hf.1) ?_
      filter_upwards [] with x
      have hx := (ℓ x).le_opNorm (f x)
      rw [one_mul]
      exact_mod_cast hx
    exact memLp_one_iff_integrable.mp hmem
  have hcInt := hprod c hc
  have hgInt (n : ℕ) := hprod (g n) (hgm n)
  have hsum := hg q ℓ hconj hℓ
  have hconst : Tendsto (fun _ : ℕ => ∫ x in Ω, ℓ x (c x)) atTop
      (𝓝 (∫ x in Ω, ℓ x (c x))) := tendsto_const_nhds
  have hsub := hsum.sub hconst
  have heq (n : ℕ) :
      (∫ x in Ω, ℓ x (c x + g n x)) =
        (∫ x in Ω, ℓ x (c x)) + (∫ x in Ω, ℓ x (g n x)) := by
    rw [← integral_add hcInt (hgInt n)]
    congr 1
    ext x
    exact (ℓ x).map_add (c x) (g n x)
  have heq' : (fun n => ∫ x in Ω, ℓ x (g n x)) =
      fun n => (∫ x in Ω, ℓ x (c x + g n x)) - (∫ x in Ω, ℓ x (c x)) := by
    funext n
    rw [heq n]
    ring
  rw [heq']
  simpa using hsub

end

end BenBelgacemBennequin
