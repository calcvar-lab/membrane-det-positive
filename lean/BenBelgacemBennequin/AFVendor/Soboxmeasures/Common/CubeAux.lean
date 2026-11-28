import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Basic

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/



















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}

theorem volume_cube_pos {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) : 0 < volume (cube ρ x) := by
  rw [volume_cube]; exact ENNReal.pow_pos (ENNReal.ofReal_pos.2 hρ) _

theorem volume_cube_ne_top (ρ : ℝ) (x : Sp N) : volume (cube ρ x) ≠ ⊤ := by
  rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

end Soboxmeasures



open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}

theorem cube_subset_pi_Icc (ρ : ℝ) (x : Sp N) :
    cube ρ x ⊆ Set.pi univ fun i => Icc (x i - ρ / 2) (x i + ρ / 2) :=
  fun _ hy i hi => Ioo_subset_Icc_self (hy i hi)

theorem volume_frontier_cube (ρ : ℝ) (x : Sp N) : volume (frontier (cube ρ x)) = 0 := by
  have hcl : closure (cube ρ x) ⊆ Set.pi univ fun i => Icc (x i - ρ / 2) (x i + ρ / 2) :=
    closure_minimal (cube_subset_pi_Icc ρ x) (isClosed_set_pi fun _ _ => isClosed_Icc)
  rw [frontier, (isOpen_cube ρ x).interior_eq]
  refine measure_mono_null (sdiff_subset_sdiff_left hcl) ?_
  have hIcc : (Set.pi univ fun i => Icc (x i - ρ / 2) (x i + ρ / 2)) =
      Icc (fun i => x i - ρ / 2) (fun i => x i + ρ / 2) := by
    ext; simp [Pi.le_def]
  rw [measure_sdiff (cube_subset_pi_Icc ρ x) (isOpen_cube ρ x).measurableSet.nullMeasurableSet
    (volume_cube_ne_top ρ x), hIcc, Real.volume_Icc_pi, cube, Real.volume_pi_Ioo, tsub_self]

theorem isBounded_cube (ρ : ℝ) (x : Sp N) : Bornology.IsBounded (cube ρ x) :=
  (Metric.isBounded_Icc (fun i => x i - ρ / 2) (fun i => x i + ρ / 2)).subset
    fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩

end Soboxmeasures



open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}

section AddLip



theorem memLp_add' {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup E] {f g : α → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (f + g) p μ := by
  simpa [sub_neg_eq_add] using hf.sub hg.neg

variable {P : ℝ≥0∞} {Ω : Set (Sp N)}



theorem integrable_smul_of_memLp [Fact (1 ≤ P)] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Sp N → E}
    (hf : MemLp f P (volume.restrict Ω)) {h : Sp N → ℝ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ y, ‖h y‖ ≤ C) (hsupp : ∀ y ∉ Ω, h y = 0) :
    Integrable (fun y => h y • f y) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have h1 : Integrable f (volume.restrict Ω) := hf.integrable Fact.out
  have h2 : IntegrableOn (fun y => h y • f y) Ω :=
    h1.bdd_smul C hh.aestronglyMeasurable (Eventually.of_forall hC)
  rw [← integrable_indicator_iff hΩo.measurableSet] at h2
  have heq : Ω.indicator (fun y => h y • f y) = fun y => h y • f y := by
    funext y
    by_cases hy : y ∈ Ω
    · simp [hy]
    · simp [hy, hsupp y hy]
  rwa [heq] at h2


theorem HasWeakGrad.add [Fact (1 ≤ P)] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f g : Sp N → Tgt m} {Df Dg : Sp N → Mat m N}
    (hf : MemLp f P (volume.restrict Ω)) (hDf : MemLp Df P (volume.restrict Ω))
    (hg : MemLp g P (volume.restrict Ω)) (hDg : MemLp Dg P (volume.restrict Ω))
    (hwf : HasWeakGrad Ω f Df) (hwg : HasWeakGrad Ω g Dg) : HasWeakGrad Ω (f + g) (Df + Dg) := by
  intro ψ hψ hcs hsub v
  have hzero : ∀ y ∉ Ω, y ∉ tsupport ψ := fun y hy h => hy (hsub h)
  have hc1 : Continuous fun y => fderiv ℝ ψ y v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C1, hC1⟩ := hc1.bounded_above_of_compact_support
    ((hcs.fderiv (𝕜 := ℝ)).mono fun y hy h => hy (by change fderiv ℝ ψ y v = 0; rw [h]; rfl))
  obtain ⟨C2, hC2⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  have hs1 : ∀ y ∉ Ω, fderiv ℝ ψ y v = 0 := fun y hy => by
    have : fderiv ℝ ψ y = 0 := by
      by_contra h; exact hzero y hy (support_fderiv_subset ℝ h)
    rw [this]; rfl
  have hs2 : ∀ y ∉ Ω, ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (hzero y hy)
  have happ : ∀ {D : Sp N → Mat m N}, MemLp D P (volume.restrict Ω) →
      MemLp (fun y => D y v) P (volume.restrict Ω) := fun hD =>
    hD.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have i1 := integrable_smul_of_memLp hΩo hΩb hf hc1 hC1 hs1
  have i2 := integrable_smul_of_memLp hΩo hΩb hg hc1 hC1 hs1
  have i3 := integrable_smul_of_memLp hΩo hΩb (happ hDf) hψ.continuous hC2 hs2
  have i4 := integrable_smul_of_memLp hΩo hΩb (happ hDg) hψ.continuous hC2 hs2
  simp only [Pi.add_apply, smul_add, _root_.add_apply]
  rw [integral_add i1 i2, integral_add i3 i4, hwf ψ hψ hcs hsub v, hwg ψ hψ hcs hsub v, neg_add]

end AddLip

section Statements

variable (N m)

end Statements

end Soboxmeasures


end BenBelgacemBennequin
