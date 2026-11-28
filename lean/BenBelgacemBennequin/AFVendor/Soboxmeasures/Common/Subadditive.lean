import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Gluing

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/


















open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m : ℕ}



















end Soboxmeasures



open MeasureTheory Filter Topology Set Function

open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N : ℕ}


variable {m : ℕ}




theorem HasWeakGrad.add_univ {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Sp N → Tgt m} {Df Dg : Sp N → Mat m N}
    (hf : MemLp f p volume) (hDf : MemLp Df p volume)
    (hg : MemLp g p volume) (hDg : MemLp Dg p volume)
    (hwf : HasWeakGrad univ f Df) (hwg : HasWeakGrad univ g Dg) :
    HasWeakGrad univ (f + g) (Df + Dg) := by
  intro ψ hψ hcs hts v
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball (0 : Sp N)
  let U : Set (Sp N) := Metric.ball 0 R
  have hUo : IsOpen U := Metric.isOpen_ball
  have hUb : Bornology.IsBounded U := Metric.isBounded_ball
  have hsub : tsupport ψ ⊆ U := hR
  have hwfU : HasWeakGrad U f Df := by
    intro χ hχ hχc hχs w
    exact hwf χ hχ hχc (hχs.trans (subset_univ U)) w
  have hwgU : HasWeakGrad U g Dg := by
    intro χ hχ hχc hχs w
    exact hwg χ hχ hχc (hχs.trans (subset_univ U)) w
  exact HasWeakGrad.add hUo hUb (hf.restrict U) (hDf.restrict U) (hg.restrict U)
    (hDg.restrict U) hwfU hwgU ψ hψ hcs hsub v


theorem W1p0.add {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B C : Set (Sp N)}
    {u v : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hBA : B ⊆ A) (hCA : C ⊆ A)
    (hu : u ∈ W1p0 p B) (hv : v ∈ W1p0 p C) :
    (u.1 + v.1, u.2 + v.2) ∈ W1p0 p A := by
  rcases hu with ⟨hu0, huLp, huDLp, huweak⟩
  rcases hv with ⟨hv0, hvLp, hvDLp, hvweak⟩
  refine ⟨?_, memLp_add' huLp hvLp, memLp_add' huDLp hvDLp, ?_⟩
  · intro y hy
    simp [hu0 y (fun h => hy (hBA h)), hv0 y (fun h => hy (hCA h))]
  · exact HasWeakGrad.add_univ huLp huDLp hvLp hvDLp huweak hvweak




theorem HasWeakGrad.eq_zero_on_open {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Sp N → Tgt m} {g : Sp N → Mat m N} {B : Set (Sp N)}
    (hB : IsOpen B) (hu : u =ᵐ[volume.restrict B] 0)
    (hg : MemLp g p volume) (hweak : HasWeakGrad univ u g) :
    ∀ᵐ y ∂volume, y ∈ B → g y = 0 := by
  have hu' : ∀ᵐ y ∂volume, y ∈ B → u y = 0 :=
    (ae_restrict_iff' hB.measurableSet).1 hu
  have hcomponent : ∀ j : Fin N, ∀ᵐ y ∂volume, y ∈ B →
      g y (Pi.single j (1 : ℝ)) = 0 := by
    intro j
    let v : Sp N := Pi.single j (1 : ℝ)
    let q : Sp N → Tgt m := fun y => g y v
    have hqLp : MemLp q p volume :=
      hg.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
    have hqLoc : LocallyIntegrable q volume := hqLp.locallyIntegrable Fact.out
    apply hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hqLoc.locallyIntegrableOn B)
    intro ψ hψ hcs hts
    have hleft : (fun y => fderiv ℝ ψ y v • u y) =ᵐ[volume] 0 := by
      filter_upwards [hu'] with y hy
      by_cases hys : y ∈ tsupport ψ
      · rw [hy (hts hys)]
        simp
      · have hder : fderiv ℝ ψ y v = 0 := by
          by_contra h
          have hder' : fderiv ℝ ψ y ≠ 0 := by
            intro hz
            apply h
            rw [hz]
            simp
          exact hys (support_fderiv_subset ℝ (by simpa [Function.mem_support] using hder'))
        simp [hder]
    have hweak' := hweak ψ hψ hcs (hts.trans (subset_univ B)) v
    have htest : ∫ y, ψ y • q y = 0 := by
      have h0 : (∫ y, fderiv ℝ ψ y v • u y) = 0 := by
        simpa using integral_congr_ae hleft
      rw [h0] at hweak'
      simpa [q] using hweak'
    exact htest
  have hcomponents : ∀ᵐ y ∂volume, ∀ j : Fin N, y ∈ B →
      g y (Pi.single j (1 : ℝ)) = 0 := ae_all_iff.2 hcomponent
  filter_upwards [hcomponents] with y hy hyB
  apply (matCoordEquiv m N).injective
  funext ij
  rcases ij with ⟨i, j⟩
  rw [matCoordEquiv_apply]
  have hvec := hy j hyB
  simpa using congrFun hvec i




theorem HasWeakGrad.comp_add {f : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hfg : HasWeakGrad univ f g) (a : Sp N) :
    HasWeakGrad univ (fun y => f (y + a)) (fun y => g (y + a)) := by
  intro ψ hψ hcs _ v
  let ψ' : Sp N → ℝ := fun x => ψ (x + -a)
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := by
    exact hψ.comp (contDiff_id.add contDiff_const)
  have hcs' : HasCompactSupport ψ' :=
    hcs.comp_homeomorph (Homeomorph.addRight (-a))
  have hweak := hfg ψ' hψ' hcs' (subset_univ _) v
  have hleft : (∫ y, fderiv ℝ ψ y v • f (y + a)) =
      ∫ x, fderiv ℝ ψ (x + -a) v • f x := by
    let q : Sp N → Tgt m := fun x => fderiv ℝ ψ (x + -a) v • f x
    have h := (measurePreserving_add_right (volume : Measure (Sp N)) a).integral_comp
      (MeasurableEquiv.addRight a).measurableEmbedding q
    simpa [q, add_assoc, add_comm] using h
  have hright : (∫ y, ψ y • g (y + a) v) =
      ∫ x, ψ (x + -a) • g x v := by
    let q : Sp N → Tgt m := fun x => ψ (x + -a) • g x v
    have h := (measurePreserving_add_right (volume : Measure (Sp N)) a).integral_comp
      (MeasurableEquiv.addRight a).measurableEmbedding q
    simpa [q, add_assoc, add_comm] using h
  have hweak' : (∫ x, fderiv ℝ ψ (x + -a) v • f x) =
      -∫ x, ψ (x + -a) • g x v := by
    simpa [ψ', fderiv_comp_add_right] using hweak
  rw [hleft, hweak', ← hright]


theorem W1p0.comp_add {p : ℝ≥0∞} {U : Set (Sp N)}
    {u : (Sp N → Tgt m) × (Sp N → Mat m N)} (hu : u ∈ W1p0 p U) (a : Sp N) :
    ((fun y => u.1 (y + a)), (fun y => u.2 (y + a))) ∈
      W1p0 p ((fun y => y + a) ⁻¹' U) := by
  rcases hu with ⟨hu0, huLp, huDLp, huweak⟩
  refine ⟨fun y hy => hu0 (y + a) hy, ?_, ?_, huweak.comp_add a⟩
  · exact huLp.comp_measurePreserving (measurePreserving_add_right volume a)
  · exact huDLp.comp_measurePreserving (measurePreserving_add_right volume a)


theorem zero_mem_W1p0 (p : ℝ≥0∞) (A : Set (Sp N)) :
    ((0 : Sp N → Tgt m), (0 : Sp N → Mat m N)) ∈ W1p0 p A := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact (MemLp.zero (ε := Tgt m) (p := p) (μ := volume) :
      MemLp (0 : Sp N → Tgt m) p volume)
  · exact (MemLp.zero (ε := Mat m N) (p := p) (μ := volume) :
      MemLp (0 : Sp N → Mat m N) p volume)
  · intro ψ hψ hcs hts v
    simp









theorem volume_cube_ne_zero' {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) : volume (cube ρ x) ≠ 0 :=
  (volume_cube_pos hρ x).ne'

namespace SubaddCube

variable {S : Set (Sp N) → ℝ≥0∞} {c : ℝ≥0}



























































































































































































































theorem cube_subset_cube {L L' : ℝ} (h : L' ≤ L) (w : Sp N) : cube L' w ⊆ cube L w := by
  intro y hy
  simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo] at hy ⊢
  intro i
  obtain ⟨h1, h2⟩ := hy i
  constructor <;> linarith













theorem volume_cube_diff {L L' : ℝ} (hL : 0 < L) (hL' : 0 ≤ L') (h : L' ≤ L) (w : Sp N) :
    volume (cube L w \ cube L' w) =
      volume (cube L w) * ENNReal.ofReal (1 - (L' / L) ^ N) := by
  rw [measure_sdiff (cube_subset_cube h w) (isOpen_cube _ _).measurableSet.nullMeasurableSet
    (volume_cube_ne_top _ _), volume_cube, volume_cube, ← ENNReal.ofReal_pow hL.le,
    ← ENNReal.ofReal_pow hL', ← ENNReal.ofReal_sub _ (pow_nonneg hL' N),
    ← ENNReal.ofReal_mul (pow_nonneg hL.le N)]
  congr 1
  rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero N hL.ne')]















































end SubaddCube


































namespace SubaddCube

variable {S : Set (Sp N) → ℝ≥0∞} {c : ℝ≥0}



































end SubaddCube



theorem W1p0.ae_grad_eq_zero_off {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Sp N)}
    (hUo : IsOpen U) (hUf : volume (frontier U) = 0)
    {u : (Sp N → Tgt m) × (Sp N → Mat m N)} (hu : u ∈ W1p0 p U) :
    ∀ᵐ y, y ∉ U → u.2 y = 0 := by
  have hBo : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
  have h0 : u.1 =ᵐ[volume.restrict (closure U)ᶜ] 0 :=
    (ae_restrict_iff' hBo.measurableSet).2 (ae_of_all _ fun y hy =>
      hu.1 y fun h => hy (subset_closure h))
  have hB := HasWeakGrad.eq_zero_on_open hBo h0 hu.2.2.1 hu.2.2.2
  have hfr : ∀ᵐ y, y ∉ frontier U := measure_eq_zero_iff_ae_notMem.1 hUf
  filter_upwards [hB, hfr] with y h1 h2 hyU
  exact h1 fun hcl => h2 ⟨hcl, by rwa [hUo.interior_eq]⟩


theorem W1p0.tsum_of_disjoint' {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {O : Set (Sp N)} {Q : ℕ → Set (Sp N)} (hQo : ∀ i, IsOpen (Q i))
    (hQf : ∀ i, volume (frontier (Q i)) = 0)
    (hQd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQO : ∀ i, Q i ⊆ O)
    {u : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hu : ∀ i, u i ∈ W1p0 (ENNReal.ofReal p) (Q i))
    (hsum1 : ∑' i, ∫⁻ y, ‖(u i).1 y‖ₑ ^ p < ⊤) (hsum2 : ∑' i, ∫⁻ y, ‖(u i).2 y‖ₑ ^ p < ⊤) :
    ((fun y => ∑' i, (u i).1 y), (fun y => ∑' i, (Q i).indicator (u i).2 y)) ∈
      W1p0 (ENNReal.ofReal p) O :=
  W1p0.tsum_of_disjoint hQo hQd hQO hu
    (fun i => W1p0.ae_grad_eq_zero_off (hQo i) (hQf i) (hu i)) hsum1 hsum2

end Soboxmeasures


end BenBelgacemBennequin
