import BenBelgacemBennequin.GEBis
import BenBelgacemBennequin.GESmoothDensityEnreal

/-!
# Theorem GEdensityTheo: assembly

`Aff^reg_li(Σ;ℝ³)` is dense in `W^{1,p}(Σ;ℝ³)` (`Σ` bounded open Lipschitz,
`1 ≤ p < ∞`). Following the article, the proof is a chain of three
approximations:

1. `C^∞` density in `W^{1,p}(Σ)` on a Lipschitz domain
   (`exists_smooth_compact_sequence_w1p_lipschitz_enreal`);
2. Theorem GEapproxTheo-bis: a `C¹` map is a `W^{1,p}` limit of `C¹`
   immersions of `Σ̄` (`gromovEliashbergBis_of_whitney`);
3. Proposition ElementsFinisProp: a `C¹` immersion of `Σ̄` is a `W^{1,∞}` limit
   of locally injective `Aff^reg_c` maps; on the bounded set `Σ` the
   `W^{1,∞}` convergence implies the `W^{1,p}` one.

The iterated limits are replaced by an `η/3` budget.
-/

namespace BenBelgacemBennequin

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

noncomputable section

theorem eLpNorm_sub3_le {E : Type*} [NormedAddCommGroup E] {μ : Measure (Sp 2)}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {a b c d : Sp 2 → E} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hc : AEStronglyMeasurable c μ)
    (hd : AEStronglyMeasurable d μ) :
    eLpNorm (fun x => a x - d x) p μ ≤
      eLpNorm (fun x => a x - b x) p μ + eLpNorm (fun x => b x - c x) p μ +
        eLpNorm (fun x => c x - d x) p μ := by
  have h : (fun x => a x - d x) =
      (fun x => a x - b x) + (fun x => b x - c x) + (fun x => c x - d x) := by
    funext x; simp only [Pi.add_apply]; abel
  rw [h]
  calc _ ≤ eLpNorm ((fun x => a x - b x) + (fun x => b x - c x)) p μ +
        eLpNorm (fun x => c x - d x) p μ :=
        eLpNorm_add_le ((ha.sub hb).add (hb.sub hc)) (hc.sub hd) hp1
    _ ≤ _ := by gcongr; exact eLpNorm_add_le (ha.sub hb) (hb.sub hc) hp1

theorem continuous_toModel_of_affRegC {ψ : E2 → E3} (hψ : AffRegC ψ) :
    Continuous (toModel ψ) :=
  toTgt3.continuous.comp (hψ.1.comp toSp2.symm.continuous)

/-- `ε`-form of Theorem GEdensityTheo. -/
theorem exists_affRegLi_approx (hW : WhitneyTypicalDensity) (hEF : elementsFinisProp)
    {Ω : Set (Sp 2)} {p : ℝ≥0∞} (u : W1p 2 3 p Ω) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω) (hp1 : 1 ≤ p)
    (hpt : p < ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ψ : E2 → E3, AffRegC ψ ∧ LocallyInjectiveOn ψ (toSp2.symm '' closure Ω) ∧
      (∃ K : ℝ≥0, LipschitzWith K (toModel ψ)) ∧
      eLpNorm (toModel ψ - u.toFun) p (volume.restrict Ω) ≤ η ∧
      eLpNorm (fun x => fderiv ℝ (toModel ψ) x - u.grad x) p (volume.restrict Ω) ≤ η := by
  set μ := volume.restrict Ω
  have h3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  -- Step 1: smooth density.
  obtain ⟨φ, hφ, hφv, hφd⟩ :=
    exists_smooth_compact_sequence_w1p_lipschitz_enreal hΩ hΩb hLip hp1 hpt u
  obtain ⟨n, hn1, hn2⟩ :=
    ((hφv.eventually_lt_const h3).and (hφd.eventually_lt_const h3)).exists
  set f := φ n
  have hf1 : ContDiff ℝ 1 f := (hφ n).2.of_le (by exact_mod_cast le_top)
  -- Step 2: Theorem GEapproxTheo-bis.
  obtain ⟨g, hg, hgJ, hgv, hgd⟩ :=
    gromovEliashbergBis_of_whitney hW Ω p f hΩ hΩb hp1 hpt hf1
  obtain ⟨k, hk1, hk2⟩ :=
    ((hgv.eventually_lt_const h3).and (hgd.eventually_lt_const h3)).exists
  -- Step 3: Proposition ElementsFinisProp, `W^{1,∞} ⊂ W^{1,p}` on bounded `Σ`.
  obtain ⟨ψ, hψA, hψI, hψLip, hψv, hψd⟩ := hEF Ω (g k) hΩ hΩb (hg k) (hgJ k)
  set C := μ Set.univ ^ (1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := by
    have hfin : μ Set.univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top.ne
    exact ENNReal.rpow_ne_top_of_nonneg (by simp [ENNReal.toReal_nonneg]) hfin
  have hlimv := ENNReal.Tendsto.mul_const hψv (Or.inr hC)
  have hlimd := ENNReal.Tendsto.mul_const hψd (Or.inr hC)
  rw [zero_mul] at hlimv hlimd
  obtain ⟨j, hj1, hj2⟩ :=
    ((hlimv.eventually_lt_const h3).and (hlimd.eventually_lt_const h3)).exists
  have hψc := continuous_toModel_of_affRegC (hψA j)
  have hfc : Continuous f := (hφ n).2.continuous
  have hgc : Continuous (g k) := (hg k).continuous
  have hpinf : p ≤ ⊤ := le_top
  have mfd : ∀ h : Sp 2 → Tgt 3, AEStronglyMeasurable (fderiv ℝ h) μ :=
    fun h => (measurable_fderiv ℝ h).aestronglyMeasurable
  refine ⟨ψ j, hψA j, hψI j, hψLip j, ?_, ?_⟩
  · have hpj : eLpNorm (fun x => toModel (ψ j) x - g k x) p μ ≤ η / 3 :=
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpinf
        (hψc.sub hgc).aestronglyMeasurable).trans hj1.le
    calc eLpNorm (fun x => toModel (ψ j) x - u.toFun x) p μ
        ≤ eLpNorm (fun x => toModel (ψ j) x - g k x) p μ +
          eLpNorm (fun x => g k x - f x) p μ + eLpNorm (fun x => f x - u.toFun x) p μ :=
          eLpNorm_sub3_le hp1 hψc.aestronglyMeasurable hgc.aestronglyMeasurable
            hfc.aestronglyMeasurable u.memLp.1
      _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hpj hk1.le) hn1.le
      _ = η := ENNReal.add_thirds η
  · have hpj : eLpNorm (fun x => fderiv ℝ (toModel (ψ j)) x - fderiv ℝ (g k) x) p μ ≤
        η / 3 :=
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpinf
        ((mfd _).sub (mfd _))).trans hj2.le
    calc eLpNorm (fun x => fderiv ℝ (toModel (ψ j)) x - u.grad x) p μ
        ≤ eLpNorm (fun x => fderiv ℝ (toModel (ψ j)) x - fderiv ℝ (g k) x) p μ +
          eLpNorm (fun x => fderiv ℝ (g k) x - fderiv ℝ f x) p μ +
          eLpNorm (fun x => fderiv ℝ f x - u.grad x) p μ :=
          eLpNorm_sub3_le hp1 (mfd _) (mfd _) (mfd _) u.memLp_grad.1
      _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hpj hk2.le) hn2.le
      _ = η := ENNReal.add_thirds η

/-- **Theorem GEdensityTheo** (target statement), from Whitney's theorem and
Proposition ElementsFinisProp. -/
theorem gromovEliashbergDensity_of_whitney_elementsFinis (hW : WhitneyTypicalDensity)
    (hEF : elementsFinisProp) : gromovEliashbergDensity := by
  intro Ω p u hΩ hΩb hLip hp1 hpt
  choose ψ hA hI hLip hv hd using fun n : ℕ =>
    exists_affRegLi_approx hW hEF u hΩ hΩb hLip hp1 hpt
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n))
  refine ⟨ψ, hA, hI, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) hv
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) hd

end

end BenBelgacemBennequin
