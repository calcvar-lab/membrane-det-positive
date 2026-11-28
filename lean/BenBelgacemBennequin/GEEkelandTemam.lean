import BenBelgacemBennequin.GEKuhnMesh
import BenBelgacemBennequin.GEKuhnEstimate
import BenBelgacemBennequin.GEDensity

/-!
# Theorem Ekeland–Temam: `Aff^reg_c` is dense in `W^{1,p}(Σ)`

For `Σ` a bounded open Lipschitz domain and `1 ≤ p < ∞`: approximate `u` by a
compactly supported smooth `f` (`C^∞` density), then `f` by its Kuhn interpolant
`I_h f`, which is in `Aff^reg_c` (`affRegC_pwInterp`), converges uniformly, and
whose derivative converges uniformly off the null set `kuhnBad h`.
-/

namespace BenBelgacemBennequin

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

noncomputable section

/-- The Euclidean form of the Kuhn interpolant. -/
def kuhnE (h : ℝ) (f : Sp 2 → Tgt 3) : E2 → E3 := fun x => toTgt3.symm (pwInterp h f (toSp2 x))

theorem toModel_kuhnE (h : ℝ) (f : Sp 2 → Tgt 3) : toModel (kuhnE h f) = pwInterp h f := by
  funext y; simp [toModel, kuhnE]

/-- A uniform budget for a finite measure. -/
theorem exists_budget {μ : Measure (Sp 2)} (hμ : μ Set.univ ≠ ⊤) (q : ℝ) (hq : 0 ≤ q)
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ μ Set.univ ^ q * ENNReal.ofReal δ ≤ η := by
  have hC : μ Set.univ ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq hμ
  have hT : Tendsto (fun δ : ℝ => μ Set.univ ^ q * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hC)
  obtain ⟨δ, hδ1, hδ2⟩ := ((hT.eventually (ge_mem_nhds hη)).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ2, hδ1⟩

/-- Kuhn interpolation of a smooth compactly supported map, `ε`-form. -/
theorem exists_kuhn_approx {f : Sp 2 → Tgt 3} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfs : HasCompactSupport f) {Ω : Set (Sp 2)} (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧
      eLpNorm (fun x => pwInterp h f x - f x) p (volume.restrict Ω) ≤ η ∧
      eLpNorm (fun x => fderiv ℝ (pwInterp h f) x - fderiv ℝ f x) p
        (volume.restrict Ω) ≤ η := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := hf1.lipschitzWith_of_hasCompactSupport hfs one_ne_zero
  have hD : UniformContinuous (fderiv ℝ f) :=
    (hfs.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (hf1.continuous_fderiv one_ne_zero)
  have hμ : (volume.restrict Ω) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top.ne
  obtain ⟨ε, hε, hεη⟩ := exists_budget hμ p.toReal⁻¹ (inv_nonneg.mpr ENNReal.toReal_nonneg) hη
  obtain ⟨δ, hδ, hb⟩ := exists_pwInterp_value_and_good_derivative_bounds (N := 2) (m := 3)
    two_pos hK (hf1.differentiable one_ne_zero) hD hε
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · refine (eLpNorm_le_of_ae_bound (Eventually.of_forall fun x => ?_)).trans hεη
    exact (hb (δ / 2) (half_pos hδ) (half_lt_self hδ) x).1
  · refine (eLpNorm_le_of_ae_bound ?_).trans hεη
    have hbad : ∀ᵐ x ∂(volume : Measure (Sp 2)), x ∉ kuhnBad (N := 2) (δ / 2) :=
      measure_eq_zero_iff_ae_notMem.mp (volume_kuhnBad _)
    filter_upwards [ae_restrict_of_ae hbad] with x hx
    exact (hb (δ / 2) (half_pos hδ) (half_lt_self hδ) x).2 hx

theorem eLpNorm_sub2_le {E : Type*} [NormedAddCommGroup E] {μ : Measure (Sp 2)}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {a b c : Sp 2 → E} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hc : AEStronglyMeasurable c μ) :
    eLpNorm (fun x => a x - c x) p μ ≤
      eLpNorm (fun x => a x - b x) p μ + eLpNorm (fun x => b x - c x) p μ := by
  have h : (fun x => a x - c x) = (fun x => a x - b x) + (fun x => b x - c x) := by
    funext x; simp only [Pi.add_apply]; abel
  rw [h]
  exact eLpNorm_add_le (ha.sub hb) (hb.sub hc) hp1

/-- `ε`-form of Theorem Ekeland–Temam. -/
theorem exists_affRegC_approx {Ω : Set (Sp 2)} {p : ℝ≥0∞} (u : W1p 2 3 p Ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hLip : IsLipschitzDomain Ω)
    (hp1 : 1 ≤ p) (hpt : p < ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ψ : E2 → E3, AffRegC ψ ∧
      eLpNorm (toModel ψ - u.toFun) p (volume.restrict Ω) ≤ η ∧
      eLpNorm (fun x => fderiv ℝ (toModel ψ) x - u.grad x) p (volume.restrict Ω) ≤ η := by
  set μ := volume.restrict Ω
  have h2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨φ, hφ, hφv, hφd⟩ :=
    exists_smooth_compact_sequence_w1p_lipschitz_enreal hΩ hΩb hLip hp1 hpt u
  obtain ⟨n, hn1, hn2⟩ :=
    ((hφv.eventually_lt_const h2).and (hφd.eventually_lt_const h2)).exists
  set f := φ n
  obtain ⟨h, hh, hv, hd⟩ := exists_kuhn_approx (hφ n).2 (hφ n).1 hΩb p h2
  have hf1 : ContDiff ℝ 1 f := (hφ n).2.of_le (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := hf1.lipschitzWith_of_hasCompactSupport (hφ n).1 one_ne_zero
  have hIc : Continuous (pwInterp h f) := (lipschitzWith_pwInterp hK hh).continuous
  have mfd : ∀ g : Sp 2 → Tgt 3, AEStronglyMeasurable (fderiv ℝ g) μ :=
    fun g => (measurable_fderiv ℝ g).aestronglyMeasurable
  refine ⟨kuhnE h f, affRegC_pwInterp hK (hφ n).1 hh, ?_, ?_⟩
  · rw [toModel_kuhnE]
    calc eLpNorm (fun x => pwInterp h f x - u.toFun x) p μ
        ≤ eLpNorm (fun x => pwInterp h f x - f x) p μ +
          eLpNorm (fun x => f x - u.toFun x) p μ :=
          eLpNorm_sub2_le hp1 hIc.aestronglyMeasurable hf1.continuous.aestronglyMeasurable
            u.memLp.1
      _ ≤ η / 2 + η / 2 := add_le_add hv hn1.le
      _ = η := ENNReal.add_halves η
  · rw [toModel_kuhnE]
    calc eLpNorm (fun x => fderiv ℝ (pwInterp h f) x - u.grad x) p μ
        ≤ eLpNorm (fun x => fderiv ℝ (pwInterp h f) x - fderiv ℝ f x) p μ +
          eLpNorm (fun x => fderiv ℝ f x - u.grad x) p μ :=
          eLpNorm_sub2_le hp1 (mfd _) (mfd _) u.memLp_grad.1
      _ ≤ η / 2 + η / 2 := add_le_add hd hn2.le
      _ = η := ENNReal.add_halves η

/-- **Theorem Ekeland-TemamDensityTheorem** (target statement). -/
theorem ekelandTemamDensity_proof : ekelandTemamDensity := by
  intro Ω p u hΩ hΩb hLip hp1 hpt
  choose ψ hA hv hd using fun n : ℕ =>
    exists_affRegC_approx u hΩ hΩb hLip hp1 hpt
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n))
  refine ⟨ψ, hA, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) hv
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) hd

end

end BenBelgacemBennequin
