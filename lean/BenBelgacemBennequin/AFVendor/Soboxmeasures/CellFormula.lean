import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Scaling
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Subadditive

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/









open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}


noncomputable def cellEnergy (p : ℝ≥0∞) (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    (ξ : Mat m N) (v : Rl l) (A : Set (Sp N)) : ℝ≥0∞ :=
  ⨅ φg ∈ (W1p0 p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
    ⨅ (ψ : Sp N → Rl l) (_ : IntegrableOn ψ A) (_ : ∫ x in A, ψ x = 0),
      ∫⁻ x in A, f x (ξ + φg.2 x) (v + ψ x)


noncomputable def qcEnvelope (p : ℝ) (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    (x : Sp N) (ξ : Mat m N) (v : Rl l) : ℝ≥0∞ :=
  cellEnergy (ENNReal.ofReal p) (fun _ => f x) ξ v (cube 1 0)






theorem meps_eq_cellEnergy {p : ℝ≥0∞} (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    (ξ : Mat m N) (v : Rl l) {A : Set (Sp N)} (hA : volume A ≠ ⊤) :
    meps p f (fun _ => ξ) ((volume A).toReal • v) A = cellEnergy p f ξ v A := by
  have hv : IntegrableOn (fun _ : Sp N => v) A := integrableOn_const hA
  apply le_antisymm
  · refine le_iInf₂ fun φg hφg => le_iInf fun ψ => le_iInf₂ fun hψ hψ0 => ?_
    have hm : ∫ x in A, (v + ψ x) = (volume A).toReal • v := by
      rw [integral_add hv hψ, hψ0, add_zero, integral_const]
      simp [measureReal_def]
    exact iInf₂_le_of_le φg hφg
      (iInf_le_of_le (fun x => v + ψ x) (iInf₂_le_of_le (hv.add hψ) hm le_rfl))
  · refine le_iInf₂ fun φg hφg => le_iInf fun g => le_iInf₂ fun hg hgm => ?_
    have hm : ∫ x in A, (g x - v) = 0 := by
      rw [integral_sub hg hv, hgm, integral_const]
      simp [measureReal_def]
    refine iInf₂_le_of_le φg hφg
      (iInf_le_of_le (fun x => g x - v) (iInf₂_le_of_le (hg.sub hv) hm ?_))
    simp only [add_sub_cancel]
    exact le_rfl










theorem cellEnergy_le {p : ℝ≥0∞} (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    (ξ : Mat m N) (v : Rl l) (A : Set (Sp N)) :
    cellEnergy p f ξ v A ≤ ∫⁻ x in A, f x ξ v := by
  refine iInf₂_le_of_le (0, 0) (zero_mem_W1p0 p A)
    (iInf_le_of_le 0 (iInf₂_le_of_le (integrable_zero _ _ _) (by simp) ?_))
  simp


theorem measurePreserving_smul_add {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) :
    MeasurePreserving (fun y : Sp N => ρ • y + x) volume
      (ENNReal.ofReal |(ρ ^ N)⁻¹| • volume) := by
  refine ⟨(measurable_const_smul ρ).add_const x, ?_⟩
  change Measure.map ((fun y : Sp N => y + x) ∘ (fun y => ρ • y)) volume = _
  rw [← Measure.map_map (measurable_add_const x) (measurable_const_smul ρ),
    Measure.map_addHaar_smul _ hρ.ne', finrank_Sp, Measure.map_smul,
    (measurePreserving_add_right (volume : Measure (Sp N)) x).map_eq]


theorem cellEnergy_pullback_le {p : ℝ≥0∞} (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) (ξ : Mat m N) (v : Rl l) (A : Set (Sp N)) :
    cellEnergy p (fun y => f (ρ • y + x)) ξ v ((fun y => ρ • y + x) ⁻¹' A) ≤
      ENNReal.ofReal |(ρ ^ N)⁻¹| * cellEnergy p f ξ v A := by
  have ha0 : ENNReal.ofReal |(ρ ^ N)⁻¹| ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, abs_nonpos_iff]
    exact inv_ne_zero (pow_ne_zero _ hρ.ne')
  have haT : ENNReal.ofReal |(ρ ^ N)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmp := measurePreserving_smul_add hρ x
  have hemb : MeasurableEmbedding (fun y : Sp N => ρ • y + x) :=
    (MeasurableEquiv.addRight x).measurableEmbedding.comp
      (MeasurableEquiv.smul₀ ρ hρ.ne').measurableEmbedding
  unfold cellEnergy
  simp only [ENNReal.mul_iInf_of_ne ha0 haT]
  refine le_iInf₂ fun φg hφg => le_iInf fun ψ => le_iInf₂ fun hψ hψ0 => ?_
  have hu := W1p0.rescale (W1p0.comp_add hφg x) hρ.ne'
  have hψi : IntegrableOn ψ A (ENNReal.ofReal |(ρ ^ N)⁻¹| • volume) := by
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact hψ.smul_measure haT
  have hψi' := (hmp.integrableOn_comp_preimage hemb).2 hψi
  have hψ0' : ∫ y in (fun y => ρ • y + x) ⁻¹' A, ψ (ρ • y + x) = 0 := by
    rw [hmp.setIntegral_preimage_emb hemb ψ A, Measure.restrict_smul,
      integral_smul_measure, hψ0, smul_zero]
  refine iInf₂_le_of_le _ hu (iInf_le_of_le (fun y => ψ (ρ • y + x))
    (iInf₂_le_of_le hψi' hψ0' ?_))
  have he := hmp.setLIntegral_comp_preimage_emb hemb
    (fun y => f y (ξ + φg.2 y) (v + ψ y)) A
  rw [Measure.restrict_smul, lintegral_smul_measure] at he
  exact he.le


theorem cellEnergy_pullback {p : ℝ≥0∞} (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) (ξ : Mat m N) (v : Rl l) (A : Set (Sp N)) :
    cellEnergy p (fun y => f (ρ • y + x)) ξ v ((fun y => ρ • y + x) ⁻¹' A) =
      ENNReal.ofReal |(ρ ^ N)⁻¹| * cellEnergy p f ξ v A := by
  refine le_antisymm (cellEnergy_pullback_le f hρ x ξ v A) ?_
  have hback := cellEnergy_pullback_le (p := p) (fun y => f (ρ • y + x)) (inv_pos.2 hρ)
    (-(ρ⁻¹ • x)) ξ v ((fun y => ρ • y + x) ⁻¹' A)
  have hinv : ∀ y : Sp N, ρ • (ρ⁻¹ • y + -(ρ⁻¹ • x)) + x = y := by
    intro y
    simp [smul_add, smul_smul, hρ.ne']
  have hpre : (fun y => ρ⁻¹ • y + -(ρ⁻¹ • x)) ⁻¹'
      ((fun y => ρ • y + x) ⁻¹' A) = A := by
    ext y
    simp only [mem_preimage, hinv]
  simp only [hpre, hinv] at hback
  have hfac : ENNReal.ofReal |(ρ ^ N)⁻¹| * ENNReal.ofReal |((ρ⁻¹) ^ N)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), inv_pow, inv_inv,
      abs_of_pos (pow_pos hρ _), abs_of_pos (inv_pos.2 (pow_pos hρ _)),
      inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal |(ρ ^ N)⁻¹|)) hback
  rwa [← mul_assoc, hfac, one_mul] at h


theorem preimage_smul_add_cube {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) :
    (fun y => ρ • y + x) ⁻¹' cube ρ x = cube 1 0 := by
  ext y
  simp only [cube, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_Ioo,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_sub, zero_add]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith


theorem ratioReg_eq_cellEnergy {p : ℝ≥0∞} (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) (ξ : Mat m N) (v : Rl l) :
    ratioReg p f x ξ v ρ =
      cellEnergy p (fun y => f (ρ • y + x)) ξ v (cube 1 0) := by
  rw [ratioReg, meps_eq_cellEnergy f ξ v (isBounded_cube ρ x).measure_lt_top.ne]
  have h := cellEnergy_pullback (p := p) f hρ x ξ v (cube ρ x)
  rw [preimage_smul_add_cube hρ x] at h
  rw [h, volume_cube, ← ENNReal.ofReal_pow hρ.le]
  rw [abs_of_pos (inv_pos.2 (pow_pos hρ _)), ENNReal.ofReal_inv_of_pos (pow_pos hρ _)]
  rw [div_eq_mul_inv, mul_comm]


theorem qcEnvelope_le (p : ℝ) (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    (x : Sp N) (ξ : Mat m N) (v : Rl l) : qcEnvelope p f x ξ v ≤ f x ξ v := by
  simpa [qcEnvelope, volume_cube] using
    (cellEnergy_le (p := ENNReal.ofReal p) (fun _ => f x) ξ v (cube 1 0))


theorem qcEnvelope_lt_top {p : ℝ} {Ω : Set (Sp N)}
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω (fun _ => f))
    {x : Sp N} (hx : x ∈ Ω) (ξ : Mat m N) (v : Rl l) : qcEnvelope p f x ξ v < ⊤ := by
  obtain ⟨_, c, C, hc, hC, hg⟩ := hgrowth
  exact (qcEnvelope_le p f x ξ v).trans_lt
    ((hg 1 (by norm_num) x hx ξ v).2.trans_lt ENNReal.ofReal_lt_top)









end Soboxmeasures


end BenBelgacemBennequin
