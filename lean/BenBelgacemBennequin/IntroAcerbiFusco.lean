import BenBelgacemBennequin.IntroRankOne
import BenBelgacemBennequin.IntroChapter2
import BenBelgacemBennequin.IntroMembraneDacorogna
import BenBelgacemBennequin.AFVendor.RelaxationRank.RelaxLower

set_option maxHeartbeats 500000

/-! Acerbi--Fusco lower semicontinuity in the membrane dimensions. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open Homogenization
open BenBelgacemBennequin.RelaxationRank

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- The article's dual-field definition of weak convergence implies the componentwise convention
used in Relaxation-rank.  Each scalar test is paired with the continuous coordinate projection. -/
theorem relaxationRankWeakConv_of_weakW1pTendsto
    {p : ℝ} {Ω : Set (Sp 2)}
    (u : ℕ → W1p 2 3 (ENNReal.ofReal p) Ω)
    (v : W1p 2 3 (ENNReal.ofReal p) Ω)
    (hweak : WeakW1pTendsto (ENNReal.ofReal p) Ω u v) (hp : 1 < p) :
    WeakConv p u v := by
  intro ψ hψ
  constructor
  · intro i
    let P : Tgt 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let ℓ : Sp 2 → (Tgt 3 →L[ℝ] ℝ) := fun x => ψ x • P
    have hℓ : MemLp ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
      refine ⟨hψ.aestronglyMeasurable.smul_const P, ?_⟩
      have hbound : ∀ᵐ x ∂(volume.restrict Ω), ‖ℓ x‖ ≤ ‖P‖ * ‖ψ x‖ := by
        filter_upwards [] with x
        change ‖ψ x • P‖ ≤ ‖P‖ * ‖ψ x‖
        calc
          ‖ψ x • P‖ ≤ ‖ψ x‖ * ‖P‖ := ContinuousLinearMap.opNorm_smul_le _ _
          _ = ‖P‖ * ‖ψ x‖ := mul_comm _ _
      have hnorm : eLpNorm ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤
          ENNReal.ofReal ‖P‖ * eLpNorm ψ (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict Ω) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := ℓ) (g := ψ) (c := ‖P‖)
          hbound (ENNReal.ofReal (p / (p - 1)))
      exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr hψ.eLpNorm_ne_top))
    have hpqR : Real.HolderConjugate p (p / (p - 1)) :=
      Real.HolderConjugate.conjExponent hp
    have hpq : ENNReal.HolderConjugate (ENNReal.ofReal p)
        (ENNReal.ofReal (p / (p - 1))) := hpqR.ennrealOfReal
    have hconj : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal (p / (p - 1)))⁻¹ = 1 :=
      ENNReal.holderConjugate_iff.mp hpq
    have hconv := hweak.1 (ENNReal.ofReal (p / (p - 1))) ℓ hconj hℓ
    have hseq : (fun n => ∫ x in Ω, ℓ x ((u n).toFun x)) = fun n =>
        ∫ x in Ω, (u n).toFun x i * ψ x := by
      funext n
      apply integral_congr_ae
      filter_upwards [] with x
      simp [ℓ, P, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    have hlim : ∫ x in Ω, ℓ x (v.toFun x) = ∫ x in Ω, v.toFun x i * ψ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp [ℓ, P, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    have hconv' : Tendsto (fun n => ∫ x in Ω, (u n).toFun x i * ψ x) atTop
        (𝓝 (∫ x in Ω, v.toFun x i * ψ x)) := by
      simpa only [hseq, hlim] using hconv
    exact hconv'
  · intro i j
    let P : Mat 3 2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.apply ℝ (Tgt 3) (Pi.single j (1 : ℝ)))
    let ℓ : Sp 2 → (Mat 3 2 →L[ℝ] ℝ) := fun x => ψ x • P
    have hcoord (A : Mat 3 2) : P A = A (Pi.single j 1) i := by
      rfl
    have hℓ : MemLp ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
      refine ⟨hψ.aestronglyMeasurable.smul_const P, ?_⟩
      have hbound : ∀ᵐ x ∂(volume.restrict Ω), ‖ℓ x‖ ≤ ‖P‖ * ‖ψ x‖ := by
        filter_upwards [] with x
        change ‖ψ x • P‖ ≤ ‖P‖ * ‖ψ x‖
        calc
          ‖ψ x • P‖ ≤ ‖ψ x‖ * ‖P‖ := ContinuousLinearMap.opNorm_smul_le _ _
          _ = ‖P‖ * ‖ψ x‖ := mul_comm _ _
      have hnorm : eLpNorm ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤
          ENNReal.ofReal ‖P‖ * eLpNorm ψ (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict Ω) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := ℓ) (g := ψ) (c := ‖P‖)
          hbound (ENNReal.ofReal (p / (p - 1)))
      exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr hψ.eLpNorm_ne_top))
    have hpqR : Real.HolderConjugate p (p / (p - 1)) :=
      Real.HolderConjugate.conjExponent hp
    have hpq : ENNReal.HolderConjugate (ENNReal.ofReal p)
        (ENNReal.ofReal (p / (p - 1))) := hpqR.ennrealOfReal
    have hconj : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal (p / (p - 1)))⁻¹ = 1 :=
      ENNReal.holderConjugate_iff.mp hpq
    have hconv := hweak.2 (ENNReal.ofReal (p / (p - 1))) ℓ hconj hℓ
    have hseq : (fun n => ∫ x in Ω, ℓ x ((u n).grad x)) = fun n =>
        ∫ x in Ω, (u n).grad x (Pi.single j 1) i * ψ x := by
      funext n
      apply integral_congr_ae
      filter_upwards [] with x
      change (ψ x • P) ((u n).grad x) = _
      rw [smul_apply, hcoord]
      simp [smul_eq_mul, mul_comm]
    have hlim : ∫ x in Ω, ℓ x (v.grad x) =
        ∫ x in Ω, v.grad x (Pi.single j 1) i * ψ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      change (ψ x • P) (v.grad x) = _
      rw [smul_apply, hcoord]
      simp [smul_eq_mul, mul_comm]
    have hconv' : Tendsto
        (fun n => ∫ x in Ω, (u n).grad x (Pi.single j 1) i * ψ x) atTop
        (𝓝 (∫ x in Ω, v.grad x (Pi.single j 1) i * ψ x)) := by
      simpa only [hseq, hlim] using hconv
    exact hconv'

/-- **Acerbi--Fusco, `m=3`, `N=2`**, derived from the proved weak lower-semicontinuity theorem
for the affine cell envelope.  For a quasiconvex integrand, the affine cell envelope is the
integrand itself; the cited Acerbi--Fusco theorem is therefore not needed. -/
theorem acerbiFuscoTheorem2_proof : acerbiFuscoTheorem2 := by
  intro p Ω W hΩ hp _hW _hfinite hWqc hGrowth u v hweak
  have hWeakConv : WeakConv p u v :=
    relaxationRankWeakConv_of_weakW1pTendsto u v hweak hp
  have hZaff : Homogenization.Zaff W = W := by
    funext F
    calc
      Homogenization.Zaff W F = ZW W F := (ZW_eq_Zaff (W := W) F).symm
      _ = W F := ZW_eq_of_isQuasiconvex hWqc F
  obtain ⟨c, hc, hbound⟩ := hGrowth
  have hZgrowth : ∀ F : Mat 3 2,
      Homogenization.Zaff W F ≤ ENNReal.ofReal
        (c * (1 + matrixFrobeniusNorm F ^ p)) := by
    intro F
    rw [hZaff]
    exact hbound F
  have hLSC := lsc_Zaff_weak (m := 3) (N := 2) hp hc.le hZgrowth
    hΩ.1 hΩ.2.1 hWeakConv
  simpa only [energy, hZaff] using hLSC

/-- The classical-input record is inhabited: its Acerbi--Fusco field is discharged by the
3×2 lower-semicontinuity proof above. -/
theorem introClassicalInputs_proof : IntroClassicalInputs :=
  ⟨acerbiFuscoTheorem2_proof⟩

/-- `GeneralThRelax` in the plane, now with no cited Acerbi--Fusco hypothesis. -/
theorem generalThRelax_3x2_proof
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v =
        ∫⁻ x in Ω, QW W (v.grad x) :=
  generalThRelax_3x2 acerbiFuscoTheorem2_proof p Ω W hΩ hp hZGrowth hCoer

/-- `GeneralThRelax-bis` in the plane, with the Acerbi--Fusco input discharged. -/
theorem generalThRelax_bis_3x2_proof
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    (∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v =
        relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v) ∧
    (∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v = energy (ZW W) v) :=
  generalThRelax_bis_3x2 acerbiFuscoTheorem2_proof p Ω W hΩ hp hZGrowth hCoer

/-- `FundamentalLemmma1`'s affine-relaxation equality with no external lower-semicontinuity input. -/
theorem fundamentalLemmma1_affine_relaxations_equal_proof
    (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞)
    (hΩ : GoodDomain Ω) (hp : 1 < p)
    (hZGrowth : HasGrowth p (ZW W)) (hCoer : IsCoercive p W) :
    ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
      affineRelaxedEnergy (ENNReal.ofReal p) Ω W v =
        affineRelaxedEnergy (ENNReal.ofReal p) Ω (ZW W) v :=
  fundamentalLemmma1_affine_relaxations_equal acerbiFuscoTheorem2_proof
    p Ω W hΩ hp hZGrowth hCoer

/-- Dacorogna's `3×2` formula, with its lower-semicontinuity step proved above. -/
theorem dacorognaFormula_3x2_proof :
    ∀ (p : ℝ) (Ω : Set (Sp 2)) (W : Mat 3 2 → ℝ≥0∞),
      GoodDomain Ω → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) →
      HasGrowth p W → IsCoercive p W →
      QW W = ZW W ∧ ∀ v : W1p 2 3 (ENNReal.ofReal p) Ω,
        relaxedEnergy (ENNReal.ofReal p) Ω W v =
          ∫⁻ x in Ω, QW W (v.grad x) :=
  dacorognaFormula_3x2_of_acerbiFusco2 acerbiFuscoTheorem2_proof

/-- The dimension-specific Dacorogna theorem is now unconditional. -/
theorem dacorognaTheorem2_proof : dacorognaTheorem2 :=
  dacorognaTheorem2_of_acerbiFuscoTheorem2 acerbiFuscoTheorem2_proof

end

end BenBelgacemBennequin
