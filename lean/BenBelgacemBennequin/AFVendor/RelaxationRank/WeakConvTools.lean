import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.RelaxationRank.Relax

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/
















open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace RelaxationRank

open Homogenization

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}


noncomputable def pairingCLM {p q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {g : α → ℝ} (hg : MemLp g p μ) : Lp ℝ q μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ x, g x * ψ x ∂μ
      map_add' := fun ψ₁ ψ₂ => by
        have hadd := integral_add (hg.integrable_mul (Lp.memLp ψ₁))
          (hg.integrable_mul (Lp.memLp ψ₂))
        simp only [Pi.mul_apply] at hadd
        rw [← hadd]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c ψ] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    (eLpNorm g p μ).toReal
    (fun ψ => by
      change ‖∫ x, g x * ψ x ∂μ‖ ≤ (eLpNorm g p μ).toReal * ‖ψ‖
      rw [Lp.norm_def, ← ENNReal.toReal_mul]
      refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono
        (ENNReal.mul_ne_top hg.eLpNorm_ne_top (Lp.eLpNorm_ne_top ψ)) ?_)
      have h1 : eLpNorm ((⇑ψ : α → ℝ) • g) 1 μ ≤ eLpNorm (⇑ψ : α → ℝ) q μ * eLpNorm g p μ :=
        eLpNorm_smul_le_mul_eLpNorm hg.1 (Lp.aestronglyMeasurable ψ)
      rw [eLpNorm_one_eq_lintegral_enorm, mul_comm] at h1
      refine le_trans (le_of_eq ?_) h1
      refine lintegral_congr fun x => ?_
      rw [ofReal_norm]; simp [mul_comm])

theorem pairingCLM_apply {p q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {g : α → ℝ} (hg : MemLp g p μ) (ψ : Lp ℝ q μ) :
    pairingCLM hg ψ = ∫ x, g x * ψ x ∂μ := rfl


theorem norming_identities {p : ℝ} (hp : 1 < p) (a : ℝ) :
    |a * |a| ^ (p - 2)| = |a| ^ (p - 1) ∧ a * (a * |a| ^ (p - 2)) = |a| ^ p := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < |a| := abs_pos.2 ha
    have h1 : |a| * |a| ^ (p - 2) = |a| ^ (p - 1) := by
      rw [← Real.rpow_one_add' hpos.le (by linarith)]; ring_nf
    refine ⟨by rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _), h1], ?_⟩
    rw [← mul_assoc, ← sq, ← sq_abs, sq, mul_assoc, h1, ← Real.rpow_one_add' hpos.le (by linarith)]
    ring_nf




theorem integral_rpow_bdd_of_pairing {p : ℝ} (hp : 1 < p) {g : ℕ → α → ℝ}
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (h : ∀ ψ : α → ℝ, MemLp ψ (ENNReal.ofReal (p / (p - 1))) μ →
      ∃ C, ∀ n, |∫ x, g n x * ψ x ∂μ| ≤ C) :
    ∃ M : ℝ, ∀ n, ∫ x, |g n x| ^ p ∂μ ≤ M := by
  set q := p / (p - 1) with hq_def
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq1 : 1 < q := (one_lt_div (by linarith)).2 (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by rw [ENNReal.one_le_ofReal]; linarith⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun n => pairingCLM (q := ENNReal.ofReal q) (hg n))
    fun ψ => by
      obtain ⟨C, hC⟩ := h ψ (Lp.memLp ψ)
      exact ⟨C, fun n => by rw [pairingCLM_apply, Real.norm_eq_abs]; exact hC n⟩
  set C'' := max C' 0
  refine ⟨C'' ^ p, fun n => ?_⟩
  set A := ∫ x, |g n x| ^ p ∂μ with hA_def
  have hA0 : 0 ≤ A := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  -- the norming function
  set ψ : α → ℝ := fun x => g n x * |g n x| ^ (p - 2) with hψ_def
  have hgm := (hg n).1.aemeasurable
  have hψm : AEStronglyMeasurable ψ μ :=
    (hgm.mul (hgm.abs.pow_const _)).aestronglyMeasurable
  have hpow : MemLp (fun x => ‖g n x‖ ^ (ENNReal.ofReal (p - 1)).toReal)
      (ENNReal.ofReal p / ENNReal.ofReal (p - 1)) μ :=
    (memLp_norm_rpow_iff (hg n).1 (by simp; linarith) ENNReal.ofReal_ne_top).2 (hg n)
  rw [ENNReal.toReal_ofReal (by linarith), ← ENNReal.ofReal_div_of_pos (by linarith)] at hpow
  have hψL : MemLp ψ (ENNReal.ofReal q) μ := hpow.of_le hψm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, (norming_identities hp _).1, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  -- `T(ψ) = A` and `‖ψ‖ = A^{1/q}`
  have hT : pairingCLM (q := ENNReal.ofReal q) (hg n) (hψL.toLp ψ) = A := by
    rw [pairingCLM_apply, hA_def]
    refine integral_congr_ae ?_
    filter_upwards [hψL.coeFn_toLp] with x hx
    rw [hx, hψ_def]
    exact (norming_identities hp _).2
  have hnorm : ‖hψL.toLp ψ‖ = A ^ (1 / q) := by
    rw [Lp.norm_toLp, hψL.eLpNorm_eq_integral_rpow_norm (by simp; linarith) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show ‖ψ x‖ ^ q = |g n x| ^ p
      rw [Real.norm_eq_abs, (norming_identities hp _).1, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      rw [hq_def]; field_simp
      exact div_self (by linarith)
    · rw [one_div]
  have hle : A ≤ C'' * A ^ (1 / q) := by
    calc A = pairingCLM (q := ENNReal.ofReal q) (hg n) (hψL.toLp ψ) := hT.symm
      _ ≤ ‖pairingCLM (q := ENNReal.ofReal q) (hg n) (hψL.toLp ψ)‖ := Real.le_norm_self _
      _ ≤ ‖pairingCLM (q := ENNReal.ofReal q) (hg n)‖ * ‖hψL.toLp ψ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C'' * A ^ (1 / q) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_right ((hC' n).trans (le_max_left _ _))
            (Real.rpow_nonneg hA0 _)
  rcases hA0.eq_or_lt with hA | hA
  · rw [← hA]; exact Real.rpow_nonneg (le_max_right _ _) _
  · have hsplit : A = A ^ (1 / p) * A ^ (1 / q) := by
      have h1 : 1 / p + 1 / q = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
      rw [← Real.rpow_add hA, h1, Real.rpow_one]
    have h1 : A ^ (1 / p) ≤ C'' := by
      have hpos : 0 < A ^ (1 / q) := Real.rpow_pos_of_pos hA _
      have h2 : A ^ (1 / p) * A ^ (1 / q) ≤ C'' * A ^ (1 / q) := hsplit ▸ hle
      exact le_of_mul_le_mul_right h2 hpos
    calc A = (A ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hA0, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      _ ≤ C'' ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) h1 (by linarith)

section Sobolev

variable {m N : ℕ}

local notation "|" ξ "|F" => matrixFrobeniusNorm ξ


noncomputable def entryCLM (i : Fin m) (j : Fin N) : Mat m N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (Tgt m) (Pi.single j (1 : ℝ)))




theorem memLp_entry {p : ℝ≥0∞} {Ω : Set (Sp N)} (u : W1p N m p Ω) (i : Fin m) (j : Fin N) :
    MemLp (fun x => u.grad x (Pi.single j 1) i) p (volume.restrict Ω) :=
  (entryCLM i j).comp_memLp' u.memLp_grad


theorem weakConv_bdd {p : ℝ} (hp : 1 < p) {Ω : Set (Sp N)}
    {s : ℕ → W1p N m (ENNReal.ofReal p) Ω} {u : W1p N m (ENNReal.ofReal p) Ω}
    (h : WeakConv p s u) :
    ∃ M : ℝ, ∀ n, (∀ i, ∫ x in Ω, |(s n).toFun x i| ^ p ≤ M) ∧
      ∀ i j, ∫ x in Ω, |(s n).grad x (Pi.single j 1) i| ^ p ≤ M := by
  have hbdd : ∀ (f : ℕ → ℝ) (l : ℝ), Tendsto f atTop (𝓝 l) → ∃ C, ∀ n, |f n| ≤ C :=
    fun f l hf => by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto f hf).exists_norm_le
      exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have h1 : ∀ i : Fin m, ∃ M, ∀ n, ∫ x in Ω, |(s n).toFun x i| ^ p ≤ M := fun i =>
    integral_rpow_bdd_of_pairing hp
      (fun n => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp_memLp'
        (s n).memLp)
      (fun ψ hψ => hbdd _ _ ((h ψ hψ).1 i))
  have h2 : ∀ (i : Fin m) (j : Fin N), ∃ M, ∀ n,
      ∫ x in Ω, |(s n).grad x (Pi.single j 1) i| ^ p ≤ M := fun i j =>
    integral_rpow_bdd_of_pairing hp
      (fun n => memLp_entry (s n) i j)
      (fun ψ hψ => hbdd _ _ ((h ψ hψ).2 i j))
  choose M1 hM1 using h1
  choose M2 hM2 using h2
  set M := ∑ i, |M1 i| + ∑ i, ∑ j, |M2 i j|
  have hle1 : ∀ i, M1 i ≤ M := fun i =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (M1 k))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hle2 : ∀ i j, M2 i j ≤ M := fun i j =>
    (le_abs_self _).trans (((Finset.single_le_sum (fun k _ => abs_nonneg (M2 i k))
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M2 i j|)
        (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  exact ⟨M, fun n => ⟨fun i => (hM1 i n).trans (hle1 i),
    fun i j => (hM2 i j n).trans (hle2 i j)⟩⟩


theorem frob_rpow_le_sum {p : ℝ} (hp : 1 ≤ p) (ξ : Mat m N) :
    |ξ|F ^ p ≤ ((Fintype.card (Fin m × Fin N) : ℕ) : ℝ) ^ (p - 1) *
      ∑ ij : Fin m × Fin N, |ξ (Pi.single ij.2 1) ij.1| ^ p := by
  have hF : |ξ|F ≤ ∑ ij : Fin m × Fin N, |ξ (Pi.single ij.2 1) ij.1| := by
    rw [matrixFrobeniusNorm_eq_sqrt_sum]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    have hc : ∀ ij : Fin m × Fin N, matCoordEquiv m N ξ ij = ξ (Pi.single ij.2 1) ij.1 :=
      fun ij => matCoordEquiv_apply ξ ij.1 ij.2
    simp_rw [hc]
    calc ∑ ij : Fin m × Fin N, ξ (Pi.single ij.2 1) ij.1 ^ 2
        = ∑ ij : Fin m × Fin N, |ξ (Pi.single ij.2 1) ij.1| ^ 2 := by simp_rw [sq_abs]
      _ ≤ (∑ ij : Fin m × Fin N, |ξ (Pi.single ij.2 1) ij.1|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  calc |ξ|F ^ p ≤ (∑ ij : Fin m × Fin N, |ξ (Pi.single ij.2 1) ij.1|) ^ p :=
        Real.rpow_le_rpow (by rw [matrixFrobeniusNorm_eq_sqrt_sum]; positivity) hF (by linarith)
    _ = (∑ ij : Fin m × Fin N, |(|ξ (Pi.single ij.2 1) ij.1|)|) ^ p := by simp_rw [abs_abs]
    _ ≤ _ := by
        have := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
          (f := fun ij : Fin m × Fin N => |ξ (Pi.single ij.2 1) ij.1|) hp
        simpa [Finset.card_univ, abs_abs] using this


theorem weakConv_bdd_frob {p : ℝ} (hp : 1 < p) {Ω : Set (Sp N)}
    {s : ℕ → W1p N m (ENNReal.ofReal p) Ω} {u : W1p N m (ENNReal.ofReal p) Ω}
    (h : WeakConv p s u) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ n, ∫⁻ x in Ω, ENNReal.ofReal (|(s n).grad x|F ^ p) ≤ M := by
  obtain ⟨M, hM⟩ := weakConv_bdd hp h
  set K : ℝ := ((Fintype.card (Fin m × Fin N) : ℕ) : ℝ) ^ (p - 1)
  refine ⟨ENNReal.ofReal K * ∑ _ij : Fin m × Fin N, ENNReal.ofReal M,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top),
    fun n => ?_⟩
  have hint : ∀ ij : Fin m × Fin N, ∫⁻ x in Ω, ENNReal.ofReal
      (|(s n).grad x (Pi.single ij.2 1) ij.1| ^ p) ≤ ENNReal.ofReal M := by
    intro ij
    have hL := memLp_entry (s n) ij.1 ij.2
    have hi := hL.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at hi
    simp only [Real.norm_eq_abs] at hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
      Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal ((hM n).2 ij.1 ij.2)
  calc ∫⁻ x in Ω, ENNReal.ofReal (|(s n).grad x|F ^ p)
      ≤ ∫⁻ x in Ω, ENNReal.ofReal K * ∑ ij : Fin m × Fin N,
          ENNReal.ofReal (|(s n).grad x (Pi.single ij.2 1) ij.1| ^ p) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (frob_rpow_le_sum hp.le _)
    _ = ENNReal.ofReal K * ∑ ij : Fin m × Fin N, ∫⁻ x in Ω,
          ENNReal.ofReal (|(s n).grad x (Pi.single ij.2 1) ij.1| ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_finsetSum' _ fun ij _ => ?_
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          ((memLp_entry (s n) ij.1 ij.2).1.aemeasurable.abs.pow_const _)
    _ ≤ _ := by gcongr with ij; exact hint ij

end Sobolev

end RelaxationRank


end BenBelgacemBennequin
