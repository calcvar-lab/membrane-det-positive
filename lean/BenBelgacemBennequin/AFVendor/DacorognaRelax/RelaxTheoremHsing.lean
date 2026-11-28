import Mathlib
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.RelaxTheorem

namespace BenBelgacemBennequin

set_option autoImplicit true
set_option maxHeartbeats 800000 in

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/















open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DacorognaRelax

open Soboxmeasures

variable {N m l : ℕ}



theorem relax_theorem_hsing [NeZero N] [NeZero m] [NeZero l] {p : ℝ} {Ω : Set (Sp N)}
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} (hp : 1 < p) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hgrowth : GrowthC1 p Ω fε) (hHreg : Hreg p Ω fε)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l}
    {νs : VectorMeasure (Sp N) (Rl l)} {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w)
    (hsg : ∀ᵐ x ∂(νs.variation.restrict O),
      limsup (fun ρ => limsup (fun ε => ratioSing (ENNReal.ofReal p) (fε ε) νs.variation x (w x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0) ≤
      liminf (fun ρ => liminf (fun ε => ratioSing (ENNReal.ofReal p) (fε ε) νs.variation x (w x) ρ)
        (𝓝[>] 0)) (𝓝[>] 0)) :
    Iminus fε u ν O = I0 p fε u.grad g νs w O ∧
    Iplus fε u ν O = I0 p fε u.grad g νs w O ∧
    AEMeasurable (fun x => f0 p fε x (u.grad x) (g x)) (volume.restrict O) ∧
    (∫⁻ x in O, f0 p fε x (u.grad x) (g x)) < ⊤ ∧
    AEMeasurable (fun x => f0s p fε νs.variation x (w x)) (νs.variation.restrict O) ∧
    (∫⁻ x in O, f0s p fε νs.variation x (w x) ∂νs.variation) < ⊤ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [ENNReal.one_le_ofReal]; linarith⟩
  have hp0 : 0 < p := by linarith
  set μ := (muOf νs).restrict Ω with hμ_def
  set D : Sp N → ℝ := fun x => (Dlower μ Ω (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal
    with hD_def
  have hVP := vitali_pre hΩo hΩb hgrowth u hdec
  have hDm : Measurable D := hVP.2.1
  have hDv : IntegrableOn D O volume := (hVP.2.2.1 volume (by simp)).2.mono_set hOΩ
  have hDs : IntegrableOn D O νs.variation := (hVP.2.2.1 νs.variation (by simp)).2.mono_set hOΩ
  have hup := local_bound_upper hΩo hΩb hgrowth u hdec
  have hfinI := Soboxmeasures.finiteness hp0 hΩo hΩb hgrowth u ν hOo hOΩ
  have hIT : Iminus fε u ν O < ⊤ := hfinI.1.trans_lt hfinI.2
  have hgi := hdec.1
  have hsupp := hdec.2.1
  have hsing := hdec.2.2.1
  have hwi := hdec.2.2.2.2.1
  have hw1 := hdec.2.2.2.2.2.2
  have := isFiniteMeasure_variation νs
  set a : Sp N → ℝ≥0∞ := fun x => ENNReal.ofReal (D x) with ha_def
  have ham : Measurable a := ENNReal.measurable_ofReal.comp hDm
  -- `Ψ ≤ f₀ ≤ h_σ`
  have hav : ∀ᵐ x ∂(volume.restrict O), a x ≤ f0 p fε x (u.grad x) (g x) :=
    ae_restrict_of_ae_restrict_of_subset hOΩ hup.1
  have has : ∀ᵐ x ∂(νs.variation.restrict O), a x ≤ f0s p fε νs.variation x (w x) :=
    ae_restrict_of_ae_restrict_of_subset hOΩ hup.2
  have hreg := hHreg O hOo hOne hOΩ u g hgi.integrableOn
  have hper : ∀ n : ℕ, ∃ hv hs : Sp N → ℝ≥0∞, AEMeasurable hv (volume.restrict O) ∧
      AEMeasurable hs (νs.variation.restrict O) ∧
      (∀ᵐ x ∂(volume.restrict O), f0 p fε x (u.grad x) (g x) ≤ hv x) ∧
      (∀ᵐ x ∂(νs.variation.restrict O), f0s p fε νs.variation x (w x) ≤ hs x) ∧
      (∫⁻ x in O, hv x) + ∫⁻ x in O, hs x ∂νs.variation ≤
        Iminus fε u ν O + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hLB := lower_bound_global hΩo hΩb hgrowth hOo hOΩ u hdec hη
    rcases hLB with ⟨εs, hLB⟩
    rcases hLB with ⟨us, hLB⟩
    rcases hLB with ⟨νn, hLB⟩
    rcases hLB with ⟨gn, hLB⟩
    rcases hLB with ⟨Θ, hLB⟩
    rcases hLB with ⟨νbar, hLB⟩
    rcases hLB with ⟨hεpos, hLB⟩
    rcases hLB with ⟨hεs, hLB⟩
    rcases hLB with ⟨_, hLB⟩
    rcases hLB with ⟨hu, hLB⟩
    rcases hLB with ⟨hν, hLB⟩
    rcases hLB with ⟨hgn, hLB⟩
    rcases hLB with ⟨_, hLB⟩
    rcases hLB with ⟨_, hLB⟩
    rcases hLB with ⟨hΘfin, hLB⟩
    rcases hLB with ⟨_, hLB⟩
    rcases hLB with ⟨hΘ, hLB⟩
    rcases hLB with ⟨_, hLB⟩
    rcases hLB with ⟨hint, hLB⟩
    rcases hLB with ⟨hae1, hae2⟩
    have hint' : (∫⁻ x in O, hSigma fε εs us νn volume x) +
        ∫⁻ x in O, hSigma fε εs us νn νs.variation x ∂νs.variation ≤
          Iminus fε u ν O + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      calc
        _ = (∫⁻ x in O, Θ.rnDeriv volume x) +
            ∫⁻ x in O, Θ.rnDeriv νs.variation x ∂νs.variation := by
          rw [lintegral_congr_ae hae1, lintegral_congr_ae hae2]
        _ ≤ _ := hint
    have hlow := local_bound_lower hΩo hΩb hgrowth hOo hOΩ u hdec εs hεpos hεs us νn gn hgn hu
      hν Θ hΘ
    refine ⟨hSigma fε εs us νn volume, hSigma fε εs us νn νs.variation,
      (Measure.measurable_rnDeriv Θ volume).aemeasurable.congr (hae1.mono fun x h => h.symm),
      (Measure.measurable_rnDeriv Θ νs.variation).aemeasurable.congr (hae2.mono fun x h => h.symm),
      ?_, ?_, hint'⟩
    · filter_upwards [hreg, hlow.1, hae1] with x h1 h2 h3 using
        h1.trans (h2.trans (le_of_eq h3.symm))
    · filter_upwards [hsg, hlow.2, hae2] with x h1 h2 h3 using
        h1.trans (h2.trans (le_of_eq h3.symm))
  choose hv hs hvm hsm hvle hsle hvint using hper
  -- the upper bound `I_+ ≤ ∫ Ψ`
  set Av := ∫⁻ x in O, a x with hAv_def
  set As := ∫⁻ x in O, a x ∂νs.variation with hAs_def
  have hIplus : Iplus fε u ν O ≤ Av + As :=
    (upper_bound_global hΩo hΩb hgrowth hOo hOΩ hOne u hdec).trans
      ((ENNReal.ofReal_add_le).trans (add_le_add (ofReal_integral_le_lintegral hDv)
        (ofReal_integral_le_lintegral hDs)))
  have hIm := Iminus_le_Iplus fε u ν O
  have hAh : ∀ n, Av ≤ ∫⁻ x in O, hv n x ∧ As ≤ ∫⁻ x in O, hs n x ∂νs.variation := fun n =>
    ⟨lintegral_mono_ae (by filter_upwards [hav, hvle n] with x h1 h2 using h1.trans h2),
      lintegral_mono_ae (by filter_upwards [has, hsle n] with x h1 h2 using h1.trans h2)⟩
  have hAT : Av + As < ⊤ := ((add_le_add (hAh 0).1 (hAh 0).2).trans (hvint 0)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hIT, ENNReal.ofReal_lt_top⟩)
  have hAvT : Av ≠ ⊤ := (ENNReal.add_lt_top.1 hAT).1.ne
  have hAsT : As ≠ ⊤ := (ENNReal.add_lt_top.1 hAT).2.ne
  have hsq : ∀ n : ℕ, (∫⁻ x in O, hv n x) + ∫⁻ x in O, hs n x ∂νs.variation ≤
      Av + As + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    (hvint n).trans (add_le_add_left (hIm.trans hIplus) _)
  have hv' : ∀ n : ℕ, ∫⁻ x in O, hv n x ≤ Av + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    refine (ENNReal.add_le_add_iff_right hAsT).1 ?_
    calc (∫⁻ x in O, hv n x) + As ≤ (∫⁻ x in O, hv n x) + ∫⁻ x in O, hs n x ∂νs.variation :=
          add_le_add le_rfl (hAh n).2
      _ ≤ _ := hsq n
      _ = Av + ENNReal.ofReal (1 / ((n : ℝ) + 1)) + As := by ring
  have hs' : ∀ n : ℕ, ∫⁻ x in O, hs n x ∂νs.variation ≤
      As + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    refine (ENNReal.add_le_add_iff_left hAvT).1 ?_
    calc Av + ∫⁻ x in O, hs n x ∂νs.variation ≤
          (∫⁻ x in O, hv n x) + ∫⁻ x in O, hs n x ∂νs.variation := add_le_add (hAh n).1 le_rfl
      _ ≤ _ := hsq n
      _ = Av + (As + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by ring
  -- identification of the integrands
  have hf0 : (fun x => f0 p fε x (u.grad x) (g x)) =ᵐ[volume.restrict O] a :=
    ae_eq_of_sandwich hvm hav hvle hAvT hv'
  have hf0s : (fun x => f0s p fε νs.variation x (w x)) =ᵐ[νs.variation.restrict O] a :=
    ae_eq_of_sandwich hsm has hsle hAsT hs'
  have hI0 : I0 p fε u.grad g νs w O = Av + As := by
    rw [I0, lintegral_congr_ae hf0, lintegral_congr_ae hf0s]
  have hAI : Av + As ≤ Iminus fε u ν O := by
    have hT : Tendsto (fun n : ℕ => Iminus fε u ν O + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (Iminus fε u ν O + ENNReal.ofReal 0)) := tendsto_const_nhds.add
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [ENNReal.ofReal_zero, add_zero] at hT
    exact ge_of_tendsto' hT fun n => (add_le_add (hAh n).1 (hAh n).2).trans (hvint n)
  refine ⟨?_, ?_, ham.aemeasurable.congr hf0.symm, ?_, ham.aemeasurable.congr hf0s.symm, ?_⟩
  · rw [hI0]; exact le_antisymm (hIm.trans hIplus) hAI
  · rw [hI0]; exact le_antisymm hIplus (hAI.trans hIm)
  · rw [lintegral_congr_ae hf0]; exact hAvT.lt_top
  · rw [lintegral_congr_ae hf0s]; exact hAsT.lt_top

end DacorognaRelax


end BenBelgacemBennequin
