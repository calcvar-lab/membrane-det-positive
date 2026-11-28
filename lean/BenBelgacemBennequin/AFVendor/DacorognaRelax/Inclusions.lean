import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.DacorognaRelax.Setting

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/

















open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DacorognaRelax

open Homogenization

variable {m N : ℕ}


theorem incl_aff : (Aff0 (Ycell N) : Set (Sp N → Tgt m)) ⊆ W1inf0 (Ycell N) :=
  fun _ hφ => ⟨hφ.1, hφ.2.1⟩



theorem incl_lip (p : ℝ≥0∞) {φ : Sp N → Tgt m} (hφ : φ ∈ W1inf0 (Ycell N)) :
    (φ, fderiv ℝ φ) ∈ W1p0 p (Ycell N) := by
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ
  have hU : Bornology.IsBounded (Ycell N) :=
    (Metric.isBounded_Icc (fun _ => (0 : ℝ) - 1 / 2) (fun _ => (0 : ℝ) + 1 / 2)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.intro hU.isCompact_closure fun y hy => h0 y fun h => hy (subset_closure h)
  refine ⟨h0, hK.continuous.memLp_of_hasCompactSupport hcs, ?_,
    LipschitzWith.hasWeakGrad hK univ⟩
  exact (hcs.fderiv (𝕜 := ℝ)).memLp_of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable K
    (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hK)


theorem Zp_le_Zinf (p : ℝ) (W : Mat m N → ℝ≥0∞) : Zp p W ≤ Zinf W := fun _ =>
  le_iInf₂ fun φ hφ => iInf₂_le (φ, fderiv ℝ φ) (incl_lip (ENNReal.ofReal p) hφ)


theorem Zinf_le_Zaff (W : Mat m N → ℝ≥0∞) : Zinf W ≤ Zaff W := fun _ =>
  le_iInf₂ fun φ hφ => iInf₂_le φ (incl_aff hφ)


theorem limsup_add_liminf_le (x y : ℕ → ℝ≥0∞) :
    limsup x atTop + liminf y atTop ≤ limsup (fun n => x n + y n) atTop := by
  rcases eq_or_ne (liminf y atTop) 0 with hy | hy
  · rw [hy, add_zero]
    exact limsup_le_limsup (Eventually.of_forall fun n => le_self_add)
  rcases eq_or_ne (limsup x atTop) 0 with hx | hx
  · rw [hx, zero_add]
    exact (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_limsup (Eventually.of_forall fun n => le_add_self))
  by_contra hlt
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_lt_add_of_lt_add (not_le.1 hlt) hx hy
  have h1 : ∃ᶠ n in atTop, a < x n := frequently_lt_of_lt_limsup (by isBoundedDefault) ha
  have h2 : ∀ᶠ n in atTop, b < y n := eventually_lt_of_lt_liminf hb (by isBoundedDefault)
  refine hab.not_ge (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
  exact (h1.and_eventually h2).mono fun n hn => add_le_add hn.1.le hn.2.le



theorem lem_fatou {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : ℕ → α → ℝ≥0∞}
    {f₀ h₀ : α → ℝ≥0∞} (hfm : ∀ n, AEMeasurable (f n) μ) (hhm : ∀ n, AEMeasurable (h n) μ)
    (hf₀m : AEMeasurable f₀ μ) (hh₀m : AEMeasurable h₀ μ) (hle : ∀ n, f n ≤ᵐ[μ] h n)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hh : ∀ᵐ x ∂μ, Tendsto (fun n => h n x) atTop (𝓝 (h₀ x)))
    (hint : Tendsto (fun n => ∫⁻ x, h n x ∂μ) atTop (𝓝 (∫⁻ x, h₀ x ∂μ)))
    (hfin : ∫⁻ x, h₀ x ∂μ ≠ ⊤) :
    limsup (fun n => ∫⁻ x, f n x ∂μ) atTop ≤ ∫⁻ x, f₀ x ∂μ := by
  have hle₀ : f₀ ≤ᵐ[μ] h₀ := by
    filter_upwards [hf, hh, ae_all_iff.2 hle] with x hfx hhx hlex
    exact le_of_tendsto_of_tendsto' hfx hhx hlex
  have hF : ∫⁻ x, f₀ x ∂μ ≤ ∫⁻ x, h₀ x ∂μ := lintegral_mono_ae hle₀
  have hFfin : ∫⁻ x, f₀ x ∂μ ≠ ⊤ := ne_top_of_le_ne_top hfin hF
  -- `∫ fₙ + ∫ (hₙ - fₙ) = ∫ hₙ`
  have hsplit : ∀ n, ∫⁻ x, f n x ∂μ + ∫⁻ x, (h n x - f n x) ∂μ = ∫⁻ x, h n x ∂μ := by
    intro n
    rw [← lintegral_add_left' (hfm n)]
    exact lintegral_congr_ae ((hle n).mono fun x hx => add_tsub_cancel_of_le hx)
  -- Fatou for `hₙ - fₙ`
  have htop : ∀ᵐ x ∂μ, h₀ x ≠ ⊤ := (ae_lt_top' hh₀m hfin).mono fun x hx => hx.ne
  have hdiff : ∀ᵐ x ∂μ, liminf (fun n => h n x - f n x) atTop = h₀ x - f₀ x := by
    filter_upwards [hf, hh, htop] with x hfx hhx hx
    exact (ENNReal.Tendsto.sub hhx hfx (Or.inl hx)).liminf_eq
  have hfatou : ∫⁻ x, (h₀ x - f₀ x) ∂μ ≤ liminf (fun n => ∫⁻ x, (h n x - f n x) ∂μ) atTop := by
    calc ∫⁻ x, (h₀ x - f₀ x) ∂μ = ∫⁻ x, liminf (fun n => h n x - f n x) atTop ∂μ :=
          (lintegral_congr_ae hdiff).symm
      _ ≤ _ := lintegral_liminf_le' fun n => (hhm n).sub (hfm n)
  rw [lintegral_sub' hf₀m hFfin hle₀] at hfatou
  -- `limsup ∫ fₙ + liminf ∫ (hₙ - fₙ) ≤ lim ∫ hₙ`
  have hsum : limsup (fun n => ∫⁻ x, f n x ∂μ) atTop +
      liminf (fun n => ∫⁻ x, (h n x - f n x) ∂μ) atTop ≤ ∫⁻ x, h₀ x ∂μ := by
    refine (limsup_add_liminf_le _ _).trans (le_of_eq ?_)
    simp_rw [hsplit]
    exact hint.limsup_eq
  have hA : ∫⁻ x, h₀ x ∂μ = ∫⁻ x, f₀ x ∂μ + (∫⁻ x, h₀ x ∂μ - ∫⁻ x, f₀ x ∂μ) :=
    (add_tsub_cancel_of_le hF).symm
  refine ENNReal.le_of_add_le_add_right (a := ∫⁻ x, h₀ x ∂μ - ∫⁻ x, f₀ x ∂μ)
    (ENNReal.sub_ne_top hfin) ?_
  calc limsup (fun n => ∫⁻ x, f n x ∂μ) atTop + (∫⁻ x, h₀ x ∂μ - ∫⁻ x, f₀ x ∂μ)
      ≤ limsup (fun n => ∫⁻ x, f n x ∂μ) atTop +
          liminf (fun n => ∫⁻ x, (h n x - f n x) ∂μ) atTop := add_le_add_right hfatou _
    _ ≤ ∫⁻ x, h₀ x ∂μ := hsum
    _ = _ := hA

end DacorognaRelax


end BenBelgacemBennequin
