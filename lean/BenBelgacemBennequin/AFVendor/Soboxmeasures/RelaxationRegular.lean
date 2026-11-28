import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.CellFormula
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.VitaliLebesgue

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/









open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}


theorem cellEnergy_le_of_le_affine {p : ℝ≥0∞}
    {f g : Sp N → Mat m N → Rl l → ℝ≥0∞} {A : Set (Sp N)} (hA : MeasurableSet A)
    {a b : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ⊤)
    (h : ∀ x ∈ A, ∀ ξ v, f x ξ v ≤ a * g x ξ v + b) (ξ : Mat m N) (v : Rl l) :
    cellEnergy p f ξ v A ≤ a * cellEnergy p g ξ v A + b * volume A := by
  unfold cellEnergy
  simp only [ENNReal.mul_iInf_of_ne ha0 haT, ENNReal.iInf_add]
  refine le_iInf₂ fun φg hφg => le_iInf fun ψ => le_iInf₂ fun hψ hψ0 => ?_
  refine iInf₂_le_of_le φg hφg (iInf_le_of_le ψ (iInf₂_le_of_le hψ hψ0 ?_))
  calc ∫⁻ x in A, f x (ξ + φg.2 x) (v + ψ x) ≤
        ∫⁻ x in A, a * g x (ξ + φg.2 x) (v + ψ x) + b :=
          setLIntegral_mono' hA fun x hx => h x hx _ _
    _ = _ := by
      rw [lintegral_add_right' _ aemeasurable_const,
        lintegral_const_mul' _ _ haT, lintegral_const, Measure.restrict_apply_univ]


theorem ENNReal.tendsto_of_two_comparisons {ι : Type*} {L : Filter ι}
    {F k e : ι → ℝ≥0∞} {Q : ℝ≥0∞} (hQ : Q ≠ ⊤)
    (hk : Tendsto k L (𝓝 1)) (he : Tendsto e L (𝓝 0))
    (h : ∀ᶠ i in L, F i ≤ k i * Q + e i ∧ Q ≤ k i * F i + e i) :
    Tendsto F L (𝓝 Q) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have haT : a ≠ ⊤ := ne_top_of_lt ha
    have hlim : Tendsto (fun i => k i * a + e i) L (𝓝 a) := by
      simpa using (ENNReal.Tendsto.mul_const hk (Or.inr haT)).add he
    filter_upwards [hlim.eventually (gt_mem_nhds ha), h] with i hi hcomp
    by_contra hn
    have hle := hcomp.2.trans (add_le_add (mul_le_mul' le_rfl (le_of_not_gt hn)) le_rfl)
    exact not_le_of_gt hi hle
  · intro b hb
    have hlim : Tendsto (fun i => k i * Q + e i) L (𝓝 Q) := by
      simpa using (ENNReal.Tendsto.mul_const hk (Or.inr hQ)).add he
    filter_upwards [hlim.eventually (gt_mem_nhds hb), h] with i hi hcomp
    exact hcomp.1.trans_lt hi


theorem le_affine_of_abs_sub {a b q c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hco : c * q ≤ a) (habs : |b - a| ≤ δ * (1 + q)) :
    b ≤ (1 + δ / c) * a + δ := by
  have hqa : q ≤ a / c := (le_div_iff₀ hc).2 (by nlinarith [hco])
  have hmul := mul_le_mul_of_nonneg_left hqa hδ
  have hba := (le_abs_self (b - a)).trans habs
  calc b ≤ a + δ * (1 + q) := by linarith
    _ ≤ a + δ + δ * (a / c) := by nlinarith [hmul]
    _ = (1 + δ / c) * a + δ := by ring



def SpatialControl (p : ℝ) (Ω : Set (Sp N))
    (f : Sp N → Mat m N → Rl l → ℝ≥0∞) : Prop :=
  ∃ C₁ q : ℝ, 0 < C₁ ∧ 0 < q ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ ξ v,
    |(f x ξ v).toReal - (f y ξ v).toReal| ≤
      C₁ * ‖x - y‖ ^ q * (1 + ‖ξ‖ ^ p + ‖v‖)


theorem ennreal_le_affine_of_abs_sub {a b : ℝ≥0∞} {q c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (haT : a ≠ ⊤) (hbT : b ≠ ⊤) (hco : ENNReal.ofReal (c * q) ≤ a)
    (habs : |b.toReal - a.toReal| ≤ δ * (1 + q)) :
    b ≤ ENNReal.ofReal (1 + δ / c) * a + ENNReal.ofReal δ := by
  have hk : 0 ≤ 1 + δ / c := by positivity
  have h := ENNReal.ofReal_le_ofReal
    (le_affine_of_abs_sub hc hδ ((ENNReal.ofReal_le_iff_le_toReal haT).1 hco) habs)
  rwa [ENNReal.ofReal_toReal hbT,
    ENNReal.ofReal_add (mul_nonneg hk ENNReal.toReal_nonneg) hδ,
    ENNReal.ofReal_mul hk, ENNReal.ofReal_toReal haT] at h



theorem tendsto_ratioReg_qcEnvelope [NeZero N] {p : ℝ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) {f : Sp N → Mat m N → Rl l → ℝ≥0∞}
    (hgrowth : GrowthC1 p Ω (fun _ => f)) (hR2 : SpatialControl p Ω f)
    {x : Sp N} (hx : x ∈ Ω) (ξ : Mat m N) (v : Rl l) :
    Tendsto (fun ρ => ratioReg (ENNReal.ofReal p) f x ξ v ρ) (𝓝[>] 0)
      (𝓝 (qcEnvelope p f x ξ v)) := by
  have hQ := (qcEnvelope_lt_top hgrowth hx ξ v).ne
  obtain ⟨_, c, C, hc, hC, hg⟩ := hgrowth
  obtain ⟨C₁, q, hC₁, hq, hR⟩ := hR2
  let δ : ℝ → ℝ := fun ρ => C₁ * ρ ^ q
  have hδ : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow := ((Real.continuous_rpow_const hq.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [δ, Real.zero_rpow hq.ne'] using hpow.const_mul C₁
  have hk : Tendsto (fun ρ => ENNReal.ofReal (1 + δ ρ / c)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).add (hδ.div_const c))
  have he : Tendsto (fun ρ => ENNReal.ofReal (δ ρ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hδ
  apply ENNReal.tendsto_of_two_comparisons hQ hk he
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ cube ρ x ⊆ Ω := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (eventually_lt_nhds (show (0 : ℝ) < 2 * r by linarith))] with ρ hρ hρr
    refine ⟨hρ, ?_⟩
    rw [cube_eq_ball hρ]
    exact (Metric.ball_subset_ball (by linarith)).trans hball
  filter_upwards [hsmall] with ρ ⟨hρ, hρΩ⟩
  have hδ0 : 0 ≤ δ ρ := mul_nonneg hC₁.le (Real.rpow_nonneg hρ.le _)
  have hk0 : ENNReal.ofReal (1 + δ ρ / c) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt (by positivity)
  have hcomp : ∀ y ∈ cube (1 : ℝ) (0 : Sp N), ∀ A b,
      f (ρ • y + x) A b ≤ ENNReal.ofReal (1 + δ ρ / c) * f x A b + ENNReal.ofReal (δ ρ) ∧
      f x A b ≤ ENNReal.ofReal (1 + δ ρ / c) * f (ρ • y + x) A b +
        ENNReal.ofReal (δ ρ) := by
    intro y hy A b
    have hyΩ : ρ • y + x ∈ Ω := hρΩ (by
      exact (congrArg (fun S : Set (Sp N) => y ∈ S) (preimage_smul_add_cube hρ x)).mpr hy)
    have hynorm : ‖y‖ < 1 := by
      rw [cube_eq_ball (by norm_num), Metric.mem_ball, dist_zero_right] at hy
      linarith
    have hdist : ‖ρ • y + x - x‖ ≤ ρ := by
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      nlinarith
    have hdistq : ‖ρ • y + x - x‖ ^ q ≤ ρ ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hdist hq.le
    have habs : |(f (ρ • y + x) A b).toReal - (f x A b).toReal| ≤
        δ ρ * (1 + ‖A‖ ^ p + ‖b‖) := by
      refine (hR _ hyΩ x hx A b).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdistq hC₁.le)
        (by positivity)
    have hgx := hg 1 (by norm_num) x hx A b
    have hgy := hg 1 (by norm_num) _ hyΩ A b
    have hxT := (hgx.2.trans_lt ENNReal.ofReal_lt_top).ne
    have hyT := (hgy.2.trans_lt ENNReal.ofReal_lt_top).ne
    constructor
    · exact ennreal_le_affine_of_abs_sub hc hδ0 hxT hyT hgx.1 (by simpa only [add_assoc] using habs)
    · exact ennreal_le_affine_of_abs_sub hc hδ0 hyT hxT hgy.1 (by
        rw [abs_sub_comm]
        simpa only [add_assoc] using habs)
  rw [ratioReg_eq_cellEnergy f hρ x ξ v]
  have h1 := cellEnergy_le_of_le_affine (p := ENNReal.ofReal p)
    (isOpen_cube (1 : ℝ) (0 : Sp N)).measurableSet hk0 ENNReal.ofReal_ne_top
    (fun y hy A b => (hcomp y hy A b).1) ξ v
  have h2 := cellEnergy_le_of_le_affine (p := ENNReal.ofReal p)
    (isOpen_cube (1 : ℝ) (0 : Sp N)).measurableSet hk0 ENNReal.ofReal_ne_top
    (fun y hy A b => (hcomp y hy A b).2) ξ v
  exact ⟨by simpa [qcEnvelope, volume_cube] using h1,
    by simpa [qcEnvelope, volume_cube] using h2⟩


theorem hreg_constant (p : ℝ) (Ω : Set (Sp N))
    (f : Sp N → Mat m N → Rl l → ℝ≥0∞) : Hreg p Ω (fun _ => f) := by
  intro O hOo hOne hOΩ u v hv
  exact Eventually.of_forall fun x => by simp


theorem f0_eq_qcEnvelope [NeZero N] {p : ℝ} {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {f : Sp N → Mat m N → Rl l → ℝ≥0∞} (hgrowth : GrowthC1 p Ω (fun _ => f))
    (hR2 : SpatialControl p Ω f) {x : Sp N} (hx : x ∈ Ω) (ξ : Mat m N) (v : Rl l) :
    f0 p (fun _ => f) x ξ v = qcEnvelope p f x ξ v := by
  simpa [f0] using (tendsto_ratioReg_qcEnvelope hΩ hgrowth hR2 hx ξ v).limsup_eq

end Soboxmeasures


end BenBelgacemBennequin
