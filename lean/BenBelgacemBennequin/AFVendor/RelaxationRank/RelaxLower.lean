import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.RelaxationRank.Relax
import BenBelgacemBennequin.AFVendor.RelaxationRank.Rellich
import BenBelgacemBennequin.AFVendor.DacorognaRelax.JensenGrowth
import BenBelgacemBennequin.AFVendor.DacorognaRelax.Main

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/


















open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace RelaxationRank

open Homogenization

variable {m N : ℕ}

local notation "|" ξ "|F" => matrixFrobeniusNorm ξ

/-- The restriction of `u ∈ W^{1,p}(Ω;ℝᵐ)` to `A ⊆ Ω`. -/
def _root_.Homogenization.W1p.restr {p : ℝ≥0∞} {Ω A : Set (Sp N)} (u : W1p N m p Ω) (hAΩ : A ⊆ Ω) :
    Soboxmeasures.W1p N m p A where
  toFun := u.toFun
  grad := u.grad
  memLp := u.memLp.mono_measure (Measure.restrict_mono hAΩ le_rfl)
  memLp_grad := u.memLp_grad.mono_measure (Measure.restrict_mono hAΩ le_rfl)
  weak := fun ψ hψ hcs hsub e => u.weak ψ hψ hcs (hsub.trans hAΩ) e

/-- The integrand `V_ε = 𝒵W + ε|·|ᵖ`. -/
noncomputable def zaffEps (p ε : ℝ) (W : Mat m N → ℝ≥0∞) (ξ : Mat m N) : ℝ≥0∞ :=
  Zaff W ξ + ENNReal.ofReal (ε * |ξ|F ^ p)

theorem Zaff_le_Zaff_zaffEps (p ε : ℝ) (W : Mat m N → ℝ≥0∞) :
    Zaff W ≤ Zaff (zaffEps p ε W) := fun ξ => by
  calc Zaff W ξ = Zaff (Zaff W) ξ := (Zaff_Zaff W ξ).symm
    _ ≤ Zaff (zaffEps p ε W) ξ := Zaff_mono (fun ζ => le_self_add) ξ

/-- `V_ε` satisfies hypothesis (H) of `relaxation_borel.tex` when `𝒵W ≤ c(1 + |ξ|ᵖ)`. -/
theorem hypHWith_zaffEps {p c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    {W : Mat m N → ℝ≥0∞} (hZ : ∀ ξ, Zaff W ξ ≤ ENNReal.ofReal (c * (1 + |ξ|F ^ p))) :
    DacorognaRelax.HypHWith p ε (c + ε + 1) (zaffEps p ε W) := by
  refine ⟨hε, by positivity, fun ξ => ⟨?_, ?_⟩⟩
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_add_self
  · have hF : 0 ≤ |ξ|F ^ p := Real.rpow_nonneg (DacorognaRelax.frob_nonneg ξ) p
    calc zaffEps p ε W ξ ≤ ENNReal.ofReal (c * (1 + |ξ|F ^ p)) + ENNReal.ofReal (ε * |ξ|F ^ p) :=
          add_le_add (hZ ξ) le_rfl
      _ = ENNReal.ofReal (c * (1 + |ξ|F ^ p) + ε * |ξ|F ^ p) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

theorem continuous_zaffEps {p c ε : ℝ} (hp : 0 < p) {W : Mat m N → ℝ≥0∞}
    (hZ : ∀ ξ, Zaff W ξ ≤ ENNReal.ofReal (c * (1 + |ξ|F ^ p))) :
    Continuous (zaffEps p ε W) :=
  (DacorognaRelax.Zaff_continuous_of_growth hZ).add (ENNReal.continuous_ofReal.comp
    (continuous_const.mul (DacorognaRelax.continuous_frob.rpow_const fun _ => Or.inr hp.le)))

/-- `∫_A |fₙ - f|ᵖ → 0` implies `fₙ → f` in `Lᵖ(A)`. -/
theorem tendsto_eLpNorm_of_lintegral {p : ℝ} (hp : 0 < p) {A : Set (Sp N)}
    {f : ℕ → Sp N → Tgt m} {f₀ : Sp N → Tgt m}
    (h : Tendsto (fun n => ∫⁻ x in A, ENNReal.ofReal (‖f n x - f₀ x‖ ^ p)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - f₀) (ENNReal.ofReal p) (volume.restrict A)) atTop (𝓝 0) := by
  have heq : ∀ n, eLpNorm (f n - f₀) (ENNReal.ofReal p) (volume.restrict A) =
      (∫⁻ x in A, ENNReal.ofReal (‖f n x - f₀ x‖ ^ p)) ^ (1 / p) := fun n => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, Pi.sub_apply]
  simp_rw [heq]
  have := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
  exact this.comp h

/-- **Local lower semicontinuity**: on `A` open bounded with `cl_r(A) ⊆ Ω`,
`∫_A 𝒵W(∇u) ≤ liminf ∫_A V_ε(∇uₙ)` for `uₙ ⇀ u` weakly in `W^{1,p}(Ω;ℝᵐ)`. -/
theorem lsc_local [NeZero m] [NeZero N] {p c ε : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (hε : 0 < ε)
    {W : Mat m N → ℝ≥0∞} (hZ : ∀ ξ, Zaff W ξ ≤ ENNReal.ofReal (c * (1 + |ξ|F ^ p)))
    {Ω : Set (Sp N)} {s : ℕ → W1p N m (ENNReal.ofReal p) Ω} {u : W1p N m (ENNReal.ofReal p) Ω}
    (h : WeakConv p s u) {A : Set (Sp N)} (hAo : IsOpen A) (hAb : Bornology.IsBounded A)
    {r : ℝ} (hr : 0 < r) (hAr : cthickening r A ⊆ Ω) :
    ∫⁻ x in A, Zaff W (u.grad x) ≤
      liminf (fun n => ∫⁻ x in A, zaffEps p ε W ((s n).grad x)) atTop := by
  have hp0 : 0 < p := by linarith
  have hAΩ : A ⊆ Ω := (self_subset_cthickening A).trans hAr
  have hV := hypHWith_zaffEps hc hε hZ
  have hVm : Measurable (zaffEps p ε W) := (continuous_zaffEps hp0 hZ).measurable
  have hmain := DacorognaRelax.th_main_W1p hp hAo hAb hVm hV (u.restr hAΩ)
  have hQ : ∀ ξ, DacorognaRelax.QW (zaffEps p ε W) ξ = Zaff (zaffEps p ε W) ξ := fun ξ =>
    let h3 := (DacorognaRelax.th_identification hp hV).2.1 ξ
    h3.1.trans (h3.2.1.trans h3.2.2)
  have hconv := tendsto_eLpNorm_of_lintegral hp0 (rellich_interior hp h hAb hr hAr)
  calc ∫⁻ x in A, Zaff W (u.grad x)
      ≤ ∫⁻ x in A, Zaff (zaffEps p ε W) (u.grad x) :=
        lintegral_mono fun x => Zaff_le_Zaff_zaffEps p ε W _
    _ = DacorognaRelax.Ibar p A (zaffEps p ε W) u.toFun := by
        rw [show u.toFun = (u.restr hAΩ).toFun from rfl, hmain]
        exact lintegral_congr fun x => (hQ _).symm
    _ ≤ liminf (fun n => DacorognaRelax.Ifun p A (zaffEps p ε W) (s n).toFun) atTop :=
        iInf_le_of_le (fun n => (s n).toFun) (iInf_le_of_le (fun n => ((s n).restr hAΩ).memLp)
          (iInf_le_of_le hconv le_rfl))
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n =>
        iInf_le_of_le ((s n).restr hAΩ) (iInf_le_of_le EventuallyEq.rfl le_rfl))

/-- Interior sets `{x : d(x, Ωᶜ) > 1/(k+1)}`. -/
noncomputable def interiorSet (Ω : Set (Sp N)) (k : ℕ) : Set (Sp N) :=
  {x | 1 / ((k : ℝ) + 1) < infDist x Ωᶜ}

theorem interiorSet_subset {Ω : Set (Sp N)} (k : ℕ) : interiorSet Ω k ⊆ Ω := by
  intro x hx
  by_contra hxΩ
  have := infDist_zero_of_mem (s := Ωᶜ) hxΩ
  simp only [interiorSet, mem_ofPred_eq] at hx
  rw [this] at hx
  exact absurd hx (not_lt.2 (by positivity))

theorem cthickening_interiorSet_subset {Ω : Set (Sp N)} (k : ℕ) :
    cthickening (1 / (2 * ((k : ℝ) + 1))) (interiorSet Ω k) ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  have hpos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  have hlow : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ Metric.infEDist y (interiorSet Ω k) := by
    refine Metric.le_infEDist.2 fun a ha => ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((le_of_lt ha).trans (infDist_le_dist_of_mem hyΩ) |>.trans
      (le_of_eq (dist_comm _ _)))
  have hup := (mem_cthickening_iff.1 hy)
  have : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ ENNReal.ofReal (1 / (2 * ((k : ℝ) + 1))) :=
    hlow.trans hup
  rw [ENNReal.ofReal_le_ofReal_iff hpos.le] at this
  have h2 : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  linarith

theorem iUnion_interiorSet [NeZero N] {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) : ⋃ k, interiorSet Ω k = Ω := by
  refine subset_antisymm (iUnion_subset interiorSet_subset) fun x hx => ?_
  have hne : (Ωᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ (Sp N) (h ▸ hΩb)
  have hpos : 0 < infDist x Ωᶜ :=
    (hΩo.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  exact mem_iUnion.2 ⟨k, hk⟩

theorem interiorSet_mono {Ω : Set (Sp N)} : Monotone (interiorSet Ω) := by
  intro k l hkl x hx
  simp only [interiorSet, mem_ofPred_eq] at hx ⊢
  refine lt_of_le_of_lt ?_ hx
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hkl 1

/-- **Weak lower semicontinuity of `∫_Ω 𝒵W(∇·)`**: if `𝒵W ≤ c(1 + |ξ|ᵖ)` and `uₙ ⇀ u` weakly in
`W^{1,p}(Ω;ℝᵐ)`, `Ω` bounded open, then `∫_Ω 𝒵W(∇u) ≤ liminf ∫_Ω 𝒵W(∇uₙ)`. -/
theorem lsc_Zaff_weak [NeZero m] [NeZero N] {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    {W : Mat m N → ℝ≥0∞} (hZ : ∀ ξ, Zaff W ξ ≤ ENNReal.ofReal (c * (1 + |ξ|F ^ p)))
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℕ → W1p N m (ENNReal.ofReal p) Ω} {u : W1p N m (ENNReal.ofReal p) Ω}
    (h : WeakConv p s u) :
    ∫⁻ x in Ω, Zaff W (u.grad x) ≤
      liminf (fun n => ∫⁻ x in Ω, Zaff W ((s n).grad x)) atTop := by
  set L := liminf (fun n => ∫⁻ x in Ω, Zaff W ((s n).grad x)) atTop
  obtain ⟨M, hM, hbd⟩ := weakConv_bdd_frob hp h
  have hcont := DacorognaRelax.Zaff_continuous_of_growth hZ
  have hAo : ∀ k, IsOpen (interiorSet Ω k) := fun k =>
    isOpen_lt continuous_const (continuous_infDist_pt _)
  -- on each interior set, for each `ε > 0`
  have hk : ∀ k : ℕ, ∀ ε > (0 : ℝ),
      ∫⁻ x in interiorSet Ω k, Zaff W (u.grad x) ≤ L + ENNReal.ofReal ε * M := by
    intro k ε hε
    have hAΩ := interiorSet_subset (Ω := Ω) k
    refine (lsc_local hp hc hε hZ h (hAo k) (hΩb.subset hAΩ) (by positivity)
      (cthickening_interiorSet_subset k)).trans ?_
    rw [← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    have hgm : AEMeasurable (s n).grad (volume.restrict (interiorSet Ω k)) :=
      ((s n).memLp_grad.1.mono_measure (Measure.restrict_mono hAΩ le_rfl)).aemeasurable
    simp only [zaffEps]
    have hm : AEMeasurable (fun x => Zaff W ((s n).grad x)) (volume.restrict (interiorSet Ω k)) :=
      hcont.measurable.comp_aemeasurable hgm
    rw [lintegral_add_left' hm]
    refine add_le_add (lintegral_mono_set hAΩ) ?_
    calc ∫⁻ x in interiorSet Ω k, ENNReal.ofReal (ε * |(s n).grad x|F ^ p)
        ≤ ∫⁻ x in Ω, ENNReal.ofReal ε * ENNReal.ofReal (|(s n).grad x|F ^ p) := by
          refine (lintegral_mono_set hAΩ).trans (le_of_eq (lintegral_congr fun x => ?_))
          exact ENNReal.ofReal_mul hε.le
      _ ≤ ENNReal.ofReal ε * M := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (hbd n)
  -- `ε → 0`
  have hk' : ∀ k, ∫⁻ x in interiorSet Ω k, Zaff W (u.grad x) ≤ L := fun k => by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    set ε : ℝ := (δ : ℝ) / (M.toReal + 1)
    have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    have hε : 0 < ε := div_pos (by exact_mod_cast hδ) (by linarith)
    refine (hk k ε hε).trans (add_le_add le_rfl ?_)
    calc ENNReal.ofReal ε * M = ENNReal.ofReal ε * ENNReal.ofReal M.toReal := by
          rw [ENNReal.ofReal_toReal hM]
      _ = ENNReal.ofReal (ε * M.toReal) := (ENNReal.ofReal_mul hε.le).symm
      _ ≤ ENNReal.ofReal δ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith [NNReal.coe_nonneg δ]
      _ = δ := ENNReal.ofReal_coe_nnreal
  -- exhaustion of `Ω`
  have hAm : ∀ k, MeasurableSet (interiorSet Ω k) := fun k => (hAo k).measurableSet
  set f : Sp N → ℝ≥0∞ := fun x => Zaff W (u.grad x)
  have hfm : AEMeasurable f (volume.restrict Ω) :=
    hcont.measurable.comp_aemeasurable u.memLp_grad.1.aemeasurable
  have hrestr : ∀ k, ∫⁻ x in interiorSet Ω k, f x =
      ∫⁻ x, (interiorSet Ω k).indicator f x ∂(volume.restrict Ω) := fun k => by
    rw [lintegral_indicator (hAm k), Measure.restrict_restrict (hAm k),
      inter_eq_left.2 (interiorSet_subset k)]
  have hunion := iUnion_interiorSet hΩo hΩb
  have hsup : ∫⁻ x in Ω, f x =
      ⨆ k, ∫⁻ x, (interiorSet Ω k).indicator f x ∂(volume.restrict Ω) := by
    rw [← lintegral_iSup' (fun k => hfm.indicator (hAm k)) (ae_of_all _ fun x k l hkl =>
      indicator_le_indicator_of_subset (interiorSet_mono hkl) (fun _ => bot_le) x)]
    refine lintegral_congr_ae ((ae_restrict_iff' hΩo.measurableSet).2
      (Eventually.of_forall fun x hx => ?_))
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hunion.symm ▸ hx : x ∈ ⋃ k, interiorSet Ω k)
    refine le_antisymm (le_iSup_of_le k (by rw [indicator_of_mem hk])) (iSup_le fun l => ?_)
    exact indicator_le_self _ _ x
  rw [hsup]
  exact iSup_le fun k => (hrestr k) ▸ hk' k

end RelaxationRank

end BenBelgacemBennequin
