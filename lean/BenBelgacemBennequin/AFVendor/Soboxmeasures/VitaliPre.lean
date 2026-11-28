import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Statement
import BenBelgacemBennequin.AFVendor.Soboxmeasures.VitaliEnvelopeTheorem
import BenBelgacemBennequin.AFVendor.Soboxmeasures.PoincareWirtinger

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/







































open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}


noncomputable def mplus (p : ℝ≥0∞) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (F : Sp N → Mat m N)
    (ν : VectorMeasure (Sp N) (Rl l)) (U : Set (Sp N)) : ℝ≥0∞ :=
  limsup (fun ε => meps p (fε ε) F (ν U) U) (𝓝[>] 0)


theorem ENNReal.limsup_add_le' {ι : Type*} {f : Filter ι} (u v : ι → ℝ≥0∞) :
    limsup (u + v) f ≤ limsup u f + limsup v f := by
  by_cases h : limsup u f + limsup v f = ⊤
  · rw [h]; exact le_top
  have hu : limsup u f ≠ ⊤ := fun h' => h (by rw [h', top_add])
  have hv : limsup v f ≠ ⊤ := fun h' => h (by rw [h', add_top])
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < (ε / 2 : ℝ≥0) := by simpa using hε.ne'
  have h1 : ∀ᶠ i in f, u i < limsup u f + (ε / 2 : ℝ≥0) :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2.ne')
  have h2 : ∀ᶠ i in f, v i < limsup v f + (ε / 2 : ℝ≥0) :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2.ne')
  refine (limsup_le_of_le (by isBoundedDefault) ((h1.and h2).mono fun i hi =>
    (add_le_add hi.1.le hi.2.le : u i + v i ≤ _))).trans (le_of_eq ?_)
  rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]


theorem meps_empty (p : ℝ≥0∞) (f : Sp N → Mat m N → Rl l → ℝ≥0∞) (F : Sp N → Mat m N) :
    meps p f F 0 ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  refine (iInf₂_le ((0 : Sp N → Tgt m), (0 : Sp N → Mat m N)) (zero_mem_W1p0 _ ∅)).trans
    ((iInf_le _ (fun _ => (0 : Rl l))).trans ((iInf_le _ (integrableOn_empty)).trans
      ((iInf_le _ (by simp)).trans ?_)))
  simp



theorem meps_le_alpha {p : ℝ} {f : Sp N → Mat m N → Rl l → ℝ≥0∞} {A : Set (Sp N)}
    (hAm : MeasurableSet A) (hApos : volume A ≠ 0) (hAfin : volume A ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ x ∈ A, ∀ (ξ : Mat m N) (v : Rl l), f x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : AEStronglyMeasurable F (volume.restrict A)) (a : Rl l) :
    meps (ENNReal.ofReal p) f F a A ≤
      ENNReal.ofReal C * ((∫⁻ x in A, (1 + ENNReal.ofReal (‖F x‖ ^ p))) + ‖a‖ₑ) := by
  set t := (volume A).toReal with ht_def
  set k : Rl l := t⁻¹ • a with hk_def
  have hpos : 0 < t := ENNReal.toReal_pos hApos hAfin
  have hgint : IntegrableOn (fun _ : Sp N => k) A := integrableOn_const hAfin
  have hgsum : ∫ _ in A, k = a := by
    rw [setIntegral_const, measureReal_def, hk_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hle : meps (ENNReal.ofReal p) f F a A ≤ ∫⁻ x in A, f x (F x + (0 : Sp N → Mat m N) x) k :=
    (iInf₂_le ((0 : Sp N → Tgt m), (0 : Sp N → Mat m N)) (zero_mem_W1p0 _ A)).trans
      ((iInf_le _ (fun _ => k)).trans ((iInf_le _ hgint).trans (iInf_le _ hgsum)))
  refine hle.trans ((setLIntegral_mono' hAm fun x hx => (hgr x hx _ _)).trans (le_of_eq ?_))
  have hpt : ∀ x, ENNReal.ofReal (C * (1 + ‖F x + (0 : Sp N → Mat m N) x‖ ^ p + ‖k‖)) =
      ENNReal.ofReal C * ((1 + ENNReal.ofReal (‖F x‖ ^ p)) + ENNReal.ofReal ‖k‖) := by
    intro x
    simp only [Pi.zero_apply, add_zero]
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (norm_nonneg _),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hm1 : AEMeasurable (fun x => 1 + ENNReal.ofReal (‖F x‖ ^ p)) (volume.restrict A) :=
    aemeasurable_const.add ((hF.norm.aemeasurable.pow_const p).ennreal_ofReal)
  rw [lintegral_add_left' hm1, lintegral_const, Measure.restrict_apply_univ]
  congr 1
  have hvA : volume A = ENNReal.ofReal t := (ENNReal.ofReal_toReal hAfin).symm
  rw [hvA, ← ENNReal.ofReal_mul (norm_nonneg _), hk_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hpos), mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
    ofReal_norm]




theorem meps_subadd {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {f : Sp N → Mat m N → Rl l → ℝ≥0∞}
    {F : Sp N → Mat m N} {U₀ U₁ U₂ : Set (Sp N)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hd : Disjoint U₁ U₂) (h₁ : U₁ ⊆ U₀) (h₂ : U₂ ⊆ U₀)
    (hnull : volume (U₀ \ (U₁ ∪ U₂)) = 0) {a₀ a₁ a₂ : Rl l} (ha : a₀ = a₁ + a₂) :
    meps (ENNReal.ofReal p) f F a₀ U₀ ≤
      meps (ENNReal.ofReal p) f F a₁ U₁ + meps (ENNReal.ofReal p) f F a₂ U₂ := by
  have hU₁m := hU₁.measurableSet
  have hU₂m := hU₂.measurableSet
  simp only [meps, ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro φ₂ hφ₂ g₂ hg₂i hg₂s φ₁ hφ₁ g₁ hg₁i hg₁s
  set g₀ : Sp N → Rl l := U₁.indicator g₁ + U₂.indicator g₂ with hg₀_def
  have hi₁ : Integrable (U₁.indicator g₁) := hg₁i.integrable_indicator hU₁m
  have hi₂ : Integrable (U₂.indicator g₂) := hg₂i.integrable_indicator hU₂m
  have hg₀i : IntegrableOn g₀ U₀ := (hi₁.add hi₂).integrableOn
  have hg₀s : ∫ x in U₀, g₀ x = a₀ := by
    simp only [hg₀_def, Pi.add_apply]
    rw [integral_add hi₁.integrableOn hi₂.integrableOn, setIntegral_indicator hU₁m,
      setIntegral_indicator hU₂m, inter_eq_right.2 h₁, inter_eq_right.2 h₂, hg₁s, hg₂s, ha]
  refine (iInf₂_le ((φ₁.1 + φ₂.1, φ₁.2 + φ₂.2)) (W1p0.add h₁ h₂ hφ₁ hφ₂)).trans
    ((iInf_le _ g₀).trans ((iInf_le _ hg₀i).trans ((iInf_le _ hg₀s).trans ?_)))
  -- `U₀ = U₁ ∪ U₂` up to a null set
  have hae : U₀ =ᵐ[volume] (U₁ ∪ U₂ : Set (Sp N)) :=
    ae_eq_set.2 ⟨hnull, by rw [sdiff_eq_empty.2 (union_subset h₁ h₂), measure_empty]⟩
  rw [setLIntegral_congr hae, lintegral_union hU₂m hd]
  -- the gradient of `φᵢ` vanishes a.e. on the other set
  have hzero : ∀ {U V : Set (Sp N)} {φ : (Sp N → Tgt m) × (Sp N → Mat m N)}, IsOpen U →
      Disjoint U V → φ ∈ W1p0 (ENNReal.ofReal p) V → ∀ᵐ x, x ∈ U → φ.2 x = 0 := by
    intro U V φ hU hUV hφ
    have hB : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
    have h0 : φ.1 =ᵐ[volume.restrict (closure V)ᶜ] 0 :=
      (ae_restrict_iff' hB.measurableSet).2 (ae_of_all _ fun y hy =>
        hφ.1 y fun h => hy (subset_closure h))
    filter_upwards [HasWeakGrad.eq_zero_on_open hB h0 hφ.2.2.1 hφ.2.2.2] with x hx hxU
    exact hx (Set.disjoint_left.1 (hUV.closure_right hU) hxU)
  refine add_le_add (le_of_eq (setLIntegral_congr_fun_ae hU₁m ?_))
    (le_of_eq (setLIntegral_congr_fun_ae hU₂m ?_))
  · filter_upwards [hzero hU₁ hd hφ₂] with x hx hxU
    have hxV : x ∉ U₂ := Set.disjoint_left.1 hd hxU
    simp only [hg₀_def, Pi.add_apply, indicator_of_mem hxU, indicator_of_notMem hxV, add_zero,
      hx hxU]
  · filter_upwards [hzero hU₂ hd.symm hφ₁] with x hx hxU
    have hxV : x ∉ U₁ := Set.disjoint_left.1 hd.symm hxU
    simp only [hg₀_def, Pi.add_apply, indicator_of_mem hxU, indicator_of_notMem hxV, zero_add,
      hx hxU]




noncomputable def alphaUNu (p C : ℝ) (Ω : Set (Sp N)) (F : Sp N → Mat m N)
    (ν : VectorMeasure (Sp N) (Rl l)) : Measure (Sp N) :=
  ENNReal.ofReal C • ((volume.restrict Ω).withDensity (fun x => 1 + ENNReal.ofReal (‖F x‖ ^ p)) +
    ν.variation.restrict Ω)

theorem alphaUNu_apply {p C : ℝ} {Ω U : Set (Sp N)} (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (F : Sp N → Mat m N) (ν : VectorMeasure (Sp N) (Rl l)) :
    alphaUNu p C Ω F ν U =
      ENNReal.ofReal C * ((∫⁻ x in U, (1 + ENNReal.ofReal (‖F x‖ ^ p))) + ν.variation U) := by
  rw [alphaUNu, Measure.smul_apply, smul_eq_mul, Measure.add_apply, withDensity_apply _ hU,
    Measure.restrict_restrict hU, inter_eq_left.2 hUΩ, Measure.restrict_apply hU,
    inter_eq_left.2 hUΩ]


theorem isFiniteMeasure_alphaUNu {p C : ℝ} (hp : 0 < p) {Ω : Set (Sp N)}
    (hΩfin : volume Ω ≠ ⊤) {F : Sp N → Mat m N}
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict Ω)) (ν : VectorMeasure (Sp N) (Rl l)) :
    IsFiniteMeasure (alphaUNu p C Ω F ν) := by
  have := isFiniteMeasure_variation ν
  refine ⟨?_⟩
  rw [alphaUNu, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, measure_lt_top _ _⟩)
  rw [lintegral_add_left' aemeasurable_const, lintegral_const, Measure.restrict_apply_univ,
    one_mul, lintegral_ofReal_norm_rpow_eq hp]
  exact ENNReal.add_lt_top.2 ⟨hΩfin.lt_top,
    ENNReal.rpow_lt_top_of_nonneg hp.le hF.eLpNorm_lt_top.ne⟩


theorem alphaUNu_ac {p C : ℝ} {Ω : Set (Sp N)} (F : Sp N → Mat m N)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) :
    alphaUNu p C Ω F ν ≪ (muOf νs).restrict Ω := by
  refine Measure.AbsolutelyContinuous.smul_left
    (Measure.AbsolutelyContinuous.add_left_iff.2 ⟨?_, ?_⟩) (ENNReal.ofReal C)
  · exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono le_rfl (Measure.le_add_right le_rfl)))
  · exact (variation_absolutelyContinuous_muOf hdec).restrict Ω


theorem mplus_le_alpha {p : ℝ} {Ω : Set (Sp N)} (hΩfin : volume Ω ≠ ⊤)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ ε > 0, ∀ x ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : AEStronglyMeasurable F (volume.restrict Ω))
    (ν : VectorMeasure (Sp N) (Rl l)) {U : Set (Sp N)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    mplus (ENNReal.ofReal p) fε F ν U ≤ alphaUNu p C Ω F ν U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [mplus, VectorMeasure.empty]
    simp only [meps_empty, limsup_const, zero_le]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [alphaUNu_apply hU.measurableSet hUΩ]
  refine (meps_le_alpha hU.measurableSet (hU.measure_ne_zero volume hne)
    (measure_ne_top_of_subset hUΩ hΩfin) hC (fun x hx => hgr ε hε x (hUΩ hx))
    (hF.mono_measure (Measure.restrict_mono hUΩ le_rfl)) (ν U)).trans ?_
  gcongr
  exact VectorMeasure.enorm_measure_le_variation _ _



noncomputable def mplusReal (p : ℝ) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (F : Sp N → Mat m N)
    (ν : VectorMeasure (Sp N) (Rl l)) (U : Set (Sp N)) : ℝ :=
  (mplus (ENNReal.ofReal p) fε F ν U).toReal

theorem mplusReal_empty (p : ℝ) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (F : Sp N → Mat m N)
    (ν : VectorMeasure (Sp N) (Rl l)) : mplusReal p fε F ν ∅ = 0 := by
  simp [mplusReal, mplus, VectorMeasure.empty, meps_empty]


theorem dominated_mplusReal {p : ℝ} (hp : 0 < p) {Ω : Set (Sp N)} (hΩfin : volume Ω ≠ ⊤)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ ε > 0, ∀ x ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : MemLp F (ENNReal.ofReal p) (volume.restrict Ω))
    (ν : VectorMeasure (Sp N) (Rl l)) (μ : Measure (Sp N)) :
    Dominated μ (alphaUNu p C Ω F ν) Ω (mplusReal p fε F ν) := by
  intro O hO hOΩ _
  have := isFiniteMeasure_alphaUNu (C := C) hp hΩfin hF ν
  rw [mplusReal, abs_of_nonneg ENNReal.toReal_nonneg, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (mplus_le_alpha hΩfin hC hgr hF.1 ν hO hOΩ)


theorem subadditive_mplusReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p)
    {Ω : Set (Sp N)} (hΩfin : volume Ω ≠ ⊤)
    {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hgr : ∀ ε > 0, ∀ x ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)))
    {F : Sp N → Mat m N} (hF : MemLp F (ENNReal.ofReal p) (volume.restrict Ω))
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) :
    Subadditive ((muOf νs).restrict Ω) Ω (mplusReal p fε F ν) := by
  intro U V O hU hV hO _ _ hOΩ hd hUO hVO hnull
  have hUVm : MeasurableSet (U ∪ V) := hU.measurableSet.union hV.measurableSet
  have hSΩ : O \ (U ∪ V) ⊆ Ω := sdiff_subset.trans hOΩ
  have hmu : muOf νs (O \ (U ∪ V)) = 0 := by
    rwa [Measure.restrict_apply (hO.measurableSet.diff hUVm), inter_eq_left.2 hSΩ] at hnull
  have hvol : volume (O \ (U ∪ V)) = 0 := by
    have h := hmu
    simp only [muOf, Measure.add_apply] at h
    exact (add_eq_zero.1 h).1
  have hνS : ν (O \ (U ∪ V)) = 0 := by
    have h := variation_absolutelyContinuous_muOf hdec hmu
    exact enorm_eq_zero.1 (le_antisymm ((VectorMeasure.enorm_measure_le_variation _ _).trans
      h.le) zero_le)
  have ha : ν O = ν U + ν V := by
    have h := VectorMeasure.of_union (v := ν) (disjoint_sdiff_right (s := U ∪ V) (t := O))
      hUVm (hO.measurableSet.diff hUVm)
    rw [union_sdiff_cancel (union_subset hUO hVO)] at h
    rw [h, hνS, add_zero, VectorMeasure.of_union hd hU.measurableSet hV.measurableSet]
  have hle : mplus (ENNReal.ofReal p) fε F ν O ≤
      mplus (ENNReal.ofReal p) fε F ν U + mplus (ENNReal.ofReal p) fε F ν V := by
    refine (limsup_le_limsup (Eventually.of_forall fun ε => ?_)).trans
      (ENNReal.limsup_add_le' _ _)
    exact meps_subadd hU hV hd hUO hVO hvol ha
  have := isFiniteMeasure_alphaUNu (C := C) hp hΩfin hF ν
  have hfin : ∀ W, IsOpen W → W ⊆ Ω → mplus (ENNReal.ofReal p) fε F ν W ≠ ⊤ := fun W hW hWΩ =>
    ne_top_of_le_ne_top (measure_ne_top (alphaUNu p C Ω F ν) W)
      (mplus_le_alpha hΩfin hC hgr hF.1 ν hW hWΩ)
  rw [mplusReal, mplusReal, mplusReal, ← ENNReal.toReal_add (hfin U hU (hUO.trans hOΩ))
    (hfin V hV (hVO.trans hOΩ))]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin U hU (hUO.trans hOΩ),
    hfin V hV (hVO.trans hOΩ)⟩) hle




theorem mplusReal_div_eq (p : ℝ) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (F : Sp N → Mat m N)
    (ν : VectorMeasure (Sp N) (Rl l)) (U : Set (Sp N)) {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    mplusReal p fε F ν U / c.toReal =
      (limsup (fun ε => meps (ENNReal.ofReal p) (fε ε) F (ν U) U / c) (𝓝[>] 0)).toReal := by
  rw [mplusReal, ← ENNReal.toReal_div]
  congr 1
  simp only [div_eq_mul_inv]
  rw [ENNReal.limsup_mul_const_of_ne_top (ENNReal.inv_ne_top.2 hc0), mplus, mul_comm]





theorem ae_tendsto_ratio_sigma [NeZero N] {M σ : Measure (Sp N)} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hσM : σ ≤ M)
    (hratio : ∀ᵐ x ∂σ, Tendsto (fun ρ => M (cube ρ x) / σ (cube ρ x)) (𝓝[>] 0) (𝓝 1))
    {G : Set (Sp N) → ℝ} {D : Sp N → ℝ} {S : Sp N → Set ℝ} (hS : ∀ x, S x ⊆ Ioi 0)
    (hlim : ∀ᵐ x ∂(M.restrict Ω),
      Tendsto (fun ρ => G (cube ρ x) / ((M.restrict Ω) (cube ρ x)).toReal) (𝓝[S x] 0)
        (𝓝 (D x))) :
    ∀ᵐ x ∂(σ.restrict Ω), Tendsto (fun ρ => G (cube ρ x) / (σ (cube ρ x)).toReal)
      (𝓝[S x] 0) (𝓝 (D x)) := by
  have hac : σ.restrict Ω ≪ M.restrict Ω :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono le_rfl hσM)
  filter_upwards [ae_restrict_of_ae hratio, hac.ae_le hlim, ae_restrict_mem hΩ.measurableSet]
    with x hr hl hxΩ
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hr' : Tendsto (fun ρ => (M (cube ρ x)).toReal / (σ (cube ρ x)).toReal) (𝓝[S x] 0)
      (𝓝 1) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (hr.mono_left (nhdsWithin_mono _ (hS x))))
    simpa [Function.comp_def, ENNReal.toReal_div] using h
  have hsmall : ∀ᶠ ρ in 𝓝[S x] 0, 0 < ρ ∧ ρ < 2 * r :=
    (eventually_mem_nhdsWithin.mono fun ρ hρ => hS x hρ).and
      (nhdsWithin_le_nhds (eventually_lt_nhds (by linarith)))
  have hne : ∀ᶠ ρ in 𝓝[S x] 0, (M (cube ρ x)).toReal / (σ (cube ρ x)).toReal ≠ 0 :=
    hr'.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have h := hl.mul hr'
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hsmall, hne] with ρ ⟨hρ0, hρr⟩ hρne
  have hsub : cube ρ x ⊆ Ω := by
    rw [cube_eq_ball hρ0]
    exact (ball_subset_ball (by linarith)).trans hball
  have hMne : (M (cube ρ x)).toReal ≠ 0 := fun h0 => hρne (by rw [h0, zero_div])
  rw [Measure.restrict_apply (isOpen_cube ρ x).measurableSet, inter_eq_left.2 hsub]
  exact div_mul_div_cancel₀ hMne








theorem vitali_pre [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞}
    (hgrowth : GrowthC1 p Ω fε) (u : W1p N m (ENNReal.ofReal p) Ω)
    {ν : VectorMeasure (Sp N) (Rl l)} {g : Sp N → Rl l} {νs : VectorMeasure (Sp N) (Rl l)}
    {w : Sp N → Rl l} (hdec : LebesgueDecomp Ω ν g νs w) :
    (∀ᵐ x ∂((muOf νs).restrict Ω),
      Dlower ((muOf νs).restrict Ω) Ω (fun Q => mplusReal p fε u.grad ν Q.toSet) x =
        Dupper ((muOf νs).restrict Ω) Ω (fun Q => mplusReal p fε u.grad ν Q.toSet) x ∧
      Dlower ((muOf νs).restrict Ω) Ω (fun Q => mplusReal p fε u.grad ν Q.toSet) x ≠ ⊥ ∧
      Dlower ((muOf νs).restrict Ω) Ω (fun Q => mplusReal p fε u.grad ν Q.toSet) x ≠ ⊤) ∧
    Measurable (fun x =>
      (Dlower ((muOf νs).restrict Ω) Ω (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal) ∧
    (∀ σ ∈ ({volume, νs.variation} : Set (Measure (Sp N))),
      (∀ᵐ x ∂(σ.restrict Ω), Tendsto
        (fun ρ => mplusReal p fε u.grad ν (cube ρ x) / (σ (cube ρ x)).toReal)
        (𝓝[{ρ : ℝ | 0 < ρ ∧ (muOf νs).restrict Ω (frontier (cube ρ x)) = 0}] 0)
        (𝓝 (Dlower ((muOf νs).restrict Ω) Ω
          (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal)) ∧
      IntegrableOn (fun x =>
        (Dlower ((muOf νs).restrict Ω) Ω (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal)
        Ω σ) ∧
    ∀ O : Set (Sp N), IsOpen O → O ⊆ Ω →
      Vminus ((muOf νs).restrict Ω) (fun Q => mplusReal p fε u.grad ν Q.toSet) O ≤
        (((∫ x in O, (Dlower ((muOf νs).restrict Ω) Ω
            (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal) +
          ∫ x in O, (Dlower ((muOf νs).restrict Ω) Ω
            (fun Q => mplusReal p fε u.grad ν Q.toSet) x).toReal ∂νs.variation : ℝ) : EReal) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 (Fact.out)
  have hp0 : 0 < p := by linarith
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  obtain ⟨-, c, C, -, hC, hgr⟩ := hgrowth
  have hgr' : ∀ ε > 0, ∀ x ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
      fε ε x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖)) :=
    fun ε hε x hx ξ v => (hgr ε hε x hx ξ v).2
  have := isFiniteMeasure_variation νs
  set μ : Measure (Sp N) := (muOf νs).restrict Ω with hμ_def
  have hμfin : IsFiniteMeasure μ := ⟨by
    rw [hμ_def, Measure.restrict_apply_univ, muOf, Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨hΩfin.lt_top, measure_lt_top _ _⟩⟩
  have hαfin := isFiniteMeasure_alphaUNu (C := C) hp0 hΩfin u.memLp_grad ν
  have hμμ : μ.restrict Ω = μ := by
    rw [hμ_def, Measure.restrict_restrict hΩm, inter_self]
  have hT := vitali_envelope_1 (alphaUNu_ac (C := C) (p := p) u.grad hdec) hΩ
    (mplusReal_empty p fε u.grad ν)
    (dominated_mplusReal hp0 hΩfin hC.le hgr' u.memLp_grad ν μ)
    (subadditive_mplusReal hp0 hΩfin hC.le hgr' u.memLp_grad hdec)
  rw [hμμ] at hT
  obtain ⟨h1, hint, -, hlim, hV⟩ := hT
  have hint' : Integrable (fun x => (Dlower μ Ω (fun Q => mplusReal p fε u.grad ν Q.toSet)
      x).toReal) μ := by
    have h := hint
    rwa [IntegrableOn, hμμ] at h
  have hsing : νs.variation ⟂ₘ volume := hdec.2.2.1
  have hle : ∀ σ ∈ ({volume, νs.variation} : Set (Measure (Sp N))), σ ≤ muOf νs := by
    intro σ hσ
    rcases hσ with rfl | rfl
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  refine ⟨h1, (measurable_Dlower μ Ω _).ereal_toReal, fun σ hσ => ⟨?_, ?_⟩, fun O hO hOΩ => ?_⟩
  · refine ae_tendsto_ratio_sigma hΩ (hle σ hσ) ?_ (fun x ρ hρ => hρ.1) hlim
    rcases hσ with rfl | rfl
    · exact (splitting_ratio νs hsing).1
    · exact (splitting_ratio νs hsing).2
  · exact hint'.mono_measure (Measure.restrict_mono le_rfl (hle σ hσ))
  · refine (hV O hO hOΩ).trans (le_of_eq ?_)
    congr 1
    have hμO : μ.restrict O = volume.restrict O + νs.variation.restrict O := by
      rw [hμ_def, Measure.restrict_restrict hO.measurableSet, inter_eq_left.2 hOΩ, muOf,
        Measure.restrict_add]
    have hiO : Integrable (fun x => (Dlower μ Ω (fun Q => mplusReal p fε u.grad ν Q.toSet)
        x).toReal) (μ.restrict O) := hint'.restrict
    rw [hμO] at hiO ⊢
    exact integral_add_measure (hiO.mono_measure (Measure.le_add_right le_rfl))
      (hiO.mono_measure (Measure.le_add_left le_rfl))

end Soboxmeasures


end BenBelgacemBennequin
