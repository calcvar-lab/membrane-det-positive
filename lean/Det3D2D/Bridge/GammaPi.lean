import Det3D2D.Section3.AvgMap
import Det3D2D.Section3.Theorem3D2DBis
import Det3D2D.Bridge.Definitions
import Det3D2D.Weak.WeakGrad
import Det3D2D.Weak.BridgeGen

/-! The first geometric rescaling lemmas for the `GammaPiConverges` interface. -/

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal Pointwise

namespace Det3D2D.Bridge

open Det3D2D.Sec3

/-- Largest recovery accuracy level whose threshold has been reached by index `n`. -/
noncomputable def recoveryStage (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => N k ≤ n) n

lemma recoveryStage_le (N : ℕ → ℕ) (n : ℕ) : recoveryStage N n ≤ n :=
  Nat.findGreatest_le n

lemma recoveryStage_threshold (N : ℕ → ℕ) (n : ℕ) (h0 : N 0 ≤ n) :
    N (recoveryStage N n) ≤ n := by
  exact Nat.findGreatest_spec (P := fun k => N k ≤ n) (m := 0) (n := n)
    (by omega) h0

lemma le_recoveryStage_of_threshold_le (N : ℕ → ℕ) (k n : ℕ)
    (hkn : k ≤ n) (hNk : N k ≤ n) : k ≤ recoveryStage N n := by
  exact Nat.le_findGreatest hkn hNk

/-- If threshold `N k` is at least `k`, the selected stage tends to infinity. -/
lemma tendsto_recoveryStage_atTop (N : ℕ → ℕ) (hN : ∀ k, k ≤ N k) :
    Tendsto (recoveryStage N) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨N k, ?_⟩
  intro n hn
  exact le_recoveryStage_of_threshold_le N k n (le_trans (hN k) hn) hn

/-- Abstract diagonal lemma: choose the largest accuracy level reached by each
index. Strong-average errors and energy slacks both vanish along this diagonal. -/
lemma recovery_diagonal_bounds {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {S : Set (Sp 2)} {W : M33 → ℝ≥0∞} {ε : ℕ → ℝ}
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (E : ℝ≥0∞)
    (N : ℕ → ℕ) (hN : ∀ k, k ≤ N k)
    (φk : ∀ k n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (err slack : ℕ → ℝ≥0∞)
    (herr : Tendsto err atTop (𝓝 0)) (hslack : Tendsto slack atTop (𝓝 0))
    (hErr : ∀ k n, N k ≤ n → eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φk k n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S) ≤ err k)
    (hEnergy : ∀ k n, N k ≤ n →
      BenBelgacemBennequin.thinEnergy W (ε n) (φk k n) ≤ E + slack k) :
    let φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)) :=
      fun n => φk (recoveryStage N n) n
    Tendsto (fun n => eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
    limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤ E := by
  dsimp
  let k : ℕ → ℕ := recoveryStage N
  have hk : Tendsto k atTop atTop := tendsto_recoveryStage_atTop N hN
  have herr' := herr.comp hk
  have hslack' := hslack.comp hk
  have hzero : ∀ᶠ n in atTop, N 0 ≤ n := eventually_ge_atTop (N 0)
  have hErrEvent : ∀ᶠ n in atTop, eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φk (k n) n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S) ≤ err (k n) := by
    filter_upwards [hzero] with n hn
    exact hErr (k n) n (recoveryStage_threshold N n hn)
  have hStrong : Tendsto (fun n => eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φk (k n) n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro a ha
    filter_upwards [ENNReal.tendsto_nhds_zero.1 herr' a ha, hErrEvent] with n h₁ h₂
    exact h₂.trans h₁
  have hEnergyEvent : ∀ᶠ n in atTop,
      BenBelgacemBennequin.thinEnergy W (ε n) (φk (k n) n) ≤ E + slack (k n) := by
    filter_upwards [hzero] with n hn
    exact hEnergy (k n) n (recoveryStage_threshold N n hn)
  have hlim : limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
      (φk (k n) n)) atTop ≤ limsup (fun n => E + slack (k n)) atTop :=
    limsup_le_limsup hEnergyEvent
  have hlim' : limsup (fun n => E + slack (k n)) atTop ≤ E := by
    apply (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).2
    intro y hEy
    obtain ⟨z, hEz, hzy⟩ := exists_between hEy
    have hδpos : 0 < z - E := tsub_pos_iff_lt.mpr hEz
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hslack' (z - E) hδpos] with n hδ
    calc
      E + slack (k n) ≤ E + (z - E) := add_le_add_right hδ E
      _ = z := by rw [add_comm, tsub_add_cancel_of_le hEz.le]
      _ ≤ y := hzy.le
  have hlim'' : limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
      (φk (k n) n)) atTop ≤ E := hlim.trans hlim'
  exact ⟨hStrong, hlim''⟩

/-- The change of variables from a physical thin layer to the fixed unit layer. -/
noncomputable def rescaleThinPoint (ε : ℝ) (y : Sp 3) : Sp 3 := ![y 0, y 1, ε⁻¹ * y 2]

/-- Linear map from the fixed unit layer to the physical layer. -/
noncomputable def scaleThinCLM (ε : ℝ) : Sp 3 →L[ℝ] Sp 3 := Sec3.diagScale ε⁻¹

/-- Continuous-linear equivalence underlying the thickness pullback. -/
noncomputable def scaleThinCLE {ε : ℝ} (hε : 0 < ε) : Sp 3 ≃L[ℝ] Sp 3 :=
  Sec3.diagScaleCLE (inv_ne_zero hε.ne')

/-- The determinant of the vertical dilation is exactly its thickness. -/
lemma scaleThinCLM_det {ε : ℝ} (hε : ε ≠ 0) :
    LinearMap.det (scaleThinCLM ε).toLinearMap = ε := by
  have hL : (scaleThinCLM ε).toLinearMap =
      LinearMap.pi (fun i : Fin 3 =>
        ((if i = 2 then ε else 1) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp
          (LinearMap.proj i)) := by
    ext x i
    fin_cases i <;> simp [scaleThinCLM, Sec3.diagScale, hε]
  rw [hL, LinearMap.det_pi]
  rw [Fin.prod_univ_three]
  simp

/-- Positive thickness rescales the variable thin domain exactly to the fixed layer. -/
lemma rescaleThinPoint_mem_thin {S : Set (Sp 2)} {ε : ℝ} (hε : 0 < ε)
    {y : Sp 3} : y ∈ BenBelgacemBennequin.thinDomain S ε ↔
      rescaleThinPoint ε y ∈ thin S := by
  have hhor : hor (rescaleThinPoint ε y) = ![y 0, y 1] := by
    ext i
    fin_cases i <;> simp [hor, rescaleThinPoint]
  simp only [BenBelgacemBennequin.thinDomain, Set.mem_setOf_eq, thin, Set.mem_setOf_eq]
  rw [hhor]
  have hlast : (rescaleThinPoint ε y) 2 = y 2 / ε := by
    simp [rescaleThinPoint, div_eq_mul_inv, mul_comm]
  rw [hlast]
  constructor
  · rintro ⟨hS, hy⟩
    refine ⟨hS, ?_⟩
    rw [mem_Ioo]
    constructor
    · exact (lt_div_iff₀ hε).2 (by nlinarith [abs_lt.mp hy])
    · exact (div_lt_iff₀ hε).2 (by nlinarith [abs_lt.mp hy])
  · rintro ⟨hS, hy⟩
    refine ⟨hS, ?_⟩
    rw [abs_lt]
    constructor
    · convert (lt_div_iff₀ hε).1 hy.1 using 1 <;> ring
    · convert (div_lt_iff₀ hε).1 hy.2 using 1 <;> ring

/-- On the lifted coordinates `(x, ε t)`, the thickness rescaling is exactly
the fixed-layer coordinate `(x,t)`. -/
lemma rescaleThinPoint_lift_mul {ε : ℝ} (hε : ε ≠ 0)
    (x : Sp 2) (t : ℝ) :
    rescaleThinPoint ε (lift x (ε * t)) = lift x t := by
  ext i
  fin_cases i <;> simp [rescaleThinPoint, lift, Fin.snoc] <;> field_simp [hε]

/-- Membership of lifted points is transported between the physical layer and
the fixed unit layer by the vertical rescaling. -/
lemma lift_scaled_mem_thinDomain {S : Set (Sp 2)} {ε : ℝ} (hε : 0 < ε)
    (x : Sp 2) (t : ℝ) :
    lift x (ε * t) ∈ BenBelgacemBennequin.thinDomain S ε ↔
      x ∈ S ∧ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rw [rescaleThinPoint_mem_thin hε, rescaleThinPoint_lift_mul hε.ne']
  simp [thin, hor_lift, lift_two]

/-- The vertical interval in the physical layer has length `ε`, the Jacobian
factor appearing in the thickness change of variables. -/
lemma volume_scaled_thickness_interval (ε : ℝ) :
    volume (Set.Ioo (-ε / 2) (ε / 2)) = ENNReal.ofReal ε := by
  rw [Real.volume_Ioo]
  congr 1 <;> ring

/-- The physical thin domain is the preimage of the corresponding product
under the measure-preserving coordinate split. -/
lemma thinDomain_eq_split_preimage {S : Set (Sp 2)} {ε : ℝ} :
    BenBelgacemBennequin.thinDomain S ε =
      splitE ⁻¹' (Set.Ioo (-ε / 2) (ε / 2) ×ˢ S) := by
  ext y
  have hhor : ![y 0, y 1] = hor y := by
    ext i
    fin_cases i <;> simp [hor]
  simp [BenBelgacemBennequin.thinDomain, splitE_apply, hhor, abs_lt, and_comm]
  intro _ _
  constructor <;> intro hlow <;> nlinarith

/-- The physical thin domain is bounded whenever its planar base is bounded. -/
lemma isBounded_thinDomain {S : Set (Sp 2)} (hSb : Bornology.IsBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    Bornology.IsBounded (BenBelgacemBennequin.thinDomain S ε) := by
  obtain ⟨R, hR⟩ := hSb.subset_closedBall (0 : Sp 2)
  let M := max R (|ε| / 2) + 1
  refine (Metric.isBounded_closedBall (x := (0 : Sp 3)) (r := M)).subset ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by dsimp [M]; positivity)).2 ?_
  intro i
  have hbase : ‖![y 0, y 1]‖ ≤ R := by
    have h := hR hy.1
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  have hεy : ‖y 2‖ ≤ |ε| / 2 := by
    simpa [Real.norm_eq_abs, abs_of_pos hε] using hy.2.le
  fin_cases i
  · calc
      ‖y 0‖ ≤ R := (norm_le_pi_norm (![y 0, y 1] : Sp 2) 0).trans hbase
      _ ≤ M := by dsimp [M]; nlinarith [le_max_left R (|ε| / 2)]
  · calc
      ‖y 1‖ ≤ R := (norm_le_pi_norm (![y 0, y 1] : Sp 2) 1).trans hbase
      _ ≤ M := by dsimp [M]; nlinarith [le_max_left R (|ε| / 2)]
  · calc
      ‖y 2‖ ≤ |ε| / 2 := hεy
      _ ≤ M := by dsimp [M]; nlinarith [le_max_right R (|ε| / 2)]

/-- The vertical dilation maps the fixed layer onto the physical thin domain. -/
lemma scaleThinCLM_preimage_thinDomain {S : Set (Sp 2)} {ε : ℝ} (hε : 0 < ε) :
    scaleThinCLM ε ⁻¹' BenBelgacemBennequin.thinDomain S ε = thin S := by
  ext y
  have hinv : rescaleThinPoint ε (scaleThinCLM ε y) = y := by
    ext i
    fin_cases i <;> simp [rescaleThinPoint, scaleThinCLM, Sec3.diagScale] <;>
      field_simp [hε.ne']
  change scaleThinCLM ε y ∈ BenBelgacemBennequin.thinDomain S ε ↔ y ∈ thin S
  rw [rescaleThinPoint_mem_thin hε, hinv]

lemma scaleThinCLE_symm_apply {ε : ℝ} (hε : 0 < ε) (y : Sp 3) :
    (scaleThinCLE hε).symm y = rescaleThinPoint ε y := by
  change (Sec3.diagScaleCLE (inv_ne_zero hε.ne')).symm y = rescaleThinPoint ε y
  ext i
  fin_cases i <;>
    simp [Sec3.diagScaleCLE, Sec3.diagScale, rescaleThinPoint, hε.ne']

lemma scaleThinCLE_symm_toCLM {ε : ℝ} (hε : 0 < ε) :
    (scaleThinCLE hε).symm.toContinuousLinearMap = Sec3.diagScale ε := by
  ext y i
  change ((scaleThinCLE hε).symm y) i = (Sec3.diagScale ε y) i
  rw [scaleThinCLE_symm_apply hε]
  fin_cases i <;> simp [Sec3.diagScale, rescaleThinPoint, div_eq_mul_inv, mul_comm]

lemma rescaleThinPoint_scaleThinCLM {ε : ℝ} (hε : 0 < ε) (y : Sp 3) :
    rescaleThinPoint ε (scaleThinCLM ε y) = y := by
  ext i
  fin_cases i <;>
    simp [rescaleThinPoint, scaleThinCLM, Sec3.diagScale] <;>
    field_simp [hε.ne'] <;> ring

lemma scaleThinCLM_rescaleThinPoint {ε : ℝ} (hε : 0 < ε) (y : Sp 3) :
    scaleThinCLM ε (rescaleThinPoint ε y) = y := by
  ext i
  fin_cases i <;>
    simp [rescaleThinPoint, scaleThinCLM, Sec3.diagScale] <;>
    field_simp [hε.ne'] <;> ring

/-- On the restricted layer measures, the linear dilation scales volume by
`ε⁻¹`; the determinant computation is isolated in `scaleThinCLM_det`. -/
lemma map_scaleThinCLM_volume_restrict {S : Set (Sp 2)} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) :
    Measure.map (scaleThinCLM ε) (volume.restrict (thin S)) =
      ENNReal.ofReal ε⁻¹ • volume.restrict (BenBelgacemBennequin.thinDomain S ε) := by
  have htarget : MeasurableSet (BenBelgacemBennequin.thinDomain S ε) := by
    rw [thinDomain_eq_split_preimage]
    exact (measurableSet_Ioo.prod hS).preimage splitE.measurable
  have hdet : LinearMap.det (scaleThinCLM ε).toLinearMap ≠ 0 := by
    rw [scaleThinCLM_det hε.ne']
    exact hε.ne'
  calc
    Measure.map (scaleThinCLM ε) (volume.restrict (thin S)) =
        (volume.map (scaleThinCLM ε)).restrict
          (BenBelgacemBennequin.thinDomain S ε) := by
      rw [← scaleThinCLM_preimage_thinDomain hε,
        Measure.restrict_map (scaleThinCLM ε).continuous.measurable htarget]
    _ = ENNReal.ofReal ε⁻¹ • volume.restrict
          (BenBelgacemBennequin.thinDomain S ε) := by
      have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := volume) hdet
      change Measure.map (scaleThinCLM ε).toLinearMap volume = _ at hmap
      rw [show (scaleThinCLM ε : Sp 3 → Sp 3) = (scaleThinCLM ε).toLinearMap from rfl,
        hmap, scaleThinCLM_det hε.ne']
      simp [abs_of_pos (inv_pos.mpr hε)]

/-- Pullback of a Sobolev representative by the vertical dilation.  The weak
gradient is transported by the general linear-equivalence chain rule; both
`MemLp` fields follow from the same Jacobian rescaling of restricted volume. -/
noncomputable def W1p.pullbackThin {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) : W1p 3 3 P (thin S) where
  toFun := fun x => u.toFun (scaleThinCLM ε x)
  grad := fun x => (u.grad (scaleThinCLM ε x)).comp (scaleThinCLM ε)
  memLp := by
    have hc : ENNReal.ofReal ε⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
    have hm := u.memLp.smul_measure hc
    rw [← map_scaleThinCLM_volume_restrict hS hε] at hm
    exact hm.comp_of_map (scaleThinCLM ε).continuous.aemeasurable
  memLp_grad := by
    have hc : ENNReal.ofReal ε⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
    have hm := u.memLp_grad.smul_measure hc
    rw [← map_scaleThinCLM_volume_restrict hS hε] at hm
    let C : M33 →L[ℝ] M33 :=
      (ContinuousLinearMap.compL ℝ (Sp 3) (Sp 3) (Tgt 3)).flip (scaleThinCLM ε)
    change MemLp (fun x => C (u.grad (scaleThinCLM ε x))) P (volume.restrict (thin S))
    exact C.comp_memLp' (hm.comp_of_map (scaleThinCLM ε).continuous.aemeasurable)
  weak := by
    rw [← scaleThinCLM_preimage_thinDomain hε]
    exact Det3D2D.Weak.HasWeakGrad.comp_continuousLinearEquiv u.weak
      (scaleThinCLE hε)

/-- Inverse Sobolev rescaling: a fixed-layer state is transported back to the
physical layer by the inverse vertical dilation. -/
noncomputable def W1p.pushThin {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (thin S)) :
    W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε) := by
  let L := scaleThinCLE hε
  let T := L.symm
  have hT (y : Sp 3) : T y = rescaleThinPoint ε y := scaleThinCLE_symm_apply hε y
  have hpre : T ⁻¹' thin S = BenBelgacemBennequin.thinDomain S ε := by
    ext y
    rw [Set.mem_preimage, hT y]
    exact (rescaleThinPoint_mem_thin hε).symm
  have hdet : LinearMap.det T.toLinearEquiv.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hdetval : LinearMap.det T.toLinearEquiv.toLinearMap = ε⁻¹ := by
    have hTlin : T.toLinearEquiv.toLinearMap =
        (scaleThinCLM ε⁻¹).toLinearMap := by
      apply LinearMap.ext
      intro y
      ext i
      change (T y) i = (scaleThinCLM ε⁻¹ y) i
      rw [hT y]
      fin_cases i <;> simp [scaleThinCLM, Sec3.diagScale, rescaleThinPoint,
        div_eq_mul_inv, mul_comm]
    rw [hTlin, scaleThinCLM_det (inv_ne_zero hε.ne')]
  have hmap0 : Measure.map T.toLinearEquiv volume = ENNReal.ofReal ε • volume := by
    have hm := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := volume) hdet
    change Measure.map T.toLinearEquiv.toLinearMap volume =
      ENNReal.ofReal |(LinearMap.det T.toLinearEquiv.toLinearMap)⁻¹| • volume at hm
    rw [hdetval, inv_inv, abs_of_pos hε] at hm
    exact hm
  have hmap : Measure.map T.toLinearEquiv (volume.restrict
      (BenBelgacemBennequin.thinDomain S ε)) =
      ENNReal.ofReal ε • volume.restrict (thin S) := by
    have ht : MeasurableSet (thin S) := measurableSet_thin hS
    calc
      Measure.map T.toLinearEquiv (volume.restrict
          (BenBelgacemBennequin.thinDomain S ε)) =
          (Measure.map T.toLinearEquiv volume).restrict (thin S) := by
        rw [← hpre]
        exact (Measure.restrict_map T.continuous.measurable ht).symm
      _ = ENNReal.ofReal ε • volume.restrict (thin S) := by
        rw [hmap0]
        ext A hA
        simp
  have hc : ENNReal.ofReal ε ≠ ∞ := ENNReal.ofReal_ne_top
  exact
    { toFun := fun y => u.toFun (T y)
      grad := fun y => (u.grad (T y)).comp T.toContinuousLinearMap
      memLp := by
        have hm := u.memLp.smul_measure hc
        rw [← hmap] at hm
        exact hm.comp_of_map T.continuous.aemeasurable
      memLp_grad := by
        have hm := u.memLp_grad.smul_measure hc
        rw [← hmap] at hm
        let C : M33 →L[ℝ] M33 :=
          (ContinuousLinearMap.compL ℝ (Sp 3) (Sp 3) (Tgt 3)).flip T.toContinuousLinearMap
        change MemLp (fun y => C (u.grad (T y))) P (volume.restrict
          (BenBelgacemBennequin.thinDomain S ε))
        exact C.comp_memLp' (hm.comp_of_map T.continuous.aemeasurable)
      weak := by
        have hw := Det3D2D.Weak.HasWeakGrad.comp_continuousLinearEquiv u.weak T
        simpa [hpre] using hw }

@[simp] lemma W1p.pushThin_grad {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (thin S)) :
    (W1p.pushThin hS hε u).grad =
      fun y => (u.grad (rescaleThinPoint ε y)).comp (Sec3.diagScale ε) := by
  funext y
  change (u.grad ((scaleThinCLE hε).symm y)).comp
      (scaleThinCLE hε).symm.toContinuousLinearMap = _
  rw [scaleThinCLE_symm_apply hε, scaleThinCLE_symm_toCLM hε]

@[simp] lemma W1p.pushThin_toFun {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (thin S)) :
    (W1p.pushThin hS hε u).toFun =
      fun y => u.toFun (rescaleThinPoint ε y) := by
  funext y
  change u.toFun ((scaleThinCLE hε).symm y) = _
  rw [scaleThinCLE_symm_apply hε]

@[simp] lemma W1p.pullbackThin_toFun {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    (W1p.pullbackThin hS hε u).toFun = fun x => u.toFun (scaleThinCLM ε x) := rfl

lemma W1p.pullbackThin_pushThin_toFun {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (thin S)) :
    (W1p.pullbackThin hS hε (W1p.pushThin hS hε u)).toFun = u.toFun := by
  funext y
  rw [W1p.pullbackThin_toFun, W1p.pushThin_toFun]
  change u.toFun (rescaleThinPoint ε (scaleThinCLM ε y)) = u.toFun y
  rw [rescaleThinPoint_scaleThinCLM hε]

@[simp] lemma W1p.pullbackThin_grad {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    (W1p.pullbackThin hS hε u).grad =
      fun x => (u.grad (scaleThinCLM ε x)).comp (scaleThinCLM ε) := rfl

lemma W1p.pullbackThin_pushThin_grad {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (thin S)) :
    (W1p.pullbackThin hS hε (W1p.pushThin hS hε u)).grad = u.grad := by
  funext y
  rw [W1p.pullbackThin_grad, W1p.pushThin_grad]
  have hcomp : (Sec3.diagScale ε).comp (scaleThinCLM ε) =
      ContinuousLinearMap.id ℝ (Sp 3) := by
    ext z i
    fin_cases i <;> simp [Sec3.diagScale, scaleThinCLM] <;>
      field_simp [hε.ne'] <;> ring
  have hp : rescaleThinPoint ε (scaleThinCLM ε y) = y :=
    rescaleThinPoint_scaleThinCLM hε y
  change ((u.grad (rescaleThinPoint ε (scaleThinCLM ε y))).comp
      (Sec3.diagScale ε)).comp (scaleThinCLM ε) = u.grad y
  rw [hp, ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_id]

/-- The thickness dilation sends a fixed-layer point `(x,t)` to `(x,ε t)`. -/
lemma scaleThinCLM_lift {ε : ℝ} (hε : 0 < ε) (x : Sp 2) (t : ℝ) :
    scaleThinCLM ε (lift x t) = BenBelgacemBennequin.liftPt x (ε * t) := by
  have hL' : scaleThinCLM ε (lift x t) = lift x (ε * t) := by
    ext i
    fin_cases i <;> simp [scaleThinCLM, Sec3.diagScale, lift, Fin.snoc]
  have hLift : lift x (ε * t) = BenBelgacemBennequin.liftPt x (ε * t) := by
    ext i
    fin_cases i <;> simp [lift, BenBelgacemBennequin.liftPt, Fin.snoc]
  exact hL'.trans hLift

/-- The thickness pullback leaves horizontal directions unchanged. -/
lemma scaleThinCLM_comp_incl12 {ε : ℝ} (hε : 0 < ε) :
    (scaleThinCLM ε).comp incl12 = incl12 := by
  ext x i
  fin_cases i <;> simp [scaleThinCLM, Sec3.diagScale, Sec3.incl12]

/-- The two files' planar inclusions are the same linear map. -/
lemma incl12_eq_inclPlane : incl12 = BenBelgacemBennequin.inclPlane := by
  ext x i
  fin_cases i <;> simp [Sec3.incl12, BenBelgacemBennequin.inclPlane]

/-- The pulled-back weak gradient, restricted to planar directions, is the
physical weak gradient at the rescaled point. -/
lemma W1p.pullbackThin_grad_comp_incl12 {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) (y : Sp 3) :
    ((W1p.pullbackThin hS hε u).grad y).comp incl12 =
      (u.grad (scaleThinCLM ε y)).comp incl12 := by
  rw [W1p.pullbackThin_grad]
  rw [ContinuousLinearMap.comp_assoc, scaleThinCLM_comp_incl12 hε]

/-- At a fixed-layer point `(x,t)`, horizontal derivatives of the pullback
are the physical horizontal derivatives at `(x, εt)`. -/
lemma W1p.pullbackThin_grad_comp_incl12_lift {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) (x : Sp 2) (t : ℝ) :
    ((W1p.pullbackThin hS hε u).grad (lift x t)).comp incl12 =
      (u.grad (BenBelgacemBennequin.liftPt x (ε * t))).comp incl12 := by
  rw [W1p.pullbackThin_grad_comp_incl12 hS hε]
  rw [scaleThinCLM_lift hε]

/-- Averaging commutes with the Sobolev pullback: averaging `φ(x, ε t)` on the
unit interval equals the normalized average of `φ` on the physical interval. -/
lemma avg_pullbackThin_toFun {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) (x : Sp 2) :
    avg (W1p.pullbackThin hS hε φ).toFun x = BenBelgacemBennequin.avgFun ε φ x := by
  rw [avg_eq_avgE, avgE]
  change ∫ t in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      (W1p.pullbackThin hS hε φ).toFun (lift x t) = _
  rw [show (fun t => (W1p.pullbackThin hS hε φ).toFun (lift x t)) =
      fun t => φ.toFun (BenBelgacemBennequin.liftPt x (ε * t)) by
        funext t
        change φ.toFun (scaleThinCLM ε (lift x t)) = _
        rw [scaleThinCLM_lift hε]]
  let I : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hcv := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure ℝ))
    (f := fun t : ℝ => φ.toFun (BenBelgacemBennequin.liftPt x t))
    (R := ε) I hε
  have hset : ε • I = Set.Ioo (-(ε / 2)) (ε / 2) := by
    rw [show I = Set.Ioo (-1 / 2 : ℝ) (1 / 2) from rfl,
      LinearOrderedField.smul_Ioo hε]
    congr 1 <;> norm_num <;> ring
  rw [hset] at hcv
  simpa [I, BenBelgacemBennequin.avgFun, Module.finrank_self, pow_one,
    div_eq_mul_inv, mul_comm, smul_eq_mul] using hcv

lemma avgFun_pushThin_eq_avg_ae {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 P (thin S)) :
    BenBelgacemBennequin.avgFun ε (W1p.pushThin hS hε u) =ᵐ[volume.restrict S]
      avg u.toFun := by
  let up := W1p.pullbackThin hS hε (W1p.pushThin hS hε u)
  have hcomp : up.toFun = u.toFun :=
    W1p.pullbackThin_pushThin_toFun hS hε u
  have havg : avg up.toFun =ᵐ[volume.restrict S] avg u.toFun := by
    apply avg_congr_ae hS
    filter_upwards with y
    exact congrFun hcomp y
  have hchange := avg_pullbackThin_toFun hS hε (W1p.pushThin hS hε u)
  have hchange' : BenBelgacemBennequin.avgFun ε (W1p.pushThin hS hε u) =ᵐ[
      volume.restrict S] avg up.toFun :=
    Filter.Eventually.of_forall fun x => (hchange x).symm
  exact hchange'.trans havg

/-- The vertical change of variables for arbitrary vector-valued integrands. -/
lemma avg_pullbackThin_integrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε)
    (f : Sp 3 → E) (x : Sp 2) :
    Sec3.avgE (fun y => f (scaleThinCLM ε y)) x =
      ε⁻¹ • ∫ t in Set.Ioo (-(ε / 2)) (ε / 2), f (BenBelgacemBennequin.liftPt x t) := by
  rw [Sec3.avgE]
  let I : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hcv := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure ℝ)) (f := fun t : ℝ => f (BenBelgacemBennequin.liftPt x t))
    (R := ε) I hε
  have hset : ε • I = Set.Ioo (-(ε / 2)) (ε / 2) := by
    rw [show I = Set.Ioo (-1 / 2 : ℝ) (1 / 2) from rfl,
      LinearOrderedField.smul_Ioo hε]
    congr 1 <;> norm_num <;> ring
  rw [show (fun t : ℝ => f (scaleThinCLM ε (lift x t))) =
      fun t => f (BenBelgacemBennequin.liftPt x (ε * t)) by
        funext t
        rw [scaleThinCLM_lift hε]]
  rw [hset] at hcv
  simpa [I, div_eq_mul_inv, mul_comm, smul_eq_mul] using hcv

/-- The Sobolev average of the pulled-back state agrees almost everywhere
with the colleague's physical thickness average. -/
lemma avgW1p_pullbackThin_toFun_ae {p : ℝ} (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε)
    (φ : W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S ε)) :
    (avgW1p hp hSo hSb (W1p.pullbackThin hSo.measurableSet hε φ)).toFun =ᵐ[volume.restrict S]
      BenBelgacemBennequin.avgFun ε φ := by
  filter_upwards [avgW1p_toFun_ae hp hSo hSb (W1p.pullbackThin hSo.measurableSet hε φ)]
    with x hx
  rw [hx, avg_pullbackThin_toFun]

/-- Averaging preserves almost-everywhere equality for any complete normed
vector-valued integrand. -/
lemma avgE_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : Set (Sp 2)} (hSm : MeasurableSet S)
    {f f' : Sp 3 → E}
    (h : f =ᵐ[volume.restrict (thin S)] f') :
    Sec3.avgE f =ᵐ[volume.restrict S] Sec3.avgE f' := by
  have hpre : (fun q : Sp 2 × ℝ => lift q.1 q.2) ⁻¹' thin S =
      S ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext q
    simp [thin, mem_prod]
  have h1 := (measurePreserving_lift.restrict_preimage (measurableSet_thin hSm)).quasiMeasurePreserving.ae h
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  exact integral_congr_ae hx

/-- The gradient component of `avgW1p` is the average of the Sobolev gradient
representative, and hence is unchanged when that representative is replaced
almost everywhere by `u.grad`. -/
lemma avgW1p_grad_ae {p : ℝ} (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    (avgW1p hp hSo hSb u).grad =ᵐ[volume.restrict S] Sec3.avgGrad u.grad := by
  have hrep := (rep_spec hSo.measurableSet u).2.2.2.1
  have havg := avgE_congr_ae hSo.measurableSet hrep
  filter_upwards [havg] with x hx
  change (Sec3.avgE (repG hSo.measurableSet u) x).comp incl12 =
    (Sec3.avgE u.grad x).comp incl12
  exact congrArg (fun g : Mat 3 3 => g.comp incl12) hx

/-- Composing the averaged matrix gradient with the planar inclusion agrees
almost everywhere with averaging the already restricted gradient. -/
lemma avgGrad_eq_avgE_comp_ae {S : Set (Sp 2)} {g : Sp 3 → Mat 3 3}
    (hg : IntegrableOn g (thin S)) :
    Sec3.avgGrad g =ᵐ[volume.restrict S]
      fun x => Sec3.avgE (fun y => g y |>.comp incl12) x := by
  have hprod := (integrableOn_comp_lift hg).swap
  filter_upwards [hprod.prod_right_ae] with x hx
  change (Sec3.avgE g x).comp incl12 =
    Sec3.avgE (fun y => (g y).comp incl12) x
  simp only [Sec3.avgE]
  have hx' : Integrable (fun t => g (lift x t))
      (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))) := by
    simpa using hx
  let Cₗ : Mat 3 3 →ₗ[ℝ] Mat 3 2 :=
    (ContinuousLinearMap.isBoundedLinearMap_comp_right incl12).toLinearMap
  have hbound : ∀ G : Mat 3 3, ‖Cₗ G‖ ≤ 1 * ‖G‖ := by
    intro G
    change ‖G.comp incl12‖ ≤ 1 * ‖G‖
    simpa using norm_comp_incl12_le' G
  let C : Mat 3 3 →L[ℝ] Mat 3 2 := Cₗ.mkContinuous 1 hbound
  have hC := (ContinuousLinearMap.integral_comp_comm C hx').symm
  change (∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), g (lift x t)).comp incl12 =
    ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), (g (lift x t)).comp incl12
  exact hC

/-- The planar Sobolev gradient of the pulled-back average agrees almost
everywhere with the colleague's physical average of horizontal gradients. -/
lemma avgW1p_pullbackThin_grad_ae {p : ℝ} (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε)
    (φ : W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S ε)) :
    (avgW1p hp hSo hSb (W1p.pullbackThin hSo.measurableSet hε φ)).grad =ᵐ[volume.restrict S]
      BenBelgacemBennequin.avgGrad ε φ := by
  let u := W1p.pullbackThin hSo.measurableSet hε φ
  have huL : IntegrableOn u.grad (thin S) :=
    integrableOn_thin_of_memLp hSb hp u.memLp_grad
  have haeGrad := avgW1p_grad_ae hp hSo hSb u
  have haeComp := avgGrad_eq_avgE_comp_ae huL
  have hscale (x : Sp 2) :
      Sec3.avgE (fun y => (u.grad y).comp incl12) x =
        BenBelgacemBennequin.avgGrad ε φ x := by
    have hpoint (y : Sp 3) : (u.grad y).comp incl12 =
        (φ.grad (scaleThinCLM ε y)).comp incl12 := by
      exact W1p.pullbackThin_grad_comp_incl12 hSo.measurableSet hε φ y
    have hInt : Sec3.avgE (fun y => (u.grad y).comp incl12) x =
        Sec3.avgE (fun y => (φ.grad (scaleThinCLM ε y)).comp incl12) x := by
      rw [Sec3.avgE, Sec3.avgE]
      apply integral_congr_ae
      filter_upwards with t
      exact hpoint (lift x t)
    rw [hInt, avg_pullbackThin_integrand hε (fun y => (φ.grad y).comp incl12) x]
    rw [BenBelgacemBennequin.avgGrad]
    rw [← incl12_eq_inclPlane]
  filter_upwards [haeGrad, haeComp] with x hGrad hComp
  calc
    (avgW1p hp hSo hSb u).grad x = Sec3.avgGrad u.grad x := hGrad
    _ = Sec3.avgE (fun y => (u.grad y).comp incl12) x := hComp
    _ = BenBelgacemBennequin.avgGrad ε φ x := hscale x

lemma avgGrad_pushThin_eq_avgW1p_grad_ae {p : ℝ} (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    BenBelgacemBennequin.avgGrad ε (W1p.pushThin hSo.measurableSet hε u) =ᵐ[
      volume.restrict S] (avgW1p hp hSo hSb u).grad := by
  let up := W1p.pullbackThin hSo.measurableSet hε
    (W1p.pushThin hSo.measurableSet hε u)
  have hgrad : up.grad = u.grad :=
    W1p.pullbackThin_pushThin_grad hSo.measurableSet hε u
  have hrep : Sec3.avgGrad up.grad =ᵐ[volume.restrict S] Sec3.avgGrad u.grad := by
    have h := avgE_congr_ae hSo.measurableSet
      (Filter.Eventually.of_forall fun y => congrFun hgrad y)
    filter_upwards [h] with x hx
    change (Sec3.avgE up.grad x).comp incl12 = (Sec3.avgE u.grad x).comp incl12
    exact congrArg (fun g : Mat 3 3 => g.comp incl12) hx
  have hleft := avgW1p_pullbackThin_grad_ae hp hSo hSb hε
    (W1p.pushThin hSo.measurableSet hε u)
  have hmid := avgW1p_grad_ae hp hSo hSb up
  have hright := avgW1p_grad_ae hp hSo hSb u
  filter_upwards [hleft, hmid, hrep, hright] with x hl hm hrh hright
  calc
    BenBelgacemBennequin.avgGrad ε (W1p.pushThin hSo.measurableSet hε u) x =
        (avgW1p hp hSo hSb up).grad x := hl.symm
    _ = Sec3.avgGrad up.grad x := hm
    _ = Sec3.avgGrad u.grad x := hrh
    _ = (avgW1p hp hSo hSb u).grad x := hright.symm

lemma avgWeakTendsto_pushThin_of_avgW1pWeak {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (u : ∀ n, W1p 3 3 (ENNReal.ofReal p) (thin S))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hweak : BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S
      (fun n => avgW1p hp hSo hSb (u n)) ψ) :
    BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε
      (fun n => W1p.pushThin hSo.measurableSet (hε n) (u n)) ψ := by
  rcases hweak with ⟨hfun, hgrad⟩
  constructor
  · intro q ℓ hconj hℓ
    have hInt (n : ℕ) :
        ∫ x in S, ℓ x (BenBelgacemBennequin.avgFun (ε n)
          (W1p.pushThin hSo.measurableSet (hε n) (u n)) x) =
        ∫ x in S, ℓ x ((avgW1p hp hSo hSb (u n)).toFun x) := by
      apply integral_congr_ae
      have ha := avgFun_pushThin_eq_avg_ae hSo.measurableSet (hε n) (u n)
      have hb := avgW1p_toFun_ae hp hSo hSb (u n)
      filter_upwards [ha.trans hb.symm] with x hx
      rw [hx]
    have hseq :
        (fun n => ∫ x in S, ℓ x (BenBelgacemBennequin.avgFun (ε n)
          (W1p.pushThin hSo.measurableSet (hε n) (u n)) x)) =
        fun n => ∫ x in S, ℓ x ((avgW1p hp hSo hSb (u n)).toFun x) := by
      funext n
      exact hInt n
    rw [hseq]
    exact hfun q ℓ hconj hℓ
  · intro q ℓ hconj hℓ
    have hInt (n : ℕ) :
        ∫ x in S, ℓ x (BenBelgacemBennequin.avgGrad (ε n)
          (W1p.pushThin hSo.measurableSet (hε n) (u n)) x) =
        ∫ x in S, ℓ x ((avgW1p hp hSo hSb (u n)).grad x) := by
      apply integral_congr_ae
      filter_upwards [avgGrad_pushThin_eq_avgW1p_grad_ae hp hSo hSb (hε n) (u n)]
        with x hx
      rw [hx]
    have hseq :
        (fun n => ∫ x in S, ℓ x (BenBelgacemBennequin.avgGrad (ε n)
          (W1p.pushThin hSo.measurableSet (hε n) (u n)) x)) =
        fun n => ∫ x in S, ℓ x ((avgW1p hp hSo hSb (u n)).grad x) := by
      funext n
      exact hInt n
    rw [hseq]
    exact hgrad q ℓ hconj hℓ

lemma edist_avgW1p_zero_of_average_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 ≤ p) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (havg : ∀ᵐ x ∂(volume.restrict S), avg u.toFun x = ψ.toFun x) :
    edist (avgW1p hp hSo hSb u) ψ = 0 :=
  (edist_avgW1p_eq_zero_iff hp hSo hSb u ψ).2 havg

/-- The function component of physical average convergence transfers to the
fixed-layer Sobolev averages through the pullback. -/
lemma avgW1p_pullbackThin_weakFun {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 ≤ p) {q : ℝ≥0∞}
    (hconj : (ENNReal.ofReal p)⁻¹ + q⁻¹ = 1) {S : Set (Sp 2)}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) :
    Weak.WeakLpTendsto q S
      (fun n => (avgW1p hp hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).toFun) ψ.toFun := by
  intro ζ hζ
  let proj : Fin 3 → Tgt 3 →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  let dotCLM : Tgt 3 →L[ℝ] Tgt 3 →L[ℝ] ℝ :=
    ∑ i : Fin 3, (proj i).smulRight (proj i)
  have hdot (a b : Tgt 3) : dotCLM a b = b ⬝ᵥ a := by
    simp [dotCLM, proj, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, dotProduct, mul_comm]
  let ℓ : Sp 2 → Tgt 3 →L[ℝ] ℝ := fun x => dotCLM (ζ x)
  have hℓ : MemLp ℓ q (volume.restrict S) := dotCLM.comp_memLp' hζ
  have hweak := hAvg.1 q ℓ hconj hℓ
  have hInt (n : ℕ) :
      ∫ x in S, (avgW1p hp hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).toFun x ⬝ᵥ ζ x =
      ∫ x in S, ℓ x (BenBelgacemBennequin.avgFun (ε n) (φ n) x) := by
    apply integral_congr_ae
    filter_upwards [avgW1p_pullbackThin_toFun_ae hp hSo hSb (hε n) (φ n)]
      with x hx
    rw [hx]
    exact (hdot (ζ x) _).symm
  have hseq : (fun n => ∫ x in S, (avgW1p hp hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).toFun x ⬝ᵥ ζ x) =
      fun n => ∫ x in S, ℓ x (BenBelgacemBennequin.avgFun (ε n) (φ n) x) := by
    funext n
    exact hInt n
  have htarget : ∫ x in S, ψ.toFun x ⬝ᵥ ζ x =
      ∫ x in S, ℓ x (ψ.toFun x) := by
    apply integral_congr_ae
    filter_upwards with x
    exact (hdot (ζ x) (ψ.toFun x)).symm
  rw [hseq, htarget]
  exact hweak

/-- The gradient component of the averaged pulled-back states inherits the
colleague's weak convergence directly from the horizontal-gradient identity. -/
lemma avgW1p_pullbackThin_weakGrad {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 ≤ p) {S : Set (Sp 2)} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) :
    BenBelgacemBennequin.WeakLpTendsto (ENNReal.ofReal p) S
      (fun n => (avgW1p hp hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).grad) ψ.grad := by
  intro q ℓ hconj hℓ
  have hweak := hAvg.2 q ℓ hconj hℓ
  have hInt (n : ℕ) :
      ∫ x in S, ℓ x ((avgW1p hp hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).grad x) =
      ∫ x in S, ℓ x (BenBelgacemBennequin.avgGrad (ε n) (φ n) x) := by
    apply integral_congr_ae
    filter_upwards [avgW1p_pullbackThin_grad_ae hp hSo hSb (hε n) (φ n)] with x hx
    rw [hx]
  have hseq : (fun n => ∫ x in S, ℓ x ((avgW1p
      hp hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).grad x)) =
      fun n => ∫ x in S, ℓ x (BenBelgacemBennequin.avgGrad (ε n) (φ n) x) := by
    funext n
    exact hInt n
  rw [hseq]
  exact hweak

/-- The function component also transfers in the continuous-dual formulation
used by the article's `WeakLpTendsto`. -/
lemma avgW1p_pullbackThin_weakFunDual {p : ℝ} {S : Set (Sp 2)}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ)
    (hp : 1 ≤ p) (hSo : IsOpen S) (hSb : Bornology.IsBounded S) :
    BenBelgacemBennequin.WeakLpTendsto (ENNReal.ofReal p) S
      (fun n => (avgW1p hp hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).toFun) ψ.toFun := by
  intro q ℓ hconj hℓ
  have hweak := hAvg.1 q ℓ hconj hℓ
  have hInt (n : ℕ) :
      ∫ x in S, ℓ x ((avgW1p hp hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).toFun x) =
      ∫ x in S, ℓ x (BenBelgacemBennequin.avgFun (ε n) (φ n) x) := by
    apply integral_congr_ae
    filter_upwards [avgW1p_pullbackThin_toFun_ae hp hSo hSb (hε n) (φ n)] with x hx
    rw [hx]
  have hseq : (fun n => ∫ x in S, ℓ x ((avgW1p hp hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).toFun x)) =
      fun n => ∫ x in S, ℓ x (BenBelgacemBennequin.avgFun (ε n) (φ n) x) := by
    funext n
    exact hInt n
  rw [hseq]
  exact hweak

/-- Both components of the fixed-layer Sobolev averages converge weakly when
the physical averages do. -/
lemma avgW1p_pullbackThin_weakW1p {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 ≤ p) {S : Set (Sp 2)} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) :
    BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S
      (fun n => avgW1p hp hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))) ψ := by
  exact ⟨avgW1p_pullbackThin_weakFunDual hε φ ψ hAvg hp hSo hSb,
    avgW1p_pullbackThin_weakGrad hp hε φ ψ hAvg hSo hSb⟩

/-- Rellich upgrades the weak convergence of the averaged functions to strong
`Lᵖ` convergence once their averaged gradients are uniformly bounded. -/
lemma avgW1p_pullbackThin_strong_of_grad_bound {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {q : ℝ≥0∞} [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ)
    {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hB : ∀ n, eLpNorm (avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).grad
      (ENNReal.ofReal p) (volume.restrict S) ≤ B) :
    Tendsto (fun n => avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))) atTop (𝓝 ψ) := by
  have hp_le : 1 ≤ p := le_of_lt hp
  have hconj : (ENNReal.ofReal p)⁻¹ + q⁻¹ = 1 := by
    exact ENNReal.HolderConjugate.inv_add_inv_eq_one (ENNReal.ofReal p) q
  apply Weak.tendsto_of_weakLp_of_grad_bdd (p := p) (q := q) (by linarith)
    hSo hSb hSL ?_ hBt hB
  exact avgW1p_pullbackThin_weakFun hp_le hconj hε φ ψ hAvg hSo hSb

/-- For thickness at most one, the coercivity constant of the scaled integrand
can be chosen independently of the thickness parameter. -/
lemma isCoerciveP_scaleGrad_of_le_one {p C : ℝ} (hp0 : 0 < p)
    (hC : 0 < C) {W : M33 → ℝ≥0∞}
    (hCW : ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ W F) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ G, ENNReal.ofReal (C / (2 : ℝ) ^ p * ‖G‖ ^ p) ≤ W (scaleGrad ε G) := by
  intro G
  apply le_trans ?_ (hCW (scaleGrad ε G))
  apply ENNReal.ofReal_le_ofReal
  have hdiag : ‖Sec3.diagScale ε⁻¹‖ ≤ 2 := by
    calc
      ‖Sec3.diagScale ε⁻¹‖ ≤ 1 + |(ε⁻¹)⁻¹| := Sec3.norm_diagScale_le _
      _ = 1 + ε := by rw [inv_inv, abs_of_pos hε]
      _ ≤ 2 := by linarith
  have hG : ‖G‖ ≤ ‖scaleGrad ε G‖ * 2 := by
    have hGid : G = (scaleGrad ε G).comp (Sec3.diagScale ε⁻¹) := by
      conv_lhs => rw [← Sec3.scaleGrad_scaleGrad_inv hε.ne' G]
      rfl
    calc
      ‖G‖ = ‖(scaleGrad ε G).comp (Sec3.diagScale ε⁻¹)‖ := congrArg norm hGid
      _ ≤ ‖scaleGrad ε G‖ * ‖Sec3.diagScale ε⁻¹‖ :=
        (scaleGrad ε G).opNorm_comp_le _
      _ ≤ ‖scaleGrad ε G‖ * 2 := by gcongr
  have hpow : ‖G‖ ^ p ≤ ‖scaleGrad ε G‖ ^ p * (2 : ℝ) ^ p := by
    calc
      ‖G‖ ^ p ≤ (‖scaleGrad ε G‖ * 2) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hG hp0.le
      _ = ‖scaleGrad ε G‖ ^ p * (2 : ℝ) ^ p := by
        rw [Real.mul_rpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    C / (2 : ℝ) ^ p * ‖G‖ ^ p ≤
        C / (2 : ℝ) ^ p * (‖scaleGrad ε G‖ ^ p * (2 : ℝ) ^ p) := by gcongr
    _ = C * ‖scaleGrad ε G‖ ^ p := by
      have h2 : (2 : ℝ) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) p)
      field_simp

/-- Coercive integral bounds imply the standard `Lᵖ` estimate for the weak
gradient, with the coercivity constant kept explicit. -/
lemma eLpNorm_grad_le_of_JInt_explicit {p : ℝ} (hp0 : 0 < p)
    {f : M33 → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ f F)
    {S : Set (Sp 3)} (u : W1p 3 3 (ENNReal.ofReal p) S) {E : ℝ≥0∞}
    (hE : Weak.JInt f u ≤ E) :
    eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict S) ≤
      (E / ENNReal.ofReal C) ^ (1 / p) := by
  have h1 : ENNReal.ofReal C * ∫⁻ x in S, ‖u.grad x‖ₑ ^ p ≤ E := by
    change ∫⁻ x in S, f (u.grad x) ≤ E at hE
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono fun x => ?_) hE
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) hp0.le, ← ENNReal.ofReal_mul hC.le]
    exact hcoer (u.grad x)
  have h2 : ∫⁻ x in S, ‖u.grad x‖ₑ ^ p ≤ E / ENNReal.ofReal C := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hC))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  gcongr

/-- Coercivity bounds the gradients of Sobolev averages of pulled-back thin
states, uniformly for `0 < ε ≤ 1`. -/
lemma avgW1p_pullbackThin_grad_le_of_energy3 {p : ℝ} (hp : 1 ≤ p)
    {W : M33 → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hCW : ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ W F) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) {B : ℝ≥0∞}
    (hE : energy3 W ε u ≤ B) :
    eLpNorm (avgW1p hp hSo hSb u).grad (ENNReal.ofReal p)
      (volume.restrict S) ≤
        (B / ENNReal.ofReal (C / (2 : ℝ) ^ p)) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  let C₀ : ℝ := C / (2 : ℝ) ^ p
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hpoint : ∀ G, ENNReal.ofReal (C₀ * ‖G‖ ^ p) ≤ W (scaleGrad ε G) := by
    simpa [C₀, div_eq_mul_inv] using
      isCoerciveP_scaleGrad_of_le_one hp0 hC hCW hε hε1
  have hJ : Weak.JInt (fun G : M33 => W (scaleGrad ε G)) u = energy3 W ε u := rfl
  calc
    eLpNorm (avgW1p hp hSo hSb u).grad (ENNReal.ofReal p) (volume.restrict S) ≤
        eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict (thin S)) :=
      eLpNorm_grad_avgW1p_le hp hSo hSb u
    _ ≤ (B / ENNReal.ofReal C₀) ^ (1 / p) := by
      apply eLpNorm_grad_le_of_JInt_explicit hp0 hC₀ hpoint u
      simpa [hJ] using hE

/-- Uniform energy bounds provide the gradient bound needed by Rellich, so
weak convergence of the averaged physical states upgrades to strong `Lᵖ`
convergence after pullback. -/
lemma avgW1p_pullbackThin_strong_of_energy_bound {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hcoer : Sec3.IsCoercive3 p W) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε1 : ∀ n, ε n ≤ 1)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ)
    {B : ℝ≥0∞} (hBtop : B ≠ ∞)
    (hE : ∀ n, energy3 W (ε n)
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n)) ≤ B) :
    Tendsto (fun n => avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))) atTop (𝓝 ψ) := by
  obtain ⟨C, hC, hCW⟩ := hcoer
  let C₀ : ℝ := C / (2 : ℝ) ^ p
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let B₀ : ℝ≥0∞ := (B / ENNReal.ofReal C₀) ^ (1 / p)
  have hB₀top : B₀ ≠ ∞ := by
    dsimp [B₀]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.div_ne_top hBtop (by simpa using hC₀))
  have hGrad : ∀ n, eLpNorm (avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).grad
      (ENNReal.ofReal p) (volume.restrict S) ≤ B₀ := by
    intro n
    have hest := avgW1p_pullbackThin_grad_le_of_energy3
      hp.le hC hCW hSo hSb (hε n) (hε1 n)
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n)) (hE n)
    simpa [B₀] using hest
  exact avgW1p_pullbackThin_strong_of_grad_bound (q := q) hp hSo hSb hSL hε φ ψ hAvg
    hB₀top hGrad

/-- The volume of the physical layer factors into its planar area and the
thickness `ε`. -/
lemma volume_thinDomain {S : Set (Sp 2)} (hS : MeasurableSet S) {ε : ℝ}
    (hε : 0 < ε) :
    volume (BenBelgacemBennequin.thinDomain S ε) =
      ENNReal.ofReal ε * volume S := by
  rw [thinDomain_eq_split_preimage,
    measurePreserving_splitE.measure_preimage
      (measurableSet_Ioo.prod hS).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, volume_scaled_thickness_interval]

/-- Scaling the unit vertical interval by `ε` pushes Lebesgue measure forward
to `ε⁻¹` times Lebesgue measure on the physical interval. -/
lemma map_volume_restrict_unitInterval {ε : ℝ} (hε : 0 < ε) :
    Measure.map (fun t : ℝ => t * ε)
        (volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) =
      ENNReal.ofReal ε⁻¹ • volume.restrict (Set.Ioo (-ε / 2) (ε / 2)) := by
  let f : ℝ → ℝ := fun t => t * ε
  have hf : Measurable f := measurable_id.mul_const ε
  have hpre : f ⁻¹' Set.Ioo (-ε / 2) (ε / 2) = Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ht <;> constructor <;> nlinarith [hε]
  calc
    Measure.map f (volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) =
        (volume.map f).restrict (Set.Ioo (-ε / 2) (ε / 2)) := by
      rw [← hpre, Measure.restrict_map hf measurableSet_Ioo]
    _ = ENNReal.ofReal ε⁻¹ • volume.restrict (Set.Ioo (-ε / 2) (ε / 2)) := by
      rw [Real.map_volume_mul_right hε.ne', Measure.restrict_smul]
      simp [abs_of_pos (inv_pos.mpr hε)]

/-- Change of variables for a nonnegative measurable integrand on the thin
layer, obtained directly from the Haar-measure scaling of the linear map. -/
lemma setLIntegral_scaleThinCLM {S : Set (Sp 2)} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) {f : Sp 3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in BenBelgacemBennequin.thinDomain S ε, f y =
      ENNReal.ofReal ε * ∫⁻ x in thin S, f (scaleThinCLM ε x) := by
  have hrel : ENNReal.ofReal ε⁻¹ *
      (∫⁻ y in BenBelgacemBennequin.thinDomain S ε, f y) =
      ∫⁻ x in thin S, f (scaleThinCLM ε x) := by
    calc
      _ = ∫⁻ y, f y ∂
          (ENNReal.ofReal ε⁻¹ • volume.restrict
            (BenBelgacemBennequin.thinDomain S ε)) := by
        rw [lintegral_smul_measure]
        rfl
      _ = ∫⁻ y, f y ∂
          Measure.map (scaleThinCLM ε) (volume.restrict (thin S)) := by
        rw [← map_scaleThinCLM_volume_restrict hS hε]
      _ = ∫⁻ x, f (scaleThinCLM ε x) ∂ volume.restrict (thin S) :=
        lintegral_map hf (scaleThinCLM ε).continuous.measurable
  have hmul : ENNReal.ofReal ε * ENNReal.ofReal ε⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hε.le]
    simp [hε.ne']
  calc
    _ = (ENNReal.ofReal ε * ENNReal.ofReal ε⁻¹) *
        (∫⁻ y in BenBelgacemBennequin.thinDomain S ε, f y) := by rw [hmul, one_mul]
    _ = ENNReal.ofReal ε *
        (ENNReal.ofReal ε⁻¹ *
          ∫⁻ y in BenBelgacemBennequin.thinDomain S ε, f y) := by rw [mul_assoc]
    _ = ENNReal.ofReal ε * ∫⁻ x in thin S, f (scaleThinCLM ε x) := by rw [hrel]

/-- Pulling a physical gradient back by the thickness dilation and then applying
the scaled-gradient operator recovers the original physical gradient. -/
lemma scaleGrad_pullback {ε : ℝ} (hε : ε ≠ 0) (G : M33) :
    scaleGrad ε (G.comp (scaleThinCLM ε)) = G := by
  have hcomp : (scaleThinCLM ε).comp (Sec3.diagScale ε) =
      ContinuousLinearMap.id ℝ (Sp 3) := by
    ext x i
    fin_cases i <;> simp [scaleThinCLM, Sec3.diagScale] <;> field_simp [hε]
  rw [scaleGrad, ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_id]

/-- Energy change of variables for any measurable physical gradient field.  This
is the measure-theoretic identity used to identify `thinEnergy` with `energy3`
after transporting a Sobolev function through the dilation. -/
lemma thinEnergy_pullback_integral {S : Set (Sp 2)} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞} {G : Sp 3 → M33}
    (hWG : Measurable (fun y => W (G y))) :
    ENNReal.ofReal ε⁻¹ *
        (∫⁻ y in BenBelgacemBennequin.thinDomain S ε, W (G y)) =
      ∫⁻ x in thin S,
        W (scaleGrad ε ((G (scaleThinCLM ε x)).comp (scaleThinCLM ε))) := by
  rw [setLIntegral_scaleThinCLM hS hε hWG]
  have hfac : ENNReal.ofReal ε⁻¹ * ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
    simp [hε.ne']
  calc
    _ = ENNReal.ofReal ε⁻¹ *
        (ENNReal.ofReal ε * ∫⁻ x in thin S, W (G (scaleThinCLM ε x))) := rfl
    _ = ∫⁻ x in thin S, W (G (scaleThinCLM ε x)) := by rw [← mul_assoc, hfac, one_mul]
    _ = ∫⁻ x in thin S,
        W (scaleGrad ε ((G (scaleThinCLM ε x)).comp (scaleThinCLM ε))) := by
      apply setLIntegral_congr_fun (measurableSet_thin hS)
      intro x hx
      exact (congrArg W (scaleGrad_pullback hε.ne' (G (scaleThinCLM ε x)))).symm

/-- The physical thin energy equals the fixed-layer energy whenever the
rescaled Sobolev gradient is the pullback gradient (the chain-rule obligation
is isolated in `hgrad`). -/
lemma thinEnergy_eq_energy3_of_grad {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞}
    {φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)}
    {u : W1p 3 3 P (thin S)}
    (hWG : Measurable (fun y => W (φ.grad y)))
    (hgrad : ∀ᵐ x ∂(volume.restrict (thin S)),
      u.grad x = (φ.grad (scaleThinCLM ε x)).comp (scaleThinCLM ε)) :
    BenBelgacemBennequin.thinEnergy W ε φ = energy3 W ε u := by
  unfold BenBelgacemBennequin.thinEnergy energy3
  rw [thinEnergy_pullback_integral hS hε hWG]
  apply lintegral_congr_ae
  filter_upwards [hgrad] with x hx
  rw [hx]

/-- Energy identity for the actual Sobolev pullback, with no extra gradient
identification hypothesis: it follows from `W1p.pullbackThin`'s weak gradient. -/
lemma thinEnergy_eq_energy3_pullback {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞}
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε))
    (hWG : Measurable (fun y => W (φ.grad y))) :
    BenBelgacemBennequin.thinEnergy W ε φ =
      energy3 W ε (W1p.pullbackThin hS hε φ) := by
  apply thinEnergy_eq_energy3_of_grad hS hε hWG
  filter_upwards with x
  rfl

/-- The inverse Sobolev rescaling preserves the energy when the fixed-layer
integrand is evaluated on the scaled gradient. -/
lemma thinEnergy_eq_energy3_pushThin {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞}
    (u : W1p 3 3 P (thin S))
    (hWG : Measurable (fun y => W ((W1p.pushThin hS hε u).grad y))) :
    BenBelgacemBennequin.thinEnergy W ε (W1p.pushThin hS hε u) =
      energy3 W ε u := by
  apply thinEnergy_eq_energy3_of_grad hS hε hWG
  have hcomp : (Sec3.diagScale ε).comp (scaleThinCLM ε) =
      ContinuousLinearMap.id ℝ (Sp 3) := by
    ext y i
    fin_cases i <;>
      simp [Sec3.diagScale, scaleThinCLM] <;>
      field_simp [hε.ne'] <;> ring
  filter_upwards with x
  rw [W1p.pushThin_grad]
  have hp : rescaleThinPoint ε (scaleThinCLM ε x) = x := by
    ext i
    fin_cases i <;>
      simp [rescaleThinPoint, scaleThinCLM, Sec3.diagScale] <;>
      field_simp [hε.ne'] <;> ring
  change u.grad x =
    ((u.grad (rescaleThinPoint ε (scaleThinCLM ε x))).comp (Sec3.diagScale ε)).comp
      (scaleThinCLM ε)
  rw [hp]
  rw [ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_id]

/-- The reduced energy of the Sobolev average is bounded above by the energy
of the original three-dimensional competitor. -/
lemma energyRed_avgW1p_le_energy3 {p : ℝ} (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (W : M33 → ℝ≥0∞) (ε : ℝ)
    (u : W1p 3 3 (ENNReal.ofReal p) (thin S)) :
    energyRed W ε (avgW1p hp hSo hSb u) ≤ energy3 W ε u := by
  unfold energyRed
  refine iInf_le_of_le u (iInf_le_of_le ?_ le_rfl)
  exact (avgW1p_toFun_ae hp hSo hSb u).symm

/-- A strict bound on the reduced energy provides an actual three-dimensional
competitor with the prescribed average and the same strict energy bound. -/
lemma exists_competitor_of_energyRed_lt {P : ℝ≥0∞} {S : Set (Sp 2)}
    {W : M33 → ℝ≥0∞} {ε : ℝ} {ψ : W1p 2 3 P S} {B : ℝ≥0∞}
    (h : energyRed W ε ψ < B) :
    ∃ u : W1p 3 3 P (thin S),
      (∀ᵐ x ∂(volume.restrict S), avg u.toFun x = ψ.toFun x) ∧
        energy3 W ε u < B := by
  change (⨅ u : W1p 3 3 P (thin S), ⨅ _ :
      ∀ᵐ x ∂(volume.restrict S), avg u.toFun x = ψ.toFun x,
        energy3 W ε u) < B at h
  obtain ⟨u, hu⟩ := iInf_lt_iff.1 h
  obtain ⟨havg, henergy⟩ := iInf_lt_iff.1 hu
  exact ⟨u, havg, henergy⟩

lemma exists_physical_competitor_of_energyRed_lt {P : ℝ≥0∞}
    {S : Set (Sp 2)} (hSo : IsOpen S) {W : M33 → ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) {ψ : W1p 2 3 P S} {B : ℝ≥0∞}
    (hWG : ∀ u : W1p 3 3 P (thin S),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet hε u).grad y)))
    (h : energyRed W ε ψ < B) :
    ∃ φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε),
      BenBelgacemBennequin.avgFun ε φ =ᵐ[volume.restrict S] ψ.toFun ∧
        BenBelgacemBennequin.thinEnergy W ε φ < B := by
  obtain ⟨u, huavg, huenergy⟩ := exists_competitor_of_energyRed_lt h
  refine ⟨W1p.pushThin hSo.measurableSet hε u, ?_, ?_⟩
  · exact (avgFun_pushThin_eq_avg_ae hSo.measurableSet hε u).trans huavg
  · rw [thinEnergy_eq_energy3_pushThin hSo.measurableSet hε u (hWG u)]
    exact huenergy

lemma exists_physical_path_of_energyRed_bounds {P : ℝ≥0∞}
    {S : Set (Sp 2)} (hSo : IsOpen S) {W : M33 → ℝ≥0∞}
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (v : ∀ n, W1p 2 3 P S) (B : ℕ → ℝ≥0∞)
    (hWG : ∀ n (u : W1p 3 3 P (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hε n) u).grad y)))
    (hbound : ∀ n, energyRed W (ε n) (v n) < B n) :
    ∃ φ : ∀ n, W1p 3 3 P (BenBelgacemBennequin.thinDomain S (ε n)),
      ∀ n, BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] (v n).toFun ∧
        BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B n := by
  choose φ hφ using fun n =>
    exists_physical_competitor_of_energyRed_lt hSo (hε n) (hWG n) (hbound n)
  exact ⟨φ, hφ⟩

lemma eventually_lt_top_of_limsup_lt_top {a : ℕ → ℝ≥0∞}
    {B : ℝ≥0∞} (hlim : limsup a atTop ≤ B) (hB : B < ⊤) :
    ∀ᶠ n in atTop, a n < ⊤ :=
  eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hB)

/-- Every planar Sobolev state has a constant-through-thickness extension on
the fixed layer whose average is the original state almost everywhere. -/
lemma exists_const_thickness_extension {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) :
    ∃ u : W1p 3 3 (ENNReal.ofReal p) (thin S),
      ∀ᵐ x ∂(volume.restrict S), avg u.toFun x = ψ.toFun x := by
  obtain ⟨w, G, hwm, hGm, hwψ, hGψ, hwLp, hGLp, hweak⟩ :=
    Sec3.exists_extHor hp hSo hSb ψ
  let u : W1p 3 3 (ENNReal.ofReal p) (thin S) :=
    ⟨fun y => w (hor y), fun y => (G (hor y)).comp proj12, hwLp, hGLp, hweak⟩
  refine ⟨u, ?_⟩
  filter_upwards [hwψ] with x hx
  have hconst : ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), w (hor (lift x t)) =
      ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), w x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp [hor_lift]
  change ∫ t in Ioo (-1 / 2 : ℝ) (1 / 2), w (hor (lift x t)) = ψ.toFun x
  rw [hconst, setIntegral_const]
  norm_num [Measure.real]
  exact hx

lemma exists_constant_physical_average_path {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      ∀ n, BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] ψ.toFun := by
  obtain ⟨u, hu⟩ := exists_const_thickness_extension hp hSo hSb ψ
  refine ⟨fun n => W1p.pushThin hSo.measurableSet (hε n) u, ?_⟩
  intro n
  exact (avgFun_pushThin_eq_avg_ae hSo.measurableSet (hε n) u).trans hu

lemma exists_physical_path_of_eventual_energyRed_bounds {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ∀ n, W1p 2 3 (ENNReal.ofReal p) S)
    (B : ℕ → ℝ≥0∞) (N : ℕ)
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hε n) u).grad y)))
    (hbound : ∀ n, N ≤ n → energyRed W (ε n) (v n) < B n) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      (∀ᶠ n in atTop,
        BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] (v n).toFun) ∧
      ∀ n, N ≤ n → BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B n := by
  obtain ⟨u₀, hu₀⟩ := exists_const_thickness_extension hp hSo hSb ψ
  have htail : ∀ n, N ≤ n → ∃ φ : W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.avgFun (ε n) φ =ᵐ[volume.restrict S] (v n).toFun ∧
        BenBelgacemBennequin.thinEnergy W (ε n) φ < B n := by
    intro n hn
    exact exists_physical_competitor_of_energyRed_lt hSo (hε n) (hWG n) (hbound n hn)
  choose φ hφ using htail
  let fallback : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)) :=
    fun n => W1p.pushThin hSo.measurableSet (hε n) u₀
  let out : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)) :=
    fun n => if hn : N ≤ n then φ n hn else fallback n
  refine ⟨out, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    dsimp [out]
    rw [dif_pos hn]
    exact (hφ n hn).1
  · intro n hn
    dsimp [out]
    rw [dif_pos hn]
    exact (hφ n hn).2

/-- A strict limsup bound on the reduced energies yields physical competitors
with the same bound on a tail, while their averages match the prescribed path. -/
lemma exists_physical_path_of_limsup_energyRed_lt {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ∀ n, W1p 2 3 (ENNReal.ofReal p) S)
    (B : ℝ≥0∞)
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hε n) u).grad y)))
    (hlim : limsup (fun n => energyRed W (ε n) (v n)) atTop < B) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      (∀ᶠ n in atTop,
        BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] (v n).toFun) ∧
      ∃ N, ∀ n, N ≤ n → BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B := by
  have htail : ∀ᶠ n in atTop, energyRed W (ε n) (v n) < B :=
    eventually_lt_of_limsup_lt hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htail
  obtain ⟨φ, hφavg, hφenergy⟩ :=
    exists_physical_path_of_eventual_energyRed_bounds hp hSo hSb ε hε ψ v
      (fun _ => B) N hWG (fun n hn => hN n hn)
  exact ⟨φ, hφavg, N, fun n hn => hφenergy n hn⟩

/-- Almost-everywhere identification of both averaged components transfers a
weak Sobolev limit to the physical `AvgWeakTendsto` formulation. -/
lemma avgWeakTendsto_of_ae_components {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {S : Set (Sp 2)} {ε : ℕ → ℝ}
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (hweak : BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S v ψ)
    (hfun : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] (v n).toFun)
    (hgrad : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgGrad (ε n) (φ n) =ᵐ[volume.restrict S] (v n).grad) :
    BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ := by
  constructor
  · intro q ℓ hconj hℓ
    have hseq : (fun n => ∫ x in S, ℓ x
        (BenBelgacemBennequin.avgFun (ε n) (φ n) x)) =ᶠ[atTop]
        (fun n => ∫ x in S, ℓ x ((v n).toFun x)) := by
      filter_upwards [hfun] with n hn
      apply integral_congr_ae
      filter_upwards [hn] with x hx
      exact congrArg (ℓ x) hx
    exact (hweak.1 q ℓ hconj hℓ).congr' hseq.symm
  · intro q ℓ hconj hℓ
    have hseq : (fun n => ∫ x in S, ℓ x
        (BenBelgacemBennequin.avgGrad (ε n) (φ n) x)) =ᶠ[atTop]
        (fun n => ∫ x in S, ℓ x ((v n).grad x)) := by
      filter_upwards [hgrad] with n hn
      apply integral_congr_ae
      filter_upwards [hn] with x hx
      exact congrArg (ℓ x) hx
    exact (hweak.2 q ℓ hconj hℓ).congr' hseq.symm

/-- On an open set, the weak gradient of a `W1p` representative is determined
almost everywhere by its function representative. -/
lemma W1p.grad_ae_eq_of_toFun_ae_eq {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 ≤ p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u v : W1p 2 3 (ENNReal.ofReal p) S)
    (hfun : u.toFun =ᵐ[volume.restrict S] v.toFun) :
    u.grad =ᵐ[volume.restrict S] v.grad := by
  let f : Sp 2 → Tgt 3 := fun x => u.toFun x - v.toFun x
  let g : Sp 2 → Mat 3 2 := fun x => u.grad x - v.grad x
  have hf0 : f =ᵐ[volume.restrict S] 0 := by
    filter_upwards [hfun] with x hx
    simp [f, hx]
  have hneg : HasWeakGrad S (fun x => -v.toFun x) (fun x => -v.grad x) := by
    intro η hη hcs hsub z
    calc
      (∫ y, fderiv ℝ η y z • -v.toFun y) =
          -(∫ y, fderiv ℝ η y z • v.toFun y) := by
            rw [show (fun y => fderiv ℝ η y z • -v.toFun y) =
                fun y => -(fderiv ℝ η y z • v.toFun y) by funext; simp,
              integral_neg]
      _ = -(-(∫ y, η y • v.grad y z)) := by rw [v.weak η hη hcs hsub z]
      _ = -(∫ y, η y • -v.grad y z) := by
        congr 1
        rw [show (fun y => η y • -v.grad y z) = fun y => -(η y • v.grad y z) by
          funext; simp, integral_neg]
  have hweak : HasWeakGrad S f g := by
    have hadd := HasWeakGrad.add hSo hSb u.memLp u.memLp_grad
      (MemLp.neg v.memLp) (MemLp.neg v.memLp_grad) u.weak hneg
    change HasWeakGrad S (u.toFun + (fun x => -v.toFun x))
      (u.grad + (fun x => -v.grad x))
    exact hadd
  have hg : MemLp g (ENNReal.ofReal p) (volume.restrict S) := by
    exact u.memLp_grad.sub v.memLp_grad
  have hcomponent : ∀ j : Fin 2, ∀ᵐ y ∂volume, y ∈ S →
      g y (Pi.single j (1 : ℝ)) = 0 := by
    intro j
    let z : Sp 2 := Pi.single j (1 : ℝ)
    let q : Sp 2 → Tgt 3 := fun y => S.indicator (fun x => g x z) y
    have hqLp : MemLp q (ENNReal.ofReal p) volume := by
      apply BenBelgacemBennequin.Soboxmeasures.memLp_indicator_of_restrict hSo.measurableSet
      exact hg.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt 3) z)
    have hqLoc := hqLp.locallyIntegrable (by
      have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
      exact hp1)
    have hqzero : ∀ᵐ y ∂volume, y ∈ S → q y = 0 := by
      apply hSo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hqLoc.locallyIntegrableOn S)
      intro η hη hcs hsub
      have hleft : (fun y => fderiv ℝ η y z • f y) =ᵐ[volume] 0 := by
        have hf0' : ∀ᵐ y ∂volume, y ∈ S → f y = 0 :=
          (ae_restrict_iff' hSo.measurableSet).1 hf0
        filter_upwards [hf0'] with y hy
        by_cases hys : y ∈ S
        · rw [hy hys]
          simp
        · have hder : fderiv ℝ η y z = 0 := by
            by_contra h
            have hder' : fderiv ℝ η y ≠ 0 := by
              intro hz
              apply h
              rw [hz]
              simp
            exact hys (hsub (support_fderiv_subset ℝ
              (by simpa [Function.mem_support] using hder')))
          rw [hder]
          simp
      have hzero : (∫ y, fderiv ℝ η y z • f y) = 0 := by
        simpa using integral_congr_ae hleft
      have htest' := hweak η hη hcs hsub z
      rw [hzero] at htest'
      have htest : ∫ y, η y • q y = 0 := by
        have hqEq : (fun y => η y • q y) =ᵐ[volume]
            fun y => η y • g y z := by
          filter_upwards with y
          by_cases hys : y ∈ S
          · simp [q, hys]
          · have hηy : η y = 0 := image_eq_zero_of_notMem_tsupport
              (fun hts => hys (hsub hts))
            simp [q, hys, hηy]
        have hI : (∫ y, η y • q y) = ∫ y, η y • g y z := integral_congr_ae hqEq
        rw [hI]
        have hzero' : (∫ y, η y • g y z) = 0 := neg_eq_zero.mp htest'.symm
        exact hzero'
      exact htest
    filter_upwards [hqzero] with y hy hys
    simpa [q, hys] using hy hys
  have hcomponents : ∀ᵐ y ∂volume, ∀ j : Fin 2, y ∈ S →
      g y (Pi.single j (1 : ℝ)) = 0 := ae_all_iff.2 hcomponent
  apply (ae_restrict_iff' hSo.measurableSet).2
  filter_upwards [hcomponents] with y hy hys
  have hz : g y = 0 := by
    apply (matCoordEquiv 3 2).injective
    funext ij
    rcases ij with ⟨i, j⟩
    rw [matCoordEquiv_apply]
    have hvec := hy j hys
    simpa using congrFun hvec i
  change u.grad y - v.grad y = 0 at hz
  exact sub_eq_zero.mp hz

lemma W1p.pushThin_pullbackThin_grad {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    (W1p.pushThin hS hε (W1p.pullbackThin hS hε φ)).grad = φ.grad := by
  funext y
  rw [W1p.pushThin_grad, W1p.pullbackThin_grad]
  change ((φ.grad (scaleThinCLM ε (rescaleThinPoint ε y))).comp
      (scaleThinCLM ε)).comp (Sec3.diagScale ε) = φ.grad y
  rw [scaleThinCLM_rescaleThinPoint hε]
  have hcomp : (scaleThinCLM ε).comp (Sec3.diagScale ε) =
      ContinuousLinearMap.id ℝ (Sp 3) := by
    ext z i
    fin_cases i <;> simp [scaleThinCLM, Sec3.diagScale] <;>
      field_simp [hε.ne'] <;> ring
  change ((φ.grad y).comp (scaleThinCLM ε)).comp (Sec3.diagScale ε) = φ.grad y
  rw [ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_id]

lemma measurable_W_grad_of_pushThin_pullbackThin {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞}
    (hWG : ∀ u : W1p 3 3 P (thin S),
      Measurable (fun y => W ((W1p.pushThin hS hε u).grad y)))
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    Measurable (fun y => W (φ.grad y)) := by
  have hm := hWG (W1p.pullbackThin hS hε φ)
  simpa only [W1p.pushThin_pullbackThin_grad] using hm

/-- The constant-through-thickness extension gives a physical recovery for
the infinite-energy case: its averages are the target state for every layer. -/
lemma exists_constant_AvgWeakTendsto {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ := by
  obtain ⟨u, hu⟩ := exists_const_thickness_extension hp hSo hSb ψ
  let a := avgW1p hp hSo hSb u
  have haFun : a.toFun =ᵐ[volume.restrict S] ψ.toFun :=
    (avgW1p_toFun_ae hp hSo hSb u).trans hu
  have haGrad : a.grad =ᵐ[volume.restrict S] ψ.grad :=
    W1p.grad_ae_eq_of_toFun_ae_eq hp hSo hSb a ψ haFun
  have hweak : BenBelgacemBennequin.WeakW1pTendsto
      (ENNReal.ofReal p) S (fun _ : ℕ => a) ψ := by
    constructor
    · intro q ℓ hconj hℓ
      have hseq : (fun _ : ℕ => ∫ x in S, ℓ x (a.toFun x)) =
          fun _ => ∫ x in S, ℓ x (ψ.toFun x) := by
        funext n
        apply integral_congr_ae
        filter_upwards [haFun] with x hx
        exact congrArg (ℓ x) hx
      rw [hseq]
      exact tendsto_const_nhds
    · intro q ℓ hconj hℓ
      have hseq : (fun _ : ℕ => ∫ x in S, ℓ x (a.grad x)) =
          fun _ => ∫ x in S, ℓ x (ψ.grad x) := by
        funext n
        apply integral_congr_ae
        filter_upwards [haGrad] with x hx
        exact congrArg (ℓ x) hx
      rw [hseq]
      exact tendsto_const_nhds
  refine ⟨fun n => W1p.pushThin hSo.measurableSet (hε n) u, ?_⟩
  simpa using avgWeakTendsto_pushThin_of_avgW1pWeak hp hSo hSb hε
    (fun _ : ℕ => u) ψ hweak

/-- A strict bound on reduced energy controls the planar weak gradient,
uniformly for `0 < ε ≤ 1`: choose a three-dimensional competitor, apply
coercivity to its scaled gradient, and identify the gradient of its average. -/
lemma eLpNorm_grad_le_of_energyRed_lt {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    {C : ℝ} (hC : 0 < C) (hCW : ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ W F)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {v : W1p 2 3 (ENNReal.ofReal p) S} {B : ℝ≥0∞}
    (hRed : energyRed W ε v < B) :
    eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict S) ≤
      (B / ENNReal.ofReal (C / (2 : ℝ) ^ p)) ^ (1 / p) := by
  obtain ⟨u, huavg, huenergy⟩ := exists_competitor_of_energyRed_lt hRed
  let a := avgW1p hp hSo hSb u
  have haFun : a.toFun =ᵐ[volume.restrict S] v.toFun :=
    (avgW1p_toFun_ae hp hSo hSb u).trans huavg
  have haGrad : a.grad =ᵐ[volume.restrict S] v.grad :=
    W1p.grad_ae_eq_of_toFun_ae_eq hp hSo hSb a v haFun
  have hagrad := avgW1p_pullbackThin_grad_le_of_energy3 hp hC hCW hSo hSb
    hε hε1 u huenergy.le
  calc
    eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict S) =
        eLpNorm a.grad (ENNReal.ofReal p) (volume.restrict S) :=
      eLpNorm_congr_ae haGrad.symm
    _ ≤ (B / ENNReal.ofReal (C / (2 : ℝ) ^ p)) ^ (1 / p) := hagrad

/-- A sampled Γ-limsup recovery path with bounded reduced energies converges
weakly in planar `W¹ᵖ`: the Γ topology supplies strong `Lᵖ`, and the previous
coercivity estimate supplies the uniform gradient bound. -/
lemma weakW1pTendsto_of_strong_reduced_recovery {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hCW : ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ W F)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hεle : ∀ n, ε n ≤ 1)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (v : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (hstrong : Tendsto v atTop (𝓝 ψ)) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hRed : ∀ n, energyRed W (ε n) (v n) < B) :
    BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S v ψ := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hconv : Tendsto (fun n => eLpNorm ((v n).toFun - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
    have ht := tendsto_iff_edist_tendsto_0.1 hstrong
    simpa [W1p.edist_def] using ht
  let B₀ : ℝ≥0∞ := (B / ENNReal.ofReal (C / (2 : ℝ) ^ p)) ^ (1 / p)
  have hB₀ : B₀ ≠ ∞ := by
    dsimp [B₀]
    have hden : 0 < ENNReal.ofReal (C / (2 : ℝ) ^ p) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact ENNReal.div_ne_top hB hden.ne'
  have hgrad : ∀ n, eLpNorm (v n).grad (ENNReal.ofReal p) (volume.restrict S) ≤ B₀ := by
    intro n
    exact eLpNorm_grad_le_of_energyRed_lt (le_of_lt hp) hSo hSb hC hCW
      (hεpos n) (hεle n) (hRed n)
  have hinter := Weak.W1pWeakTendsto.of_strong_grad_bound hq hp0 hSo hSb hconv hB₀ hgrad
  exact Weak.citedW1pWeakTendsto_of_internal hinter

/-- A weakly convergent reduced path with a strict reduced-energy limsup bound
has physical representatives with the same average limit and energy bound. -/
lemma exists_physical_weak_recovery_of_limsup_energyRed_lt {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (B : ℝ≥0∞)
    (hweak : BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S v ψ)
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hε n) u).grad y)))
    (hlim : limsup (fun n => energyRed W (ε n) (v n)) atTop < B) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      ∃ N, ∀ n, N ≤ n → BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B := by
  have htailRed : ∀ᶠ n in atTop, energyRed W (ε n) (v n) < B :=
    eventually_lt_of_limsup_lt hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htailRed
  obtain ⟨u₀, hu₀⟩ := exists_const_thickness_extension hp hSo hSb ψ
  have htail : ∀ n, N ≤ n → ∃ u : W1p 3 3 (ENNReal.ofReal p) (thin S),
      (∀ᵐ x ∂(volume.restrict S), avg u.toFun x = (v n).toFun x) ∧
        energy3 W (ε n) u < B := by
    intro n hn
    exact exists_competitor_of_energyRed_lt (hN n hn)
  choose u hu using htail
  let uout : ∀ n, W1p 3 3 (ENNReal.ofReal p) (thin S) :=
    fun n => if hn : N ≤ n then u n hn else u₀
  let physical : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)) :=
    fun n => W1p.pushThin hSo.measurableSet (hε n) (uout n)
  have hfun : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgFun (ε n) (physical n) =ᵐ[
        volume.restrict S] (v n).toFun := by
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp [physical, uout]
    rw [dif_pos hn]
    exact (avgFun_pushThin_eq_avg_ae hSo.measurableSet (hε n) (u n hn)).trans (hu n hn).1
  have hgrad : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgGrad (ε n) (physical n) =ᵐ[
        volume.restrict S] (v n).grad := by
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp [physical, uout]
    rw [dif_pos hn]
    let a := avgW1p hp hSo hSb (u n hn)
    have haFun : a.toFun =ᵐ[volume.restrict S] (v n).toFun := by
      exact (avgW1p_toFun_ae hp hSo hSb (u n hn)).trans (hu n hn).1
    have haGrad : a.grad =ᵐ[volume.restrict S] (v n).grad :=
      W1p.grad_ae_eq_of_toFun_ae_eq hp hSo hSb a (v n) haFun
    exact (avgGrad_pushThin_eq_avgW1p_grad_ae hp hSo hSb (hε n) (u n hn)).trans haGrad
  exact ⟨physical, avgWeakTendsto_of_ae_components physical ψ v hweak hfun hgrad,
    N, fun n hn => by
      dsimp [physical, uout]
      rw [dif_pos hn]
      rw [thinEnergy_eq_energy3_pushThin hSo.measurableSet (hε n) (u n hn)
        (hWG n (u n hn))]
      exact (hu n hn).2⟩

/-- The scaled gradient of a smooth pullback by the vertical dilation is the
original gradient evaluated at the dilated point. -/
lemma scaleGrad_chain_rule {ε : ℝ} (hε : ε ≠ 0) {f : Sp 3 → Tgt 3}
    (y : Sp 3) (hf : DifferentiableAt ℝ f (scaleThinCLM ε y)) :
    scaleGrad ε (fderiv ℝ (fun x => f (scaleThinCLM ε x)) y) =
      fderiv ℝ f (scaleThinCLM ε y) := by
  change scaleGrad ε (fderiv ℝ (f ∘ scaleThinCLM ε) y) = _
  have hL : fderiv ℝ (fun x : Sp 3 => scaleThinCLM ε x) y = scaleThinCLM ε :=
    (scaleThinCLM ε).hasFDerivAt.fderiv
  have hcomp : (scaleThinCLM ε).comp (Sec3.diagScale ε) =
      ContinuousLinearMap.id ℝ (Sp 3) := by
    ext x i
    fin_cases i <;> simp [scaleThinCLM, Sec3.diagScale, hε]
  have hcompDeriv := hf.hasFDerivAt.comp y (scaleThinCLM ε).hasFDerivAt
  rw [hcompDeriv.fderiv]
  rw [scaleGrad]
  rw [ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_id]

/-- The ordinary derivative of a pullback by the thickness dilation is the
composition of the physical derivative with the dilation map. -/
lemma pullback_fderiv_eq_comp {ε : ℝ} {f : Sp 3 → Tgt 3} (y : Sp 3)
    (hf : DifferentiableAt ℝ f (scaleThinCLM ε y)) :
    fderiv ℝ (fun x => f (scaleThinCLM ε x)) y =
      (fderiv ℝ f (scaleThinCLM ε y)).comp (scaleThinCLM ε) := by
  exact (hf.hasFDerivAt.comp y (scaleThinCLM ε).hasFDerivAt).fderiv

/-- The lower limit over positive thicknesses is bounded by the lower limit
along any positive sequence converging to zero. -/
lemma liminf_nhdsWithin_le_liminf_seq {F : ℝ → ℝ≥0∞} {ε : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 (0 : ℝ))) :
    liminf F (𝓝[>] (0 : ℝ)) ≤ liminf (fun n => F (ε n)) atTop := by
  have hwithin : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε
      (Filter.Eventually.of_forall hεpos)
  exact hwithin.liminf_le_liminf_comp

/-- A Γ-liminf inequality in the continuous positive parameter implies the
corresponding inequality along every positive sequence tending to zero. -/
lemma gammaConverges_liminf_seq {X : Type*} [TopologicalSpace X]
    {F : ℝ → X → ℝ≥0∞} {F₀ : X → ℝ≥0∞}
    (hΓ : Homogenization.GammaConverges F F₀) (u : X) {ε : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 (0 : ℝ))) :
    F₀ u ≤ liminf (fun n => F (ε n) u) atTop := by
  have hconst : Tendsto (fun _ : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 u) := tendsto_const_nhds
  calc
    F₀ u ≤ Homogenization.GammaLiminf F u := (hΓ u).1
    _ ≤ liminf (fun ε => F ε u) (𝓝[>] (0 : ℝ)) := by
      unfold Homogenization.GammaLiminf
      refine iInf_le_of_le (fun _ : ℝ => u) ?_
      exact iInf_le_of_le hconst le_rfl
    _ ≤ liminf (fun n => F (ε n) u) atTop :=
      liminf_nhdsWithin_le_liminf_seq (F := fun ε => F ε u) hεpos hε

/-- The Γ-liminf inequality applies to every parameterized path converging to
the target state. -/
lemma gammaConverges_liminf_path {X : Type*} [TopologicalSpace X]
    {F : ℝ → X → ℝ≥0∞} {F₀ : X → ℝ≥0∞}
    (hΓ : Homogenization.GammaConverges F F₀) (u : X) (v : ℝ → X)
    (hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u)) :
    F₀ u ≤ liminf (fun ε => F ε (v ε)) (𝓝[>] (0 : ℝ)) := by
  calc
    F₀ u ≤ Homogenization.GammaLiminf F u := (hΓ u).1
    _ ≤ liminf (fun ε => F ε (v ε)) (𝓝[>] (0 : ℝ)) := by
      unfold Homogenization.GammaLiminf
      exact iInf_le_of_le v (iInf_le_of_le hv le_rfl)

/-- At a finite limit value, the Γ-limsup bound supplies a parameterized
recovery path with any prescribed positive ENNReal error. -/
lemma exists_gamma_limsup_recovery_path {X : Type*} [TopologicalSpace X]
    {F : ℝ → X → ℝ≥0∞} {F₀ : X → ℝ≥0∞}
    (hΓ : Homogenization.GammaConverges F F₀) (u : X) (hF₀ : F₀ u ≠ ⊤)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδtop : δ ≠ ∞) :
    ∃ v : ℝ → X, Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u) ∧
      limsup (fun ε => F ε (v ε)) (𝓝[>] (0 : ℝ)) ≤ F₀ u + δ := by
  have hlt : Homogenization.GammaLimsup F u < F₀ u + δ :=
    (hΓ u).2.trans_lt (ENNReal.lt_add_right hF₀ hδ.ne')
  change (⨅ v : ℝ → X, ⨅ _ : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u),
      limsup (fun ε => F ε (v ε)) (𝓝[>] (0 : ℝ))) < F₀ u + δ at hlt
  obtain ⟨v, hv⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hvT, hvlim⟩ := iInf_lt_iff.1 hv
  exact ⟨v, hvT, hvlim.le⟩

/-- A parameterized recovery path can be sampled along any positive sequence
tending to zero, and its states still converge to the target. -/
lemma recovery_path_tendsto_along_seq {X : Type*} [TopologicalSpace X]
    {u : X} {v : ℝ → X}
    (hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u))
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => v (ε n)) atTop (𝓝 u) := by
  have hε' : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hε, Eventually.of_forall hεpos⟩
  exact hv.comp hε'

/-- A finite Γ-limit value in Theorem 3.2 gives a strongly convergent sampled
reduced recovery sequence with an arbitrarily small limsup error. -/
lemma exists_reduced_gamma_recovery_seq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (Sp 2)} {W : M33 → ℝ≥0∞}
    (h32 : Theorem32Statement p S W) (ψ : W1p 2 3 p S)
    (hfinite : memEnergy W ψ ≠ ∞) {ε : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδtop : δ ≠ ∞) :
    ∃ v : ℕ → W1p 2 3 p S,
      Tendsto v atTop (𝓝 ψ) ∧
      limsup (fun n => energyRed W (ε n) (v n)) atTop ≤
        memEnergy W ψ + δ + δ := by
  obtain ⟨path, hpath, hlim⟩ :=
    exists_gamma_limsup_recovery_path h32 ψ hfinite hδ hδtop
  let v : ℕ → W1p 2 3 p S := fun n => path (ε n)
  have hv : Tendsto v atTop (𝓝 ψ) :=
    recovery_path_tendsto_along_seq hpath hεpos hε
  have hfinite' : memEnergy W ψ + δ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hfinite, hδtop⟩
  have hlt : memEnergy W ψ + δ < memEnergy W ψ + δ + δ :=
    ENNReal.lt_add_right hfinite' hδ.ne'
  have htailPath : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      energyRed W t (path t) < memEnergy W ψ + δ + δ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hlt)
  have hε' : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hε, Eventually.of_forall hεpos⟩
  have htail : ∀ᶠ n in atTop,
      energyRed W (ε n) (v n) < memEnergy W ψ + δ + δ :=
    hε'.eventually htailPath
  refine ⟨v, hv, limsup_le_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [htail] with n hn
  exact hn.le

/-- In the finite-energy case, shift the sampled Theorem 3.2 recovery past a
finite prefix so all thicknesses are at most one and coercivity yields weak
`W¹ᵖ` convergence with a uniform reduced-energy bound. -/
lemma exists_shifted_reduced_weak_recovery {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδtop : δ ≠ ∞) :
    ∃ N : ℕ, ∃ v : ℕ → W1p 2 3 (ENNReal.ofReal p) S,
      Tendsto v atTop (𝓝 ψ) ∧
      BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S v ψ ∧
      (∀ n, ε (n + N) ≤ 1) ∧
      (∀ n, energyRed W (ε (n + N)) (v n) < memEnergy W ψ + δ + δ + δ) := by
  obtain ⟨v₀, hv₀, hlim⟩ :=
    exists_reduced_gamma_recovery_seq h32 ψ hfinite hεpos hε hδ hδtop
  have hfinite₂ : memEnergy W ψ + δ + δ ≠ ∞ := by
    apply ENNReal.add_ne_top.2
    exact ⟨ENNReal.add_ne_top.2 ⟨hfinite, hδtop⟩, hδtop⟩
  have hgap : memEnergy W ψ + δ + δ < memEnergy W ψ + δ + δ + δ :=
    ENNReal.lt_add_right hfinite₂ hδ.ne'
  have hgoodEnergy : ∀ᶠ n in atTop,
      energyRed W (ε n) (v₀ n) < memEnergy W ψ + δ + δ + δ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hgap)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hgoodEnergy
  have hgoodε : ∀ᶠ n in atTop, ε n < 1 :=
    hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hgoodε
  let N := max N₀ N₁
  let v : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun n => v₀ (n + N)
  have hv : Tendsto v atTop (𝓝 ψ) := by
    dsimp [v]
    exact hv₀.comp (tendsto_add_atTop_nat N)
  have hepsle : ∀ n, ε (n + N) ≤ 1 := fun n => (hN₁ (n + N) (by dsimp [N]; omega)).le
  have hRed : ∀ n, energyRed W (ε (n + N)) (v n) <
      memEnergy W ψ + δ + δ + δ := by
    intro n
    exact hN₀ (n + N) (by dsimp [N]; omega)
  obtain ⟨C, hC, hCW⟩ := hcoer
  have hBtop : memEnergy W ψ + δ + δ + δ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hfinite₂, hδtop⟩
  have hweak := weakW1pTendsto_of_strong_reduced_recovery hq hp hSo hSb hC hCW
    (fun n => hεpos (n + N)) hepsle ψ v hv
    (B := memEnergy W ψ + δ + δ + δ) hBtop hRed
  exact ⟨N, v, hv, hweak, hepsle, hRed⟩

/-- The finite-energy Γ-recovery for the reduced functional lifts to a physical
weak recovery along a shifted tail of every positive null thickness sequence. -/
lemma exists_shifted_physical_weak_recovery {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδtop : δ ≠ ∞)
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hεpos n) u).grad y))) :
    ∃ N : ℕ, ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε (n + N))),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S
        (fun n => ε (n + N)) φ ψ ∧
      ∃ M : ℕ, ∀ n, M ≤ n →
        BenBelgacemBennequin.thinEnergy W (ε (n + N)) (φ n) <
          memEnergy W ψ + δ + δ + δ + δ := by
  obtain ⟨N, v, hv, hweak, hεle, hred⟩ :=
    exists_shifted_reduced_weak_recovery hq hp hSo hSb hcoer h32 ψ hfinite
      hεpos hε hδ hδtop
  let ε' : ℕ → ℝ := fun n => ε (n + N)
  have hε'pos : ∀ n, 0 < ε' n := fun n => hεpos (n + N)
  have hB3 : memEnergy W ψ + δ + δ + δ ≠ ∞ := by
    apply ENNReal.add_ne_top.2
    exact ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hfinite, hδtop⟩, hδtop⟩,
      hδtop⟩
  have hgap : memEnergy W ψ + δ + δ + δ < memEnergy W ψ + δ + δ + δ + δ :=
    ENNReal.lt_add_right hB3 hδ.ne'
  have hlimred : limsup (fun n => energyRed W (ε' n) (v n)) atTop ≤
      memEnergy W ψ + δ + δ + δ := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards with n
    exact (hred n).le
  have hlimred' : limsup (fun n => energyRed W (ε' n) (v n)) atTop <
      memEnergy W ψ + δ + δ + δ + δ := lt_of_le_of_lt hlimred hgap
  obtain ⟨φ, hAvg, M, hEnergy⟩ :=
    exists_physical_weak_recovery_of_limsup_energyRed_lt (le_of_lt hp) hSo hSb ε'
      hε'pos ψ v (memEnergy W ψ + δ + δ + δ + δ) hweak
      (fun n u => by simpa [ε'] using hWG (n + N) u) hlimred'
  exact ⟨N, φ, hAvg, M, hEnergy⟩

/-- Fill a finite missing prefix of a shifted physical recovery by the constant
extension. Both weak convergence and the limsup energy estimate are unchanged. -/
lemma extend_shifted_physical_recovery {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (N : ℕ)
    (φtail : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε (n + N))))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S
      (fun n => ε (n + N)) φtail ψ)
    {B : ℝ≥0∞} (M : ℕ)
    (hEnergy : ∀ n, M ≤ n →
      BenBelgacemBennequin.thinEnergy W (ε (n + N)) (φtail n) ≤ B) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      (∀ n, φ (n + N) = φtail n) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤ B := by
  obtain ⟨u₀, hu₀⟩ := exists_const_thickness_extension hp hSo hSb ψ
  let φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)) := fun n =>
    if hn : N ≤ n then
      by
        have hidx : (n - N) + N = n := Nat.sub_add_cancel hn
        exact cast (congrArg (fun j : ℕ =>
          W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε j))) hidx)
          (φtail (n - N))
    else W1p.pushThin hSo.measurableSet (hεpos n) u₀
  have hshift (n : ℕ) : φ (n + N) = φtail n := by
    dsimp [φ]
    have hn : N ≤ n + N := Nat.le_add_left N n
    rw [dif_pos hn]
    have hidx : (n + N) - N + N = n + N := Nat.sub_add_cancel hn
    apply cast_eq_iff_heq.mpr
    have hsub : (n + N) - N = n := by omega
    rw [hsub]
  have hAvgFull : BenBelgacemBennequin.AvgWeakTendsto
      (ENNReal.ofReal p) S ε φ ψ := by
    constructor
    · intro q ℓ hconj hℓ
      have htail := hAvg.1 q ℓ hconj hℓ
      have hcomp : Tendsto
          (fun n => ∫ x in S, ℓ x
            (BenBelgacemBennequin.avgFun (ε (n + N)) (φ (n + N)) x))
          atTop (𝓝 (∫ x in S, ℓ x (ψ.toFun x))) := by
        refine htail.congr' ?_
        filter_upwards with n
        apply integral_congr_ae
        filter_upwards with x
        rw [hshift]
      have hcomp' : Tendsto
          (fun n => ∫ x in S, ℓ x
            (BenBelgacemBennequin.avgFun (ε (n + N)) (φ (n + N)) x))
          atTop (𝓝 (∫ x in S, ℓ x (ψ.toFun x))) := hcomp
      exact (Filter.tendsto_add_atTop_iff_nat N).1 (by simpa using hcomp')
    · intro q ℓ hconj hℓ
      have htail := hAvg.2 q ℓ hconj hℓ
      have hcomp : Tendsto
          (fun n => ∫ x in S, ℓ x
            (BenBelgacemBennequin.avgGrad (ε (n + N)) (φ (n + N)) x))
          atTop (𝓝 (∫ x in S, ℓ x (ψ.grad x))) := by
        refine htail.congr' ?_
        filter_upwards with n
        apply integral_congr_ae
        filter_upwards with x
        rw [hshift]
      exact (Filter.tendsto_add_atTop_iff_nat N).1 hcomp
  have hcastEnergy {i j : ℕ} (hij : i = j)
      (u : W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε i))) :
      BenBelgacemBennequin.thinEnergy W (ε j)
        (cast (congrArg (fun k : ℕ =>
          W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε k))) hij) u) =
      BenBelgacemBennequin.thinEnergy W (ε i) u := by
    cases hij
    rfl
  have htailEnergy : ∀ᶠ n in atTop,
      BenBelgacemBennequin.thinEnergy W (ε n) (φ n) ≤ B := by
    filter_upwards [eventually_ge_atTop (M + N)] with n hn
    have hnN : N ≤ n := by omega
    have hkM : M ≤ n - N := by omega
    have hidx : (n - N) + N = n := Nat.sub_add_cancel hnN
    have hφ : φ n = cast (congrArg (fun j : ℕ =>
        W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε j))) hidx)
        (φtail (n - N)) := by
      dsimp [φ]
      rw [dif_pos hnN]
    rw [hφ]
    have he : BenBelgacemBennequin.thinEnergy W (ε n)
        (cast (congrArg (fun j : ℕ =>
          W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε j))) hidx)
          (φtail (n - N))) =
        BenBelgacemBennequin.thinEnergy W (ε ((n - N) + N)) (φtail (n - N)) := by
      exact hcastEnergy hidx (φtail (n - N))
    rw [he]
    exact hEnergy (n - N) hkM
  refine ⟨φ, hAvgFull, hshift, limsup_le_of_le (by isBoundedDefault) ?_⟩
  exact htailEnergy

/-- The constant-prefix extension preserves strong `Lᵖ` convergence of the
averages, since after the shift its values are exactly the original tail. -/
lemma extend_shifted_physical_strong_avg {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (N : ℕ)
    (φtail : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε (n + N))))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S
      (fun n => ε (n + N)) φtail ψ)
    (hStrong : Tendsto (fun n => eLpNorm
      (BenBelgacemBennequin.avgFun (ε (n + N)) (φtail n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0))
    {B : ℝ≥0∞} (M : ℕ)
    (hEnergy : ∀ n, M ≤ n →
      BenBelgacemBennequin.thinEnergy W (ε (n + N)) (φtail n) ≤ B) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤ B := by
  obtain ⟨φ, hAvgFull, hshift, hlim⟩ := extend_shifted_physical_recovery
    hp hSo hSb ε hεpos ψ N φtail hAvg (B := B) M hEnergy
  let f : ℕ → ℝ≥0∞ := fun n => eLpNorm
    (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
    (ENNReal.ofReal p) (volume.restrict S)
  have hcomp : Tendsto (fun n => f (n + N)) atTop (𝓝 0) := by
    refine hStrong.congr' ?_
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards with x
    rw [hshift]
  have hStrongFull : Tendsto f atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat N).1 hcomp
  exact ⟨φ, hAvgFull, hStrongFull, hlim⟩

/-- Theorem 3.2 yields a physical recovery along the whole null sequence, with an
arbitrarily small energy slack. -/
lemma theorem32_GammaPi_limsup_slack {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδtop : δ ≠ ∞)
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hεpos n) u).grad y))) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ + δ + δ + δ + δ := by
  obtain ⟨N, φtail, hAvgtail, M, hEtail⟩ :=
    exists_shifted_physical_weak_recovery hq hp hSo hSb hcoer h32 ψ hfinite
      hεpos hε hδ hδtop hWG
  obtain ⟨φ, hAvg, _, hlim⟩ := extend_shifted_physical_recovery hp.le hSo hSb
    ε hεpos ψ N φtail hAvgtail
    (B := memEnergy W ψ + δ + δ + δ + δ) M (fun n hn => (hEtail n hn).le)
  exact ⟨φ, hAvg, hlim⟩

/-- If physical averages agree almost everywhere on a tail with a strongly
convergent reduced path, their strong `Lᵖ` convergence follows by an a.e.
norm-congruence argument. This is the metric input for the final diagonal. -/
lemma strongLp_avg_of_ae_eq_reduced {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {S : Set (Sp 2)} {ε : ℕ → ℝ}
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (hv : Tendsto v atTop (𝓝 ψ))
    (hfun : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] (v n).toFun) :
    Tendsto (fun n => eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
  have hstrong : Tendsto (fun n => eLpNorm ((v n).toFun - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
    have ht := tendsto_iff_edist_tendsto_0.1 hv
    simpa [W1p.edist_def] using ht
  have hseq : (fun n => eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) =ᶠ[atTop]
      (fun n => eLpNorm ((v n).toFun - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) := by
    filter_upwards [hfun] with n hn
    apply eLpNorm_congr_ae
    filter_upwards [hn] with x hx
    exact congrArg (fun z => z - ψ.toFun x) hx
  exact hstrong.congr' hseq.symm

/-- A reduced path converging strongly in `W¹ᵖ` has physical competitors whose
averages converge strongly in `Lᵖ`; the same competitors retain the energy bound. -/
lemma exists_physical_strong_avg_of_limsup_energyRed_lt {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (hv : Tendsto v atTop (𝓝 ψ))
    (hweak : BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S v ψ)
    (B : ℝ≥0∞)
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hε n) u).grad y)))
    (hlim : limsup (fun n => energyRed W (ε n) (v n)) atTop < B) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      ∃ N, ∀ n, N ≤ n → BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B := by
  obtain ⟨φ, hfun, N, hEnergy⟩ :=
    exists_physical_path_of_limsup_energyRed_lt hp hSo hSb ε hε ψ v B hWG hlim
  have hgrad : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgGrad (ε n) (φ n) =ᵐ[volume.restrict S] (v n).grad := by
    filter_upwards [hfun] with n hfun_n
    let u : W1p 3 3 (ENNReal.ofReal p) (thin S) :=
      W1p.pullbackThin hSo.measurableSet (hε n) (φ n)
    let a : W1p 2 3 (ENNReal.ofReal p) S := avgW1p hp hSo hSb u
    have haFun : a.toFun =ᵐ[volume.restrict S] (v n).toFun :=
      (avgW1p_pullbackThin_toFun_ae hp hSo hSb (hε n) (φ n)).trans hfun_n
    have haGrad : a.grad =ᵐ[volume.restrict S] (v n).grad :=
      W1p.grad_ae_eq_of_toFun_ae_eq hp hSo hSb a (v n) haFun
    exact (avgW1p_pullbackThin_grad_ae hp hSo hSb (hε n) (φ n)).symm.trans haGrad
  refine ⟨φ, avgWeakTendsto_of_ae_components φ ψ v hweak hfun hgrad,
    strongLp_avg_of_ae_eq_reduced ψ v φ hv hfun, N, hEnergy⟩

/-- For each positive slack, Theorem 3.2 gives a full physical recovery with
strongly convergent averages and the corresponding `limsup` energy bound. -/
lemma theorem32_GammaPi_limsup_slack_strong {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδtop : δ ≠ ∞)
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hεpos n) u).grad y))) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ + δ + δ + δ + δ := by
  obtain ⟨N, v, hv, hweak, hεle, hred⟩ :=
    exists_shifted_reduced_weak_recovery hq hp hSo hSb hcoer h32 ψ hfinite
      hεpos hε hδ hδtop
  let ε' : ℕ → ℝ := fun n => ε (n + N)
  have hε'pos : ∀ n, 0 < ε' n := fun n => hεpos (n + N)
  have hB3 : memEnergy W ψ + δ + δ + δ ≠ ∞ := by
    apply ENNReal.add_ne_top.2
    exact ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hfinite, hδtop⟩, hδtop⟩,
      hδtop⟩
  have hB4 : memEnergy W ψ + δ + δ + δ + δ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hB3, hδtop⟩
  have hgap : memEnergy W ψ + δ + δ + δ <
      memEnergy W ψ + δ + δ + δ + δ := ENNReal.lt_add_right hB3 hδ.ne'
  have hlimred : limsup (fun n => energyRed W (ε' n) (v n)) atTop ≤
      memEnergy W ψ + δ + δ + δ := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards with n
    exact (hred n).le
  have hlimred' : limsup (fun n => energyRed W (ε' n) (v n)) atTop <
      memEnergy W ψ + δ + δ + δ + δ := lt_of_le_of_lt hlimred hgap
  obtain ⟨φtail, hAvgtail, hStrongTail, M, hEtail⟩ :=
    exists_physical_strong_avg_of_limsup_energyRed_lt (le_of_lt hp) hSo hSb
      ε' hε'pos ψ v hv hweak (memEnergy W ψ + δ + δ + δ + δ)
      (fun n u => by simpa [ε'] using hWG (n + N) u) hlimred'
  obtain ⟨φ, hAvg, hStrong, hlim⟩ := extend_shifted_physical_strong_avg hp.le
    hSo hSb ε hεpos ψ N φtail hAvgtail hStrongTail
    (B := memEnergy W ψ + δ + δ + δ + δ) M (fun n hn => (hEtail n hn).le)
  exact ⟨φ, hAvg, hStrong, hlim⟩

/-- Diagonalizing the positive-slack Theorem 3.2 recoveries removes the energy
slack while retaining strong `Lᵖ` convergence of the averages. -/
lemma theorem32_GammaPi_recovery_exact_limsup {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hεpos n) u).grad y))) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ := by
  let η : ℕ → ℝ≥0∞ := fun k => (k + 1 : ℝ≥0∞)⁻¹
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    convert h using 1 <;> ext k <;> simp [η, Nat.cast_add]
  have hηpos (k : ℕ) : 0 < η k := by
    dsimp [η]
    exact ENNReal.inv_pos.mpr (by simp)
  have hηtop (k : ℕ) : η k ≠ ∞ := by
    dsimp [η]
    exact ENNReal.inv_ne_top.mpr (by simp)
  let δ : ℕ → ℝ≥0∞ := fun k => η k / 8
  have hδpos (k : ℕ) : 0 < δ k := by
    dsimp [δ]
    exact ENNReal.div_pos (ne_of_gt (hηpos k)) (by norm_num)
  have hδtop (k : ℕ) : δ k ≠ ∞ := by
    dsimp [δ]
    exact ENNReal.div_ne_top (hηtop k) (by norm_num)
  let slack : ℕ → ℝ≥0∞ := fun k => η k
  have hfour (k : ℕ) : δ k + δ k + δ k + δ k = η k / 2 := by
    have hsum : δ k + δ k + δ k + δ k = (4 : ℝ≥0∞) * δ k := by
      calc
        δ k + δ k + δ k + δ k = 2 * (2 * δ k) := by simp [two_mul, add_assoc]
        _ = (2 * 2) * δ k := by rw [← mul_assoc]
        _ = 4 * δ k := by norm_num
    rw [hsum]
    dsimp [δ]
    calc
      (4 : ℝ≥0∞) * (η k / 8) = (4 * η k) / 8 := by rw [mul_div_assoc]
      _ = (η k * 4) / 8 := by rw [mul_comm (4 : ℝ≥0∞) (η k)]
      _ = η k * (4 / 8) := by rw [mul_div_assoc]
      _ = η k / 2 := by
        have hc : (4 : ℝ≥0∞) / 8 = 1 / 2 :=
          (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
            (by norm_num)
        rw [hc]
        simp [div_eq_mul_inv]
  let candidate : ∀ k, ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ + δ k + δ k + δ k + δ k := by
    intro k
    exact theorem32_GammaPi_limsup_slack_strong hq hp hSo hSb hcoer h32 ψ hfinite
      hεpos hε (hδpos k) (hδtop k) hWG
  choose φk hAvgWeakk hStrongk hLimk using candidate
  have hErrEvent (k : ℕ) : ∀ᶠ n in atTop, eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φk k n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S) ≤ η k :=
    ENNReal.tendsto_nhds_zero.1 (hStrongk k) (η k) (hηpos k)
  have hEnergyEvent (k : ℕ) : ∀ᶠ n in atTop,
      BenBelgacemBennequin.thinEnergy W (ε n) (φk k n) < memEnergy W ψ + slack k := by
    have hBfinite : memEnergy W ψ + η k / 2 ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hfinite, ENNReal.div_ne_top (hηtop k) (by norm_num)⟩
    have hlimsmall : limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
        (φk k n)) atTop ≤ memEnergy W ψ + η k / 2 := by
      calc
        _ ≤ memEnergy W ψ + (δ k + δ k + δ k + δ k) := by
          simpa only [add_assoc] using hLimk k
        _ = memEnergy W ψ + η k / 2 := by rw [hfour k]
    have hlimlt : limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
        (φk k n)) atTop < memEnergy W ψ + slack k := by
      calc
        limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
          (φk k n)) atTop ≤ memEnergy W ψ + η k / 2 := hlimsmall
        _ < memEnergy W ψ + η k := by
          have hdiv : η k / 2 < η k := by
            rw [ENNReal.div_lt_iff (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
              (Or.inr (hηtop k))]
            calc
              η k < η k + η k := ENNReal.lt_add_right (hηtop k) (ne_of_gt (hηpos k))
              _ = η k * 2 := by rw [← two_mul, mul_comm]
          exact ENNReal.add_lt_add_left hfinite hdiv
        _ = memEnergy W ψ + slack k := by simp [slack]
    exact eventually_lt_of_limsup_lt hlimlt
  choose Nerr hNerr using fun k => Filter.eventually_atTop.1 (hErrEvent k)
  choose Nenergy hNenergy using fun k => Filter.eventually_atTop.1 (hEnergyEvent k)
  let N : ℕ → ℕ := fun k => max k (max (Nerr k) (Nenergy k))
  have hN : ∀ k, k ≤ N k := fun k => le_max_left _ _
  have hErr : ∀ k n, N k ≤ n → eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φk k n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S) ≤ η k := by
    intro k n hn
    have hNk : Nerr k ≤ n := le_trans
      (le_trans (le_max_left (Nerr k) (Nenergy k))
        (le_max_right k (max (Nerr k) (Nenergy k)))) hn
    exact hNerr k n hNk
  have hEnergy : ∀ k n, N k ≤ n →
      BenBelgacemBennequin.thinEnergy W (ε n) (φk k n) ≤ memEnergy W ψ + slack k := by
    intro k n hn
    have hNk : Nenergy k ≤ n := le_trans
      (le_trans (le_max_right (Nerr k) (Nenergy k))
        (le_max_right k (max (Nerr k) (Nenergy k)))) hn
    exact le_of_lt (hNenergy k n hNk)
  have hslacklim : Tendsto slack atTop (𝓝 0) := by simpa [slack] using hηlim
  let φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)) :=
    fun n => φk (recoveryStage N n) n
  have hdiag := recovery_diagonal_bounds ψ (memEnergy W ψ)
    N hN φk η slack hηlim hslacklim hErr hEnergy
  exact ⟨φ, hdiag.1, hdiag.2⟩

/-- Coercivity turns the exact recovery's finite energy limsup into a uniform
gradient bound for the Sobolev averages on a sufficiently late tail. -/
lemma theorem32_GammaPi_recovery_eventual_avg_grad_bound {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hεpos n) u).grad y))) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)), ∃ N B,
      Tendsto (fun n => eLpNorm (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ ∧ B ≠ ∞ ∧ ∀ n, N ≤ n →
      eLpNorm ((avgW1p (le_of_lt hp) hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))).grad)
        (ENNReal.ofReal p) (volume.restrict S) ≤ B := by
  obtain ⟨φ, hStrong, hlim⟩ := theorem32_GammaPi_recovery_exact_limsup
    hq hp hSo hSb hcoer h32 ψ hfinite hεpos hε hWG
  have hgap : memEnergy W ψ < memEnergy W ψ + 1 :=
    ENNReal.lt_add_right hfinite (by norm_num)
  have henergyEventually : ∀ᶠ n in atTop,
      BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < memEnergy W ψ + 1 :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hgap)
  have hεEventually : ∀ᶠ n in atTop, ε n < 1 :=
    hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 henergyEventually
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hεEventually
  let N := max N₁ N₂
  obtain ⟨C, hC, hCW⟩ := hcoer
  have hden : 0 < ENNReal.ofReal (C / (2 : ℝ) ^ p) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  let B : ℝ≥0∞ :=
    ((memEnergy W ψ + 1) / ENNReal.ofReal (C / (2 : ℝ) ^ p)) ^ (1 / p)
  have hB : B ≠ ∞ := by
    dsimp [B]
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact ENNReal.div_ne_top
      (ENNReal.add_ne_top.2 ⟨hfinite, by simp⟩) hden.ne'
  refine ⟨φ, N, B, hStrong, hlim, hB, ?_⟩
  intro n hn
  have hεn : ε n ≤ 1 := (hN₂ n (le_trans (le_max_right N₁ N₂) hn)).le
  have hEn : BenBelgacemBennequin.thinEnergy W (ε n) (φ n) ≤ memEnergy W ψ + 1 :=
    (hN₁ n (le_trans (le_max_left N₁ N₂) hn)).le
  have hmeas : Measurable (fun y => W ((φ n).grad y)) :=
    measurable_W_grad_of_pushThin_pullbackThin hSo.measurableSet (hεpos n) (hWG n) (φ n)
  rw [thinEnergy_eq_energy3_pullback hSo.measurableSet (hεpos n) (φ n) hmeas] at hEn
  exact avgW1p_pullbackThin_grad_le_of_energy3 (le_of_lt hp) hC hCW hSo hSb
    (hεpos n) hεn (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n)) hEn

/-- Strong convergence of the physical averages, together with a uniform bound
on the gradients of their Sobolev representatives, yields the weak averaged
convergence required by the membrane formulation. -/
lemma avgWeakTendsto_of_strong_avg_grad_bound {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p) (BenBelgacemBennequin.thinDomain S (ε n)))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (hStrong : Tendsto (fun n => eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0))
    {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hB : ∀ n, eLpNorm (avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))).grad
      (ENNReal.ofReal p) (volume.restrict S) ≤ B) :
    BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ := by
  let v : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun n =>
    avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hε n) (φ n))
  have hconv : Tendsto (fun n => eLpNorm ((v n).toFun - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
    apply hStrong.congr'
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [avgW1p_pullbackThin_toFun_ae
      (le_of_lt hp) hSo hSb (hε n) (φ n)] with x hx
    exact congrArg (fun f => f - ψ.toFun x) hx.symm
  have hweak : Weak.W1pWeakTendsto q v ψ :=
    Weak.W1pWeakTendsto.of_strong_grad_bound hq (lt_trans (by norm_num) hp)
      hSo hSb hconv hBt hB
  apply avgWeakTendsto_of_ae_components φ ψ v
    (Weak.citedW1pWeakTendsto_of_internal hweak)
  · filter_upwards with n
    exact (avgW1p_pullbackThin_toFun_ae (le_of_lt hp) hSo hSb (hε n) (φ n)).symm
  · filter_upwards with n
    exact (avgW1p_pullbackThin_grad_ae (le_of_lt hp) hSo hSb (hε n) (φ n)).symm

/-- Complete the exact recovery: the tail gradient estimate and a finite-prefix
extension of its averaged representatives give `AvgWeakTendsto` without a weak
convergence diagonal. -/
lemma theorem32_GammaPi_recovery_exact_AvgWeak {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hWG : ∀ n (u : W1p 3 3 (ENNReal.ofReal p) (thin S)),
      Measurable (fun y => W ((W1p.pushThin hSo.measurableSet (hεpos n) u).grad y))) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ := by
  obtain ⟨φ, N, B, hStrong, hlim, hBtop, hB⟩ :=
    theorem32_GammaPi_recovery_eventual_avg_grad_bound hq hp hSo hSb hcoer h32
      ψ hfinite hεpos hε hWG
  let v : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun n =>
    if hn : N ≤ n then
      avgW1p (le_of_lt hp) hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))
    else ψ
  have hconv : Tendsto (fun n => eLpNorm ((v n).toFun - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
    apply hStrong.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [v, dif_pos hn]
    apply eLpNorm_congr_ae
    filter_upwards [avgW1p_pullbackThin_toFun_ae
      (le_of_lt hp) hSo hSb (hεpos n) (φ n)] with x hx
    exact congrArg (fun f => f - ψ.toFun x) hx.symm
  have hψtop : eLpNorm ψ.grad (ENNReal.ofReal p) (volume.restrict S) ≠ ∞ :=
    ψ.memLp_grad.eLpNorm_ne_top
  let B' := max B (eLpNorm ψ.grad (ENNReal.ofReal p) (volume.restrict S))
  have hB'top : B' ≠ ∞ := by
    simp [B', hBtop, hψtop]
  have hB' : ∀ n, eLpNorm (v n).grad (ENNReal.ofReal p)
      (volume.restrict S) ≤ B' := by
    intro n
    by_cases hn : N ≤ n
    · simpa [v, hn, B'] using (hB n hn).trans (le_max_left _ _)
    · simp [v, hn, B']
  have hweak : Weak.W1pWeakTendsto q v ψ :=
    Weak.W1pWeakTendsto.of_strong_grad_bound hq (lt_trans (by norm_num) hp)
      hSo hSb hconv hB'top hB'
  have hAvgWeak : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ := by
    apply avgWeakTendsto_of_ae_components φ ψ v
      (Weak.citedW1pWeakTendsto_of_internal hweak)
    · filter_upwards [eventually_ge_atTop N] with n hn
      simpa [v, hn] using
        (avgW1p_pullbackThin_toFun_ae (le_of_lt hp) hSo hSb (hεpos n) (φ n)).symm
    · filter_upwards [eventually_ge_atTop N] with n hn
      simpa [v, hn] using
        (avgW1p_pullbackThin_grad_ae (le_of_lt hp) hSo hSb (hεpos n) (φ n)).symm
  exact ⟨φ, hAvgWeak, hlim⟩

/-- Restricting a Γ-liminf path to a positive null sequence preserves its
liminf bound. -/
lemma gammaConverges_liminf_seq_of_path {X : Type*} [TopologicalSpace X]
    {F : ℝ → X → ℝ≥0∞} {F₀ : X → ℝ≥0∞}
    (hΓ : Homogenization.GammaConverges F F₀) (u : X) (v : ℝ → X)
    (hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u)) {ε : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 (0 : ℝ))) :
    F₀ u ≤ liminf (fun n => F (ε n) (v (ε n))) atTop := by
  calc
    F₀ u ≤ liminf (fun ε => F ε (v ε)) (𝓝[>] (0 : ℝ)) :=
      gammaConverges_liminf_path hΓ u v hv
    _ ≤ liminf (fun n => F (ε n) (v (ε n))) atTop :=
      liminf_nhdsWithin_le_liminf_seq (F := fun ε => F ε (v ε)) hεpos hε

/-- Theorem 3.2 therefore gives the reduced-energy lower bound along every
positive sequence, for a fixed planar state. -/
lemma theorem32_energyRed_liminf_seq {P : ℝ≥0∞} [Fact (1 ≤ P)]
    {S : Set (Sp 2)} {W : M33 → ℝ≥0∞}
    (h32 : Theorem32Statement P S W) (ψ : W1p 2 3 P S)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ))) :
    memEnergy W ψ ≤ liminf (fun n => energyRed W (ε n) ψ) atTop := by
  exact gammaConverges_liminf_seq h32 ψ hεpos hε

/-- A positive sequence tending to zero has a strictly decreasing subsequence;
this lets us prescribe a single-valued recovery path on its range. -/
lemma exists_strictlyDecreasing_positive_subsequence {ε : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 (0 : ℝ))) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ k, 0 < ε (j k)) ∧
      (∀ k, ε (j (k + 1)) < ε (j k)) ∧ Tendsto (fun k => ε (j k)) atTop (𝓝 0) := by
  have hnext : ∀ i, ∃ k, i < k ∧ ε k < ε i := by
    intro i
    have hsmall : ∀ᶠ k in atTop, ε k < ε i := hε.eventually (Iio_mem_nhds (hεpos i))
    have hlarge : ∀ᶠ k in atTop, i < k := Filter.eventually_gt_atTop i
    obtain ⟨k, hk⟩ := (hsmall.and hlarge).exists
    exact ⟨k, hk.2, hk.1⟩
  let j : ℕ → ℕ := Nat.rec 0 (fun _ i => Classical.choose (hnext i))
  have hjstep : ∀ k, j k < j (k + 1) := by
    intro k
    exact (Classical.choose_spec (hnext (j k))).1
  have hjmono : StrictMono j := strictMono_nat_of_lt_succ hjstep
  refine ⟨j, hjmono, fun k => hεpos (j k), ?_, ?_⟩
  · intro k
    exact (Classical.choose_spec (hnext (j k))).2
  · simpa [Function.comp_def] using hε.comp hjmono.tendsto_atTop

/-- Extend sequence data from a strictly decreasing positive parameter sequence
by a fixed value off that sequence. -/
noncomputable def extendByDecreasingSequence {X : Type*} (a : ℕ → ℝ)
    (v : ℕ → X) (z : X) (t : ℝ) : X :=
  by
    classical
    exact if h : ∃ n, t = a n then v (Classical.choose h) else z

lemma extendByDecreasingSequence_at {X : Type*} {a : ℕ → ℝ} {v : ℕ → X} {z : X}
    (ha : StrictAnti a) (k : ℕ) :
    extendByDecreasingSequence a v z (a k) = v k := by
  classical
  unfold extendByDecreasingSequence
  let h : ∃ n, a k = a n := ⟨k, rfl⟩
  rw [dif_pos h]
  have hc : Classical.choose h = k := ha.injective (Classical.choose_spec h).symm
  simp [hc]

/-- If the prescribed values converge, the extension agrees with them on the
sequence and converges to the fixed value through positive parameters. -/
lemma tendsto_extendByDecreasingSequence {X : Type*} [TopologicalSpace X]
    {a : ℕ → ℝ} {v : ℕ → X} {z : X}
    (haPos : ∀ n, 0 < a n) (ha : StrictAnti a)
    (ha0 : Tendsto a atTop (𝓝 (0 : ℝ))) (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (extendByDecreasingSequence a v z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  classical
  rw [tendsto_def]
  intro U hU
  have hev : ∀ᶠ n in atTop, v n ∈ U := hv.eventually hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsmall₀ : ∀ᶠ t in 𝓝 (0 : ℝ), t < a N :=
    Iio_mem_nhds (haPos N)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < a N :=
    hsmall₀.filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with t ht
  change extendByDecreasingSequence a v z t ∈ U
  by_cases h : ∃ n, t = a n
  · let k := Classical.choose h
    have htk : t = a k := Classical.choose_spec h
    have hNk : N ≤ k := by
      by_contra hnot
      have hkN : k < N := Nat.lt_of_not_ge hnot
      have hlt := ha hkN
      rw [← htk] at hlt
      linarith
    have hval : extendByDecreasingSequence a v z t = v k := by
      rw [htk, extendByDecreasingSequence_at ha]
    rw [hval]
    exact hN k hNk
  · simpa [extendByDecreasingSequence, h] using mem_of_mem_nhds hU

/-- Sequential Γ-liminf for states converging along a strictly decreasing
positive sequence, using the extension by the limit off its range. -/
lemma gammaConverges_liminf_seq_of_tendsto {X : Type*} [TopologicalSpace X]
    {F : ℝ → X → ℝ≥0∞} {F₀ : X → ℝ≥0∞}
    (hΓ : Homogenization.GammaConverges F F₀) (z : X)
    {a : ℕ → ℝ} (haPos : ∀ n, 0 < a n) (ha : StrictAnti a)
    (ha0 : Tendsto a atTop (𝓝 (0 : ℝ))) (v : ℕ → X)
    (hv : Tendsto v atTop (𝓝 z)) :
    F₀ z ≤ liminf (fun n => F (a n) (v n)) atTop := by
  have hpath : Tendsto (extendByDecreasingSequence a v z)
      (𝓝[>] (0 : ℝ)) (𝓝 z) := tendsto_extendByDecreasingSequence haPos ha ha0 hv
  have hbound := gammaConverges_liminf_seq_of_path hΓ z
    (extendByDecreasingSequence a v z) hpath haPos ha0
  calc
    F₀ z ≤ liminf (fun n => F (a n) (extendByDecreasingSequence a v z (a n))) atTop := hbound
    _ = liminf (fun n => F (a n) (v n)) atTop := by
      congr 1
      funext n
      rw [extendByDecreasingSequence_at ha n]

/-- Theorem 3.2 gives the sequential reduced-energy liminf also for planar
states that vary strongly with the thickness parameter. -/
lemma theorem32_energyRed_liminf_varying_seq {P : ℝ≥0∞} [Fact (1 ≤ P)]
    {S : Set (Sp 2)} {W : M33 → ℝ≥0∞}
    (h32 : Theorem32Statement P S W) (ψ : W1p 2 3 P S)
    (ψₙ : ℕ → W1p 2 3 P S) (hψ : Tendsto ψₙ atTop (𝓝 ψ))
    {a : ℕ → ℝ} (haPos : ∀ n, 0 < a n) (ha : StrictAnti a)
    (ha0 : Tendsto a atTop (𝓝 (0 : ℝ))) :
    memEnergy W ψ ≤ liminf (fun n => energyRed W (a n) (ψₙ n)) atTop := by
  exact gammaConverges_liminf_seq_of_tendsto h32 ψ haPos ha ha0 ψₙ hψ

/-- Compose the reduced Γ-liminf with the averaging energy estimate.  This is
the sequential liminf step for thin-layer competitors whose averages converge
strongly to the prescribed planar state. -/
lemma theorem32_energy3_liminf_of_avg {p : ℝ} (hp : 1 ≤ p)
    {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {W : M33 → ℝ≥0∞} (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    (ψₙ : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (hψ : Tendsto ψₙ atTop (𝓝 ψ))
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hεanti : StrictAnti ε)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (uₙ : ℕ → W1p 3 3 (ENNReal.ofReal p) (thin S))
    (havg : ∀ n, avgW1p hp hSo hSb (uₙ n) = ψₙ n) :
    memEnergy W ψ ≤ liminf (fun n => energy3 W (ε n) (uₙ n)) atTop := by
  apply (theorem32_energyRed_liminf_varying_seq h32 ψ ψₙ hψ hεpos
    hεanti hε).trans
  apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [← havg n]
  exact energyRed_avgW1p_le_energy3 hp hSo hSb W (ε n) (uₙ n)

/-- The thin-layer Γ-liminf follows from Theorem 3.2 for weakly convergent
averages: coercivity and an energy bound give the strong `Lᵖ` convergence
required by the reduced Γ-liminf. -/
lemma theorem32_energy3_liminf_of_avgWeak_energyBound {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1)
    (hεanti : StrictAnti ε) (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ)
    {B : ℝ≥0∞} (hBtop : B ≠ ∞)
    (hE : ∀ n, energy3 W (ε n)
      (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n)) ≤ B) :
    memEnergy W ψ ≤ liminf (fun n => energy3 W (ε n)
      (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))) atTop := by
  let ψₙ : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun n =>
    avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))
  have hψ : Tendsto ψₙ atTop (𝓝 ψ) :=
    avgW1p_pullbackThin_strong_of_energy_bound (q := q) hp hSo hSb hSL hcoer
      hεpos hε1 φ ψ hAvg hBtop hE
  have havg : ∀ n, avgW1p (le_of_lt hp) hSo hSb
      (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n)) = ψₙ n := by
    intro n
    rfl
  exact theorem32_energy3_liminf_of_avg hp.le hSo hSb h32 ψ ψₙ hψ
    hεpos hεanti hε (fun n => W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n)) havg

/-- Theorem 3.2 supplies the Γ-liminf along an arbitrary positive null
thickness sequence: select a subsequence realizing the energy liminf, then a
strictly decreasing thickness subsequence on which coercivity gives a uniform
energy bound. -/
lemma theorem32_energy3_liminf_of_avgWeak {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ) :
    memEnergy W ψ ≤ liminf (fun n => energy3 W (ε n)
      (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))) atTop := by
  let E : ℕ → ℝ≥0∞ := fun n => energy3 W (ε n)
    (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))
  let L : ℝ≥0∞ := liminf E atTop
  by_cases hLtop : L = ⊤
  · change memEnergy W ψ ≤ L
    simpa [hLtop]
  · obtain ⟨s, hsE, hsTop⟩ := exists_seq_tendsto_liminf (f := atTop) (u := E)
    have hsEnergy : Tendsto (fun n => E (s n)) atTop (𝓝 L) := by
      simpa only [Function.comp_def, L] using hsE
    have hsεPos : ∀ n, 0 < ε (s n) := fun n => hεpos (s n)
    have hsε : Tendsto (fun n => ε (s n)) atTop (𝓝 0) := hε.comp hsTop
    obtain ⟨j, hj, hjPos, hjStep, hjε⟩ :=
      exists_strictlyDecreasing_positive_subsequence hsεPos hsε
    have hsubEnergy : Tendsto (fun n => E (s (j n))) atTop (𝓝 L) :=
      hsEnergy.comp hj.tendsto_atTop
    let B : ℝ≥0∞ := L + 1
    have hBtop : B ≠ ⊤ := by
      dsimp [B]
      exact ENNReal.add_ne_top.mpr ⟨hLtop, ENNReal.one_ne_top⟩
    have hLB : L < B := by
      dsimp [B]
      exact ENNReal.lt_add_right hLtop (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    have hev : ∀ᶠ n in atTop, E (s (j n)) < B :=
      hsubEnergy.eventually (Iio_mem_nhds hLB)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    let εs : ℕ → ℝ := fun n => ε (s (j n))
    have hεs : Tendsto εs atTop (𝓝 0) := by simpa [εs] using hjε
    have hevε : ∀ᶠ n in atTop, εs n < 1 :=
      hεs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨Nε, hNε⟩ := eventually_atTop.1 hevε
    let N : ℕ := max N₀ Nε
    let t : ℕ → ℕ := fun k => s (j (k + N))
    let ε' : ℕ → ℝ := fun k => ε (t k)
    let φ' : ∀ k, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε' k)) := fun k => φ (t k)
    have htTop : Tendsto t atTop atTop := by
      dsimp [t]
      exact hsTop.comp (hj.tendsto_atTop.comp (tendsto_add_atTop_nat N))
    have hε'pos : ∀ k, 0 < ε' k := fun k => hεpos (t k)
    have hε'one : ∀ k, ε' k ≤ 1 := by
      intro k
      have hk := hNε (k + N) (by dsimp [N]; omega)
      exact (show εs (k + N) < 1 from hk).le
    have hε' : Tendsto ε' atTop (𝓝 0) := by
      dsimp [ε']
      exact hsε.comp (hj.tendsto_atTop.comp (tendsto_add_atTop_nat N))
    have hε'anti : StrictAnti ε' := strictAnti_nat_of_succ_lt fun k => by
      dsimp [ε', t]
      have heq : k + 1 + N = (k + N) + 1 := by omega
      simpa [heq] using hjStep (k + N)
    have hAvg' : BenBelgacemBennequin.AvgWeakTendsto
        (ENNReal.ofReal p) S ε' φ' ψ := by
      constructor
      · intro q' ℓ hconj hℓ
        simpa [ε', φ', t, Function.comp_def] using
          (hAvg.1 q' ℓ hconj hℓ).comp htTop
      · intro q' ℓ hconj hℓ
        simpa [ε', φ', t, Function.comp_def] using
          (hAvg.2 q' ℓ hconj hℓ).comp htTop
    have hBound : ∀ k, E (t k) ≤ B := by
      intro k
      have hk := hN₀ (k + N) (by dsimp [N]; omega)
      exact hk.le
    have hsubLiminf := theorem32_energy3_liminf_of_avgWeak_energyBound
      (q := q) hp hSo hSb hSL hcoer h32 ψ hε'pos
      hε'one hε'anti hε' φ' hAvg' hBtop hBound
    have hsubTendsto : Tendsto (fun k => E (t k)) atTop (𝓝 L) := by
      dsimp [t]
      exact hsubEnergy.comp (tendsto_add_atTop_nat N)
    calc
      memEnergy W ψ ≤ liminf (fun k => E (t k)) atTop := hsubLiminf
      _ = L := hsubTendsto.liminf_eq
      _ = liminf E atTop := rfl

/-- Transfer the thin-domain Γ-liminf from Theorem 3.2 to the original
physical energy by the Sobolev pullback and the change-of-variables identity. -/
lemma theorem32_thinEnergy_liminf_of_avgWeak {p : ℝ}
    {q : ℝ≥0∞}
    [Fact (1 ≤ ENNReal.ofReal p)] [ENNReal.HolderConjugate (ENNReal.ofReal p) q]
    [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (hWG : ∀ n, Measurable (fun y => W ((φ n).grad y)))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ) :
    memEnergy W ψ ≤ liminf (fun n =>
      BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop := by
  have hEq : (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) =
      (fun n => energy3 W (ε n)
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))) := by
    funext n
    exact thinEnergy_eq_energy3_pullback hSo.measurableSet (hεpos n) (φ n) (hWG n)
  rw [hEq]
  exact theorem32_energy3_liminf_of_avgWeak (p := p) (q := q) hp hSo hSb hSL hcoer h32 ψ
    hεpos hε φ hAvg

/-- Once the cell formula `QW = ZW` is known, the article's membrane energy
`∫ Zaff(W₀W)` is the same as the target integral `∫ QW(W₀W)`. -/
lemma memEnergy_eq_membraneEnergy_QW {P : ℝ≥0∞} {S : Set (Sp 2)}
    {W : M33 → ℝ≥0∞}
    (hQ : BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) =
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W))
    (ψ : W1p 2 3 P S) :
    Sec3.memEnergy W ψ = BenBelgacemBennequin.membraneEnergy
      (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ := by
  have hW0 : BenBelgacemBennequin.W0 W = Sec3.W0 W := by
    funext ξ
    simp only [BenBelgacemBennequin.W0, Sec3.W0]
    apply iInf_congr
    intro ζ
    congr 1
    ext x i
    have hcoords : (![x 0, x 1] : Sp 2) = fun j : Fin 2 => x (Fin.castSucc j) := by
      ext j
      fin_cases j <;> simp
    simp [BenBelgacemBennequin.matJoin, Sec3.aug, Sec3.proj12, hcoords]
  unfold Sec3.memEnergy BenBelgacemBennequin.membraneEnergy
  apply lintegral_congr_ae
  filter_upwards with x
  change Homogenization.Zaff (Sec3.W0 W) (ψ.grad x) =
    BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) (ψ.grad x)
  rw [← hW0, ← BenBelgacemBennequin.ZW_eq_Zaff, hQ.symm]

/-- The lower-bound half of `GammaPiConverges` follows from Theorem 3.2 once
the membrane cell formula is identified with `QW`. -/
lemma theorem32_GammaPi_liminf {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (hQ : BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) =
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (hWG : ∀ n, Measurable (fun y => W ((φ n).grad y)))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ) :
    BenBelgacemBennequin.membraneEnergy
        (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ ≤
      liminf (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop := by
  calc
    BenBelgacemBennequin.membraneEnergy
        (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ =
        Sec3.memEnergy W ψ := (memEnergy_eq_membraneEnergy_QW hQ ψ).symm
    _ ≤ liminf (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop :=
      theorem32_thinEnergy_liminf_of_avgWeak (p := p) (q := q) hp hSo hSb hSL
        hcoer h32 ψ hεpos hε φ hWG hAvg

/-- Continuity of the integrand gives almost-everywhere measurability after
composition with a Sobolev gradient. On an uncompleted restricted volume measure
this is weaker than measurability of the chosen pointwise representative. -/
lemma aemeasurable_W_grad_of_continuous {P : ℝ≥0∞} {U : Set (Sp 3)}
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (u : W1p 3 3 P U) :
    AEMeasurable (fun y => W (u.grad y)) (volume.restrict U) :=
  hW.measurable.comp_aemeasurable u.memLp_grad.1.aemeasurable

/-- Every Sobolev gradient has a measurable representative; evaluating a
continuous integrand on that representative gives a measurable version of the
energy density, equal almost everywhere to the pointwise one. -/
lemma exists_measurable_W_grad_representative {P : ℝ≥0∞} {U : Set (Sp 3)}
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (u : W1p 3 3 P U) :
    ∃ G : Sp 3 → M33, Measurable G ∧
      u.grad =ᵐ[volume.restrict U] G ∧
      (fun y => W (u.grad y)) =ᵐ[volume.restrict U] fun y => W (G y) := by
  let G : Sp 3 → M33 := u.withMeasurableGrad.grad
  have hG : Measurable G := by
    simpa [G] using u.measurable_withMeasurableGrad_grad
  have hgrad : u.grad =ᵐ[volume.restrict U] G := by
    change u.grad =ᵐ[volume.restrict U] u.measurableGrad
    exact u.grad_ae_measurableGrad
  refine ⟨G, hG, hgrad, ?_⟩
  filter_upwards [hgrad] with y hy
  exact congrArg W hy


/-- The same almost-everywhere measurability statement applies to the scaled
gradient of any fixed-layer Sobolev state. -/
lemma aemeasurable_W_pushThin_grad_of_continuous {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hSo : IsOpen S) {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (u : W1p 3 3 P (thin S)) :
    AEMeasurable
      (fun y => W ((W1p.pushThin hSo.measurableSet hε u).grad y))
      (volume.restrict (BenBelgacemBennequin.thinDomain S ε)) := by
  exact hW.measurable.comp_aemeasurable
    (W1p.pushThin hSo.measurableSet hε u).memLp_grad.1.aemeasurable

/-- The thin energy is unchanged when the chosen weak-gradient representative is
modified on a null set. This lets us use `withMeasurableGrad` in change-of-variable
arguments without changing the functional. -/
lemma thinEnergy_congr_grad_ae {P : ℝ≥0∞} {S : Set (Sp 2)}
    {ε : ℝ} {W : M33 → ℝ≥0∞}
    (φ₁ φ₂ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε))
    (hgrad : φ₁.grad =ᵐ[volume.restrict (BenBelgacemBennequin.thinDomain S ε)] φ₂.grad) :
    BenBelgacemBennequin.thinEnergy W ε φ₁ =
      BenBelgacemBennequin.thinEnergy W ε φ₂ := by
  unfold BenBelgacemBennequin.thinEnergy
  congr 1
  exact lintegral_congr_ae (hgrad.fun_comp W)

/-- The fixed-layer energy also depends only on the almost-everywhere class of
the weak gradient. -/
lemma energy3_congr_grad_ae {P : ℝ≥0∞} {S : Set (Sp 2)}
    {W : M33 → ℝ≥0∞} {ε : ℝ}
    (u v : W1p 3 3 P (thin S))
    (hgrad : u.grad =ᵐ[volume.restrict (thin S)] v.grad) :
    energy3 W ε u = energy3 W ε v := by
  unfold energy3
  apply lintegral_congr_ae
  filter_upwards [hgrad] with x hx
  rw [hx]

/-- The physical thin domain is open whenever its in-plane base is open. -/
lemma isOpen_thinDomain {S : Set (Sp 2)} {ε : ℝ} (hS : IsOpen S) :
    IsOpen (BenBelgacemBennequin.thinDomain S ε) := by
  have hproj : Continuous (fun y : Sp 3 => (![y 0, y 1] : Sp 2)) := by fun_prop
  have hlast : Continuous (fun y : Sp 3 => |y 2|) := by fun_prop
  have hset : BenBelgacemBennequin.thinDomain S ε =
      (fun y : Sp 3 => (![y 0, y 1] : Sp 2)) ⁻¹' S ∩
        (fun y : Sp 3 => |y 2|) ⁻¹' Set.Iio (ε / 2) := by
    ext y
    simp [BenBelgacemBennequin.thinDomain, Set.mem_setOf_eq]
  rw [hset]
  exact hS.preimage hproj |>.inter (isOpen_Iio.preimage hlast)

/-- The layer energy can be evaluated on the ambient measurable representative
of the weak gradient, with no measurability assumption on `W ∘ grad`. -/
lemma thinEnergy_eq_measurableGrad {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hSo : IsOpen S) {ε : ℝ} {W : M33 → ℝ≥0∞}
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    BenBelgacemBennequin.thinEnergy W ε φ =
      ENNReal.ofReal ε⁻¹ * ∫⁻ y in BenBelgacemBennequin.thinDomain S ε,
        W (φ.measurableGrad y) := by
  unfold BenBelgacemBennequin.thinEnergy
  congr 1
  exact φ.lintegral_G_grad_eq_measurableGrad W (isOpen_thinDomain hSo)

/-- The fixed-layer energy likewise admits evaluation on the measurable
representative before applying the scaled-gradient map. -/
lemma energy3_eq_measurableGrad {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hSo : IsOpen S) {ε : ℝ} {W : M33 → ℝ≥0∞}
    (u : W1p 3 3 P (thin S)) :
    energy3 W ε u =
      ∫⁻ x in thin S, W (scaleGrad ε (u.measurableGrad x)) := by
  unfold energy3
  exact u.lintegral_G_grad_eq_measurableGrad
    (fun G => W (scaleGrad ε G)) (isOpen_thin hSo)

/-- The measurable representative of a physical gradient remains equal almost
everywhere after pullback to the reference layer. The measure-scaling formula
for `scaleThinCLM` transfers the exceptional null set. -/
lemma grad_eq_measurableGrad_scaleThin_ae {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    ∀ᵐ x ∂(volume.restrict (thin S)),
      φ.grad (scaleThinCLM ε x) = φ.measurableGrad (scaleThinCLM ε x) := by
  have hmap : ∀ᵐ y ∂Measure.map (scaleThinCLM ε) (volume.restrict (thin S)),
      φ.grad y = φ.measurableGrad y := by
    rw [map_scaleThinCLM_volume_restrict hS hε]
    exact Measure.ae_smul_measure φ.grad_ae_measurableGrad _
  exact (Measure.tendsto_ae_map (scaleThinCLM ε).continuous.aemeasurable).eventually hmap

/-- The measurable representative of the pulled-back gradient agrees almost
everywhere with the pullback of the physical measurable representative. -/
lemma pullbackThin_measurableGrad_ae {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    (W1p.pullbackThin hS hε φ).measurableGrad =ᵐ[volume.restrict (thin S)]
      fun x => (φ.measurableGrad (scaleThinCLM ε x)).comp (scaleThinCLM ε) := by
  have hu := (W1p.pullbackThin hS hε φ).grad_ae_measurableGrad
  have hφ := grad_eq_measurableGrad_scaleThin_ae hS hε φ
  filter_upwards [hu, hφ] with x hu hx
  rw [← hu, W1p.pullbackThin_grad]
  exact congrArg (fun G : M33 => G.comp (scaleThinCLM ε)) hx

/-- Exact physical-to-reference energy identity for a continuous integrand,
proved using measurable gradient representatives rather than requiring the
pointwise weak-gradient representative to be measurable. -/
lemma thinEnergy_eq_energy3_pullback_continuous {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hSo : IsOpen S) {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞}
    (hW : Continuous W)
    (φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε)) :
    BenBelgacemBennequin.thinEnergy W ε φ =
      energy3 W ε (W1p.pullbackThin hSo.measurableSet hε φ) := by
  have hG : Measurable (fun y => W (φ.measurableGrad y)) :=
    hW.measurable.comp φ.measurableGrad_measurable
  calc
    BenBelgacemBennequin.thinEnergy W ε φ =
        ENNReal.ofReal ε⁻¹ * ∫⁻ y in BenBelgacemBennequin.thinDomain S ε,
          W (φ.measurableGrad y) := thinEnergy_eq_measurableGrad hSo φ
    _ = ∫⁻ x in thin S,
        W (scaleGrad ε ((φ.measurableGrad (scaleThinCLM ε x)).comp
          (scaleThinCLM ε))) := thinEnergy_pullback_integral
            hSo.measurableSet hε hG
    _ = energy3 W ε (W1p.pullbackThin hSo.measurableSet hε φ) := by
      rw [energy3_eq_measurableGrad hSo]
      apply lintegral_congr_ae
      filter_upwards [pullbackThin_measurableGrad_ae hSo.measurableSet hε φ]
        with x hx
      exact congrArg (fun G : M33 => W (scaleGrad ε G)) hx.symm

/-- The inverse rescaling has the corresponding exact energy identity for a
continuous integrand, with no pointwise measurability premise on weak gradients. -/
lemma thinEnergy_eq_energy3_pushThin_continuous {P : ℝ≥0∞} {S : Set (Sp 2)}
    (hSo : IsOpen S) {ε : ℝ} (hε : 0 < ε) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (u : W1p 3 3 P (thin S)) :
    BenBelgacemBennequin.thinEnergy W ε (W1p.pushThin hSo.measurableSet hε u) =
      energy3 W ε u := by
  calc
    BenBelgacemBennequin.thinEnergy W ε (W1p.pushThin hSo.measurableSet hε u) =
        energy3 W ε (W1p.pullbackThin hSo.measurableSet hε
          (W1p.pushThin hSo.measurableSet hε u)) :=
      thinEnergy_eq_energy3_pullback_continuous hSo hε hW _
    _ = energy3 W ε u := by
      apply energy3_congr_grad_ae
      filter_upwards [] with x
      exact congrFun (W1p.pullbackThin_pushThin_grad hSo.measurableSet hε u) x

/-- The physical competitor selection needs only continuity of `W`: the energy
of `pushThin u` is transported using measurable gradient representatives. -/
lemma exists_physical_competitor_of_energyRed_lt_continuous {P : ℝ≥0∞}
    {S : Set (Sp 2)} (hSo : IsOpen S) {W : M33 → ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) (hW : Continuous W) {ψ : W1p 2 3 P S} {B : ℝ≥0∞}
    (h : energyRed W ε ψ < B) :
    ∃ φ : W1p 3 3 P (BenBelgacemBennequin.thinDomain S ε),
      BenBelgacemBennequin.avgFun ε φ =ᵐ[volume.restrict S] ψ.toFun ∧
        BenBelgacemBennequin.thinEnergy W ε φ < B := by
  obtain ⟨u, huavg, huenergy⟩ := exists_competitor_of_energyRed_lt h
  refine ⟨W1p.pushThin hSo.measurableSet hε u, ?_, ?_⟩
  · exact (avgFun_pushThin_eq_avg_ae hSo.measurableSet hε u).trans huavg
  · rw [thinEnergy_eq_energy3_pushThin_continuous hSo hε hW u]
    exact huenergy

/-- Pointwise reduced-energy bounds yield a sequence of physical competitors
under continuity alone, by applying the measurable-representative competitor
lemma at each index. -/
lemma exists_physical_path_of_energyRed_bounds_continuous {P : ℝ≥0∞}
    {S : Set (Sp 2)} (hSo : IsOpen S) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (v : ∀ n, W1p 2 3 P S) (B : ℕ → ℝ≥0∞)
    (hbound : ∀ n, energyRed W (ε n) (v n) < B n) :
    ∃ φ : ∀ n, W1p 3 3 P (BenBelgacemBennequin.thinDomain S (ε n)),
      ∀ n, BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] (v n).toFun ∧
        BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B n := by
  choose φ hφ using fun n =>
    exists_physical_competitor_of_energyRed_lt_continuous hSo (hε n) hW (hbound n)
  exact ⟨φ, hφ⟩

/-- A strict reduced-energy limsup bound yields a physical recovery on the full
sequence: use constant extensions on the finite prefix and measurable-gradient
energy transport on the tail. -/
lemma exists_physical_weak_recovery_of_limsup_energyRed_lt_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (B : ℝ≥0∞)
    (hweak : BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S v ψ)
    (hlim : limsup (fun n => energyRed W (ε n) (v n)) atTop < B) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      (∀ᶠ n in atTop,
        BenBelgacemBennequin.avgFun (ε n) (φ n) =ᵐ[volume.restrict S] (v n).toFun) ∧
      ∃ N, ∀ n, N ≤ n → BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B := by
  have htailRed : ∀ᶠ n in atTop, energyRed W (ε n) (v n) < B :=
    eventually_lt_of_limsup_lt hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htailRed
  obtain ⟨u₀, hu₀⟩ := exists_const_thickness_extension hp hSo hSb ψ
  have htail : ∀ n, N ≤ n → ∃ u : W1p 3 3 (ENNReal.ofReal p) (thin S),
      (∀ᵐ x ∂(volume.restrict S), avg u.toFun x = (v n).toFun x) ∧
        energy3 W (ε n) u < B := by
    intro n hn
    exact exists_competitor_of_energyRed_lt (hN n hn)
  choose u hu using htail
  let uout : ∀ n, W1p 3 3 (ENNReal.ofReal p) (thin S) :=
    fun n => if hn : N ≤ n then u n hn else u₀
  let physical : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)) :=
    fun n => W1p.pushThin hSo.measurableSet (hε n) (uout n)
  have hfun : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgFun (ε n) (physical n) =ᵐ[
        volume.restrict S] (v n).toFun := by
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp [physical, uout]
    rw [dif_pos hn]
    exact (avgFun_pushThin_eq_avg_ae hSo.measurableSet (hε n) (u n hn)).trans (hu n hn).1
  have hgrad : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgGrad (ε n) (physical n) =ᵐ[
        volume.restrict S] (v n).grad := by
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp [physical, uout]
    rw [dif_pos hn]
    let a := avgW1p hp hSo hSb (u n hn)
    have haFun : a.toFun =ᵐ[volume.restrict S] (v n).toFun := by
      exact (avgW1p_toFun_ae hp hSo hSb (u n hn)).trans (hu n hn).1
    have haGrad : a.grad =ᵐ[volume.restrict S] (v n).grad :=
      W1p.grad_ae_eq_of_toFun_ae_eq hp hSo hSb a (v n) haFun
    exact (avgGrad_pushThin_eq_avgW1p_grad_ae hp hSo hSb (hε n) (u n hn)).trans haGrad
  exact ⟨physical, avgWeakTendsto_of_ae_components physical ψ v hweak hfun hgrad,
    hfun, N, fun n hn => by
      dsimp [physical, uout]
      rw [dif_pos hn]
      rw [thinEnergy_eq_energy3_pushThin_continuous hSo (hε n) hW (u n hn)]
      exact (hu n hn).2⟩

/-- If the reduced recovery path converges strongly, the continuous-integrand
physical recovery has strongly convergent averages as well. -/
lemma exists_physical_strong_avg_of_limsup_energyRed_lt_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (v : ℕ → W1p 2 3 (ENNReal.ofReal p) S)
    (hv : Tendsto v atTop (𝓝 ψ))
    (hweak : BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) S v ψ)
    (B : ℝ≥0∞)
    (hlim : limsup (fun n => energyRed W (ε n) (v n)) atTop < B) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      ∃ N, ∀ n, N ≤ n → BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < B := by
  obtain ⟨φ, hAvg, hfun, N, hEnergy⟩ :=
    exists_physical_weak_recovery_of_limsup_energyRed_lt_continuous
      hp hSo hSb hW ε hε ψ v B hweak hlim
  have hgrad : ∀ᶠ n in atTop,
      BenBelgacemBennequin.avgGrad (ε n) (φ n) =ᵐ[volume.restrict S] (v n).grad := by
    filter_upwards [hfun] with n hfun_n
    let u : W1p 3 3 (ENNReal.ofReal p) (thin S) :=
      W1p.pullbackThin hSo.measurableSet (hε n) (φ n)
    let a : W1p 2 3 (ENNReal.ofReal p) S := avgW1p hp hSo hSb u
    have haFun : a.toFun =ᵐ[volume.restrict S] (v n).toFun :=
      (avgW1p_pullbackThin_toFun_ae hp hSo hSb (hε n) (φ n)).trans hfun_n
    have haGrad : a.grad =ᵐ[volume.restrict S] (v n).grad :=
      W1p.grad_ae_eq_of_toFun_ae_eq hp hSo hSb a (v n) haFun
    exact (avgW1p_pullbackThin_grad_ae hp hSo hSb (hε n) (φ n)).symm.trans haGrad
  exact ⟨φ, hAvg,
    strongLp_avg_of_ae_eq_reduced ψ v φ hv hfun, N, hEnergy⟩

/-- Theorem 3.2 recovery with a positive energy slack, now using only continuity
of `W` for the physical energy transport. -/
lemma theorem32_GammaPi_limsup_slack_strong_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδtop : δ ≠ ∞) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ + δ + δ + δ + δ := by
  obtain ⟨N, v, hv, hweak, hεle, hred⟩ :=
    exists_shifted_reduced_weak_recovery hq hp hSo hSb hcoer h32 ψ hfinite
      hεpos hε hδ hδtop
  let ε' : ℕ → ℝ := fun n => ε (n + N)
  have hε'pos : ∀ n, 0 < ε' n := fun n => hεpos (n + N)
  have hB3 : memEnergy W ψ + δ + δ + δ ≠ ∞ := by
    apply ENNReal.add_ne_top.2
    exact ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hfinite, hδtop⟩, hδtop⟩,
      hδtop⟩
  have hB4 : memEnergy W ψ + δ + δ + δ + δ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hB3, hδtop⟩
  have hgap : memEnergy W ψ + δ + δ + δ <
      memEnergy W ψ + δ + δ + δ + δ := ENNReal.lt_add_right hB3 hδ.ne'
  have hlimred : limsup (fun n => energyRed W (ε' n) (v n)) atTop ≤
      memEnergy W ψ + δ + δ + δ := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards with n
    exact (hred n).le
  have hlimred' : limsup (fun n => energyRed W (ε' n) (v n)) atTop <
      memEnergy W ψ + δ + δ + δ + δ := lt_of_le_of_lt hlimred hgap
  obtain ⟨φtail, hAvgtail, hStrongTail, M, hEtail⟩ :=
    exists_physical_strong_avg_of_limsup_energyRed_lt_continuous
      (le_of_lt hp) hSo hSb hW ε' hε'pos ψ v hv hweak
      (memEnergy W ψ + δ + δ + δ + δ) hlimred'
  obtain ⟨φ, hAvg, hStrong, hlim⟩ := extend_shifted_physical_strong_avg hp.le
    hSo hSb ε hεpos ψ N φtail hAvgtail hStrongTail
    (B := memEnergy W ψ + δ + δ + δ + δ) M (fun n hn => (hEtail n hn).le)
  exact ⟨φ, hAvg, hStrong, hlim⟩

/-- Γ-liminf without a pointwise measurability assumption on the weak-gradient
representatives: continuity of `W` and the measurable-representative energy
identity reduce it to Theorem 3.2 on the fixed layer. -/
lemma theorem32_GammaPi_liminf_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (hQ : BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) =
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ) :
    BenBelgacemBennequin.membraneEnergy
        (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ ≤
      liminf (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop := by
  have hEq : (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) =
      (fun n => energy3 W (ε n)
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))) := by
    funext n
    exact thinEnergy_eq_energy3_pullback_continuous hSo (hεpos n) hW (φ n)
  rw [hEq]
  calc
    BenBelgacemBennequin.membraneEnergy
        (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ =
        memEnergy W ψ := (memEnergy_eq_membraneEnergy_QW hQ ψ).symm
    _ ≤ liminf (fun n => energy3 W (ε n)
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))) atTop :=
      theorem32_energy3_liminf_of_avgWeak (p := p) (q := q) hp hSo hSb hSL
        hcoer h32 ψ hεpos hε φ hAvg

/-! Exact limsup recovery diagonal when the integrand is continuous. -/

lemma theorem32_GammaPi_recovery_exact_limsup_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ := by
  let η : ℕ → ℝ≥0∞ := fun k => (k + 1 : ℝ≥0∞)⁻¹
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    convert h using 1 <;> ext k <;> simp [η, Nat.cast_add]
  have hηpos (k : ℕ) : 0 < η k := by
    dsimp [η]
    exact ENNReal.inv_pos.mpr (by simp)
  have hηtop (k : ℕ) : η k ≠ ∞ := by
    dsimp [η]
    exact ENNReal.inv_ne_top.mpr (by simp)
  let δ : ℕ → ℝ≥0∞ := fun k => η k / 8
  have hδpos (k : ℕ) : 0 < δ k := by
    dsimp [δ]
    exact ENNReal.div_pos (ne_of_gt (hηpos k)) (by norm_num)
  have hδtop (k : ℕ) : δ k ≠ ∞ := by
    dsimp [δ]
    exact ENNReal.div_ne_top (hηtop k) (by norm_num)
  let slack : ℕ → ℝ≥0∞ := fun k => η k
  have hfour (k : ℕ) : δ k + δ k + δ k + δ k = η k / 2 := by
    have hsum : δ k + δ k + δ k + δ k = (4 : ℝ≥0∞) * δ k := by
      calc
        δ k + δ k + δ k + δ k = 2 * (2 * δ k) := by simp [two_mul, add_assoc]
        _ = (2 * 2) * δ k := by rw [← mul_assoc]
        _ = 4 * δ k := by norm_num
    rw [hsum]
    dsimp [δ]
    calc
      (4 : ℝ≥0∞) * (η k / 8) = (4 * η k) / 8 := by rw [mul_div_assoc]
      _ = (η k * 4) / 8 := by rw [mul_comm (4 : ℝ≥0∞) (η k)]
      _ = η k * (4 / 8) := by rw [mul_div_assoc]
      _ = η k / 2 := by
        have hc : (4 : ℝ≥0∞) / 8 = 1 / 2 :=
          (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
            (by norm_num)
        rw [hc]
        simp [div_eq_mul_inv]
  let candidate : ∀ k, ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      Tendsto (fun n => eLpNorm
        (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ + δ k + δ k + δ k + δ k := by
    intro k
    exact theorem32_GammaPi_limsup_slack_strong_continuous hq hp hSo hSb hW
      hcoer h32 ψ hfinite hεpos hε (hδpos k) (hδtop k)
  choose φk hAvgWeakk hStrongk hLimk using candidate
  have hErrEvent (k : ℕ) : ∀ᶠ n in atTop, eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φk k n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S) ≤ η k :=
    ENNReal.tendsto_nhds_zero.1 (hStrongk k) (η k) (hηpos k)
  have hEnergyEvent (k : ℕ) : ∀ᶠ n in atTop,
      BenBelgacemBennequin.thinEnergy W (ε n) (φk k n) < memEnergy W ψ + slack k := by
    have hBfinite : memEnergy W ψ + η k / 2 ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hfinite, ENNReal.div_ne_top (hηtop k) (by norm_num)⟩
    have hlimsmall : limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
        (φk k n)) atTop ≤ memEnergy W ψ + η k / 2 := by
      calc
        _ ≤ memEnergy W ψ + (δ k + δ k + δ k + δ k) := by
          simpa only [add_assoc] using hLimk k
        _ = memEnergy W ψ + η k / 2 := by rw [hfour k]
    have hlimlt : limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
        (φk k n)) atTop < memEnergy W ψ + slack k := by
      calc
        limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n)
          (φk k n)) atTop ≤ memEnergy W ψ + η k / 2 := hlimsmall
        _ < memEnergy W ψ + η k := by
          have hdiv : η k / 2 < η k := by
            rw [ENNReal.div_lt_iff (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
              (Or.inr (hηtop k))]
            calc
              η k < η k + η k := ENNReal.lt_add_right (hηtop k) (ne_of_gt (hηpos k))
              _ = η k * 2 := by rw [← two_mul, mul_comm]
          exact ENNReal.add_lt_add_left hfinite hdiv
        _ = memEnergy W ψ + slack k := by simp [slack]
    exact eventually_lt_of_limsup_lt hlimlt
  choose Nerr hNerr using fun k => Filter.eventually_atTop.1 (hErrEvent k)
  choose Nenergy hNenergy using fun k => Filter.eventually_atTop.1 (hEnergyEvent k)
  let N : ℕ → ℕ := fun k => max k (max (Nerr k) (Nenergy k))
  have hN : ∀ k, k ≤ N k := fun k => le_max_left _ _
  have hErr : ∀ k n, N k ≤ n → eLpNorm
      (BenBelgacemBennequin.avgFun (ε n) (φk k n) - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S) ≤ η k := by
    intro k n hn
    have hNk : Nerr k ≤ n := le_trans
      (le_trans (le_max_left (Nerr k) (Nenergy k))
        (le_max_right k (max (Nerr k) (Nenergy k)))) hn
    exact hNerr k n hNk
  have hEnergy : ∀ k n, N k ≤ n →
      BenBelgacemBennequin.thinEnergy W (ε n) (φk k n) ≤ memEnergy W ψ + slack k := by
    intro k n hn
    have hNk : Nenergy k ≤ n := le_trans
      (le_trans (le_max_right (Nerr k) (Nenergy k))
        (le_max_right k (max (Nerr k) (Nenergy k)))) hn
    exact le_of_lt (hNenergy k n hNk)
  have hslacklim : Tendsto slack atTop (𝓝 0) := by simpa [slack] using hηlim
  let φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)) :=
    fun n => φk (recoveryStage N n) n
  have hdiag := recovery_diagonal_bounds ψ (memEnergy W ψ)
    N hN φk η slack hηlim hslacklim hErr hEnergy
  exact ⟨φ, hdiag.1, hdiag.2⟩

/-- Coercivity bounds the averaged gradients along the continuous-integrand
exact recovery, using the measurable representative to identify energies. -/
lemma theorem32_GammaPi_recovery_eventual_avg_grad_bound_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)), ∃ N B,
      Tendsto (fun n => eLpNorm (BenBelgacemBennequin.avgFun (ε n) (φ n) - ψ.toFun)
        (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ ∧ B ≠ ∞ ∧ ∀ n, N ≤ n →
      eLpNorm ((avgW1p (le_of_lt hp) hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))).grad)
        (ENNReal.ofReal p) (volume.restrict S) ≤ B := by
  obtain ⟨φ, hStrong, hlim⟩ := theorem32_GammaPi_recovery_exact_limsup_continuous
    hq hp hSo hSb hW hcoer h32 ψ hfinite hεpos hε
  have hgap : memEnergy W ψ < memEnergy W ψ + 1 :=
    ENNReal.lt_add_right hfinite (by norm_num)
  have henergyEventually : ∀ᶠ n in atTop,
      BenBelgacemBennequin.thinEnergy W (ε n) (φ n) < memEnergy W ψ + 1 :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hgap)
  have hεEventually : ∀ᶠ n in atTop, ε n < 1 :=
    hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 henergyEventually
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hεEventually
  let N := max N₁ N₂
  obtain ⟨C, hC, hCW⟩ := hcoer
  have hden : 0 < ENNReal.ofReal (C / (2 : ℝ) ^ p) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  let B : ℝ≥0∞ :=
    ((memEnergy W ψ + 1) / ENNReal.ofReal (C / (2 : ℝ) ^ p)) ^ (1 / p)
  have hB : B ≠ ∞ := by
    dsimp [B]
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact ENNReal.div_ne_top
      (ENNReal.add_ne_top.2 ⟨hfinite, by simp⟩) hden.ne'
  refine ⟨φ, N, B, hStrong, hlim, hB, ?_⟩
  intro n hn
  have hεn : ε n ≤ 1 := (hN₂ n (le_trans (le_max_right N₁ N₂) hn)).le
  have hEn : BenBelgacemBennequin.thinEnergy W (ε n) (φ n) ≤ memEnergy W ψ + 1 :=
    (hN₁ n (le_trans (le_max_left N₁ N₂) hn)).le
  rw [thinEnergy_eq_energy3_pullback_continuous hSo (hεpos n) hW (φ n)] at hEn
  exact avgW1p_pullbackThin_grad_le_of_energy3 (le_of_lt hp) hC hCW hSo hSb
    (hεpos n) hεn (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n)) hEn

lemma theorem32_GammaPi_recovery_exact_AvgWeak_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ := by
  obtain ⟨φ, N, B, hStrong, hlim, hBtop, hB⟩ :=
    theorem32_GammaPi_recovery_eventual_avg_grad_bound_continuous
      hq hp hSo hSb hW hcoer h32 ψ hfinite hεpos hε
  let v : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun n =>
    if hn : N ≤ n then
      avgW1p (le_of_lt hp) hSo hSb
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))
    else ψ
  have hconv : Tendsto (fun n => eLpNorm ((v n).toFun - ψ.toFun)
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
    apply hStrong.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [v, dif_pos hn]
    apply eLpNorm_congr_ae
    filter_upwards [avgW1p_pullbackThin_toFun_ae
      (le_of_lt hp) hSo hSb (hεpos n) (φ n)] with x hx
    exact congrArg (fun f => f - ψ.toFun x) hx.symm
  have hψtop : eLpNorm ψ.grad (ENNReal.ofReal p) (volume.restrict S) ≠ ∞ :=
    ψ.memLp_grad.eLpNorm_ne_top
  let B' := max B (eLpNorm ψ.grad (ENNReal.ofReal p) (volume.restrict S))
  have hB'top : B' ≠ ∞ := by simp [B', hBtop, hψtop]
  have hB' : ∀ n, eLpNorm (v n).grad (ENNReal.ofReal p)
      (volume.restrict S) ≤ B' := by
    intro n
    by_cases hn : N ≤ n
    · simpa [v, hn, B'] using (hB n hn).trans (le_max_left _ _)
    · simp [v, hn, B']
  have hweak : Weak.W1pWeakTendsto q v ψ :=
    Weak.W1pWeakTendsto.of_strong_grad_bound hq (lt_trans (by norm_num) hp)
      hSo hSb hconv hB'top hB'
  have hAvgWeak : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ := by
    apply avgWeakTendsto_of_ae_components φ ψ v
      (Weak.citedW1pWeakTendsto_of_internal hweak)
    · filter_upwards [eventually_ge_atTop N] with n hn
      simpa [v, hn] using
        (avgW1p_pullbackThin_toFun_ae (le_of_lt hp) hSo hSb (hεpos n) (φ n)).symm
    · filter_upwards [eventually_ge_atTop N] with n hn
      simpa [v, hn] using
        (avgW1p_pullbackThin_grad_ae (le_of_lt hp) hSo hSb (hεpos n) (φ n)).symm
  exact ⟨φ, hAvgWeak, hlim⟩

/-- Theorem 3.2 implies the full Γ(π)-convergence statement for a continuous,
coercive density, once the membrane cell formula is identified with `QW`. -/
lemma theorem32_GammaPiConverges_continuous {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (hQ : BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) =
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W)) :
    BenBelgacemBennequin.GammaPiConverges (ENNReal.ofReal p) S W
      (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) := by
  intro ε hεpos hε
  constructor
  · intro ψ φ hAvg
    exact theorem32_GammaPi_liminf_continuous (p := p) (q := q)
      hp hSo hSb hSL hW hcoer h32 hQ
      ψ hεpos hε φ hAvg
  · intro ψ
    by_cases hfinite : memEnergy W ψ ≠ ∞
    · obtain ⟨φ, hAvg, hlim⟩ := theorem32_GammaPi_recovery_exact_AvgWeak_continuous
        hq hp hSo hSb hW hcoer h32 ψ hfinite hεpos hε
      refine ⟨φ, hAvg, ?_⟩
      calc
        limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
            memEnergy W ψ := hlim
        _ = BenBelgacemBennequin.membraneEnergy
            (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ :=
          memEnergy_eq_membraneEnergy_QW hQ ψ
    · obtain ⟨φ, hAvg⟩ := exists_constant_AvgWeakTendsto (p := p) hp.le hSo hSb ψ hεpos
      refine ⟨φ, hAvg, ?_⟩
      have htop : memEnergy W ψ = ∞ := by
        by_contra hne
        exact hfinite hne
      rw [← memEnergy_eq_membraneEnergy_QW hQ ψ, htop]
      exact le_top

end Det3D2D.Bridge
