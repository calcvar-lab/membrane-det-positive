import BenBelgacemBennequin.IntroWeakAffineShift
import BenBelgacemBennequin.ConcentrationLp

open MeasureTheory Filter
open Topology
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

set_option maxHeartbeats 2000000

/-- A matrix field whose zero extension tends strongly to zero on the restricted domain is
weakly null there. -/
theorem weakLpTendsto_zero_of_indicator_eLpNorm_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    {f : ℕ → Sp N → E}
    (hΩ : MeasurableSet Ω)
    (hMem : ∀ n, MemLp (f n) p (volume.restrict Ω))
    (hsmall : Tendsto (fun n => eLpNorm (Ω.indicator (f n)) p
      (volume.restrict Ω)) atTop (𝓝 0)) :
    WeakLpTendsto p Ω f 0 := by
  have hEq (n : ℕ) : (Ω.indicator (f n)) =ᵐ[volume.restrict Ω] f n := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simp [hx]
  have hsmall' : Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0) := by
    convert hsmall using 1
    funext n
    exact (eLpNorm_congr_ae (hEq n)).symm
  intro q ℓ hconj hℓ
  letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
  simpa using tendsto_integral_clm_apply_of_eLpNorm_zero hMem hsmall' hℓ

/-- Weak convergence transfers across a correction supported on a vanishing layer: if `fₙ ⇀ 0`
and the zero-extension of `gₙ - fₙ` tends strongly to zero in `Lᵖ(Ω)`, then `gₙ ⇀ 0`.
This is the interface for replacing finite-grid corrections by the global periodic corrector. -/
theorem weakLpTendsto_zero_of_vanishing_indicator_layer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    {f g : ℕ → Sp N → E}
    (hΩ : MeasurableSet Ω)
    (hfMem : ∀ n, MemLp (f n) p (volume.restrict Ω))
    (hgMem : ∀ n, MemLp (g n) p (volume.restrict Ω))
    (hfWeak : WeakLpTendsto p Ω f 0)
    (hsmall : Tendsto (fun n => eLpNorm (Ω.indicator (fun x => g n x - f n x)) p
      (volume.restrict Ω)) atTop (𝓝 0)) :
    WeakLpTendsto p Ω g 0 := by
  have hdiffMem (n : ℕ) : MemLp (fun x => g n x - f n x) p (volume.restrict Ω) :=
    (hgMem n).sub (hfMem n)
  have hdiffWeak : WeakLpTendsto p Ω (fun n x => g n x - f n x) 0 :=
    weakLpTendsto_zero_of_indicator_eLpNorm_zero hΩ hdiffMem hsmall
  have hsum := weakLpTendsto_add_of_zero hfMem hdiffMem hfWeak hdiffWeak
  have hEq : (fun n x => f n x + (g n x - f n x)) = g := by
    funext n x
    abel
  simpa only [hEq] using hsum

/-- If two globally Lipschitz maps have equal derivatives on the interior grid cells, their
zero-extended gradient difference tends to zero in `Lᵖ` when the uncovered part of a bounded
domain has vanishing measure. -/
theorem tendsto_eLpNorm_indicator_fderiv_diff_of_vanishing_layer
    {m N : ℕ} {r : ℝ} (hr : 1 < r) {Ω : Set (Sp N)}
    (A : ℕ → Set (Sp N))
    (hAmeas : ∀ n, MeasurableSet (A n))
    (hAvol : Tendsto (fun n => volume (A n)) atTop (𝓝 0))
    {U : ℕ → Set (Sp N)}
    (hA : ∀ n, A n = Ω \ U n)
    {f g : ℕ → Sp N → Tgt m} {K : ℝ≥0}
    (hf : ∀ n, LipschitzWith K (f n)) (hg : ∀ n, LipschitzWith K (g n))
    (heq : ∀ n x, x ∈ U n → fderiv ℝ (f n) x = fderiv ℝ (g n) x) :
    Tendsto (fun n => eLpNorm
      (Ω.indicator (fun x => fderiv ℝ (f n) x) -
       Ω.indicator (fun x => fderiv ℝ (g n) x)) (ENNReal.ofReal r)
      (volume.restrict Ω))
      atTop (𝓝 0) := by
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : p ≠ ⊤ := by simp [p]
  have hpPos : 0 < p.toReal := by
    dsimp [p]
    rw [ENNReal.toReal_ofReal (le_of_lt (lt_trans zero_lt_one hr))]
    exact lt_trans zero_lt_one hr
  have hbound (n : ℕ) (x : Sp N) :
      ‖Ω.indicator (fun x => fderiv ℝ (f n) x) x -
        Ω.indicator (fun x => fderiv ℝ (g n) x) x‖ ≤ 2 * (K : ℝ) := by
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx]
      calc
        ‖fderiv ℝ (f n) x - fderiv ℝ (g n) x‖ ≤
            ‖fderiv ℝ (f n) x‖ + ‖fderiv ℝ (g n) x‖ := norm_sub_le _ _
        _ ≤ (K : ℝ) + (K : ℝ) := by
          exact add_le_add
            (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hf n))
            (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hg n))
        _ = 2 * (K : ℝ) := by ring
    · simp [hx]
  have hsupp (n : ℕ) : Function.support
      (Ω.indicator (fun x => fderiv ℝ (f n) x) -
       Ω.indicator (fun x => fderiv ℝ (g n) x)) ⊆ A n := by
    intro x hx
    change (Ω.indicator (fun x => fderiv ℝ (f n) x) x -
      Ω.indicator (fun x => fderiv ℝ (g n) x) x) ≠ 0 at hx
    by_contra hxA
    by_cases hxΩ : x ∈ Ω
    · have hxU : x ∈ U n := by
        by_contra hxU
        apply hxA
        rw [hA n]
        exact ⟨hxΩ, hxU⟩
      apply hx
      simp [hxΩ, heq n x hxU]
    · apply hx
      simp [hxΩ]
  have hAsub (n : ℕ) : A n ⊆ Ω := by
    rw [hA n]
    exact Set.sdiff_subset
  have hAvolRestr : Tendsto (fun n => (volume.restrict Ω) (A n)) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hAvol
    filter_upwards [] with n
    rw [Measure.restrict_apply (hAmeas n)]
    congr 1
    exact (Set.inter_eq_left.mpr (hAsub n)).symm
  exact tendsto_eLpNorm_sub_zero_of_difference_support (μ := volume.restrict Ω)
    hp hpPos hAvolRestr
    (mul_nonneg (by norm_num) (K.2)) hAmeas hbound hsupp

/-- The full periodic corrector is the weak limit of its finite-grid truncations. The truncations
have weakly null gradients; on the interior grid cells they agree with the global periodic map,
and the gradient discrepancy is confined to the vanishing boundary layer. -/
theorem exists_periodicGrid_recovery_sequence_weakW1p
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)}
    (hr : 1 < r) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (hM0 : 0 ≤ M) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, g n = periodicGridCopySum
        (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ)))
        (1 / ((n : ℝ) + 1)) ∧ LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, ‖g n x‖ ≤ (1 / ((n : ℝ) + 1)) * M) ∧
      ∃ v : W1p N m (ENNReal.ofReal r) Ω,
        WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
        v.toFun = Homogenization.affineMap 0 F 0 ∧ v.grad = fun _ => F := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by dsimp [p]; exact ENNReal.ofReal_ne_top
  letI : Fact (1 ≤ p) := ⟨le_of_lt hp⟩
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let c : Sp N := fun _ => (1 / 2 : ℝ)
  let ψ : Sp N → Tgt m := fun y => φ (y + c)
  have hshift : ∀ y, y + c ∈ unitCube N ↔ y ∈ cube 1 (0 : Sp N) := by
    intro y
    rw [unitCube_eq_cube_one_center]
    simp only [Homogenization.cube, Set.mem_pi]
    constructor <;> intro h i
    · have hi := h i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.add_apply] at hi ⊢
      constructor <;> linarith
    · have hi := h i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.add_apply] at hi ⊢
      constructor <;> linarith
  have hc : LipschitzWith 1 (fun y : Sp N => y + c) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [dist_add_right]
  have hψLip : LipschitzWith K ψ := by
    simpa only [Function.comp_def, ψ, mul_one] using hK.comp hc
  have hψzero : ∀ y ∉ cube 1 (0 : Sp N), ψ y = 0 := by
    intro y hy
    apply hzero
    intro h
    exact hy ((hshift y).1 h)
  have hψ : ψ ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)) :=
    ⟨⟨K, hψLip⟩, hψzero⟩
  have hMψ : ∀ y, ‖ψ y‖ ≤ M := fun y => hM (y + c)
  let Wzero : Mat m N → ℝ≥0∞ := fun _ => 0
  have hcell0 : (∫⁻ y in unitCube N, Wzero (F + fderiv ℝ φ y)) ≠ ⊤ := by
    simp [Wzero]
  have hF0 : Wzero F ≠ ⊤ := by simp [Wzero]
  obtain ⟨uF, gF, hFLip, hFfun, hFgrad, hFout, hFbound, hFLocal, hFZero,
      ⟨vF, hFweak, hvFfun, hvFgrad⟩, _⟩ :=
    exists_finiteGrid_recovery_sequence_weakW1p_energy
      hr hΩo hΩb Wzero F φ hK hzero M hM hM0 hcell0 hF0
  have hFmem (n : ℕ) : MemLp (fderiv ℝ (gF n)) p (volume.restrict Ω) :=
    memLp_fderiv_of_lipschitz_bounded_domain hΩb (hFLip n)
  have hconstF : MemLp (fun _ : Sp N => F) p (volume.restrict Ω) := memLp_const F
  have hFweakGradSum : WeakLpTendsto p Ω
      (fun n x => F + fderiv ℝ (gF n) x) (fun _ => F) := by
    simpa [p, hFgrad, hvFgrad] using hFweak.2
  have hFweakGrad : WeakLpTendsto p Ω (fun n x => fderiv ℝ (gF n) x) 0 := by
    exact weakLpTendsto_sub_const_of_const hconstF hFmem hFweakGradSum
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n => ε n * M) atTop (𝓝 0) := by
      simpa [mul_comm] using hεlim.const_mul M
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul
  have hex (n : ℕ) : ∃ g : Sp N → Tgt m, ∃ u : W1p N m p Ω,
      g = periodicGridCopySum ψ (ε n) ∧ LipschitzWith K g ∧
      (∀ x, ‖g x‖ ≤ ε n * M) ∧
      u.toFun = Homogenization.affineMap 0 F 0 + g ∧
      u.grad = fun x => F + fderiv ℝ g x :=
    exists_periodicGrid_W1p_perturbation hΩo hΩb F ψ hψLip hψzero M hMψ (hε n)
  choose gP uP hPperiodic hPLip hPbound hPfun hPgrad using hex
  have hPMem (n : ℕ) : MemLp (fderiv ℝ (gP n)) p (volume.restrict Ω) :=
    memLp_fderiv_of_lipschitz_bounded_domain hΩb (hPLip n)
  have hPfunMem (n : ℕ) : MemLp (gP n) p (volume.restrict Ω) := by
    letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    apply MemLp.of_le_mul (c := ε n * M) (memLp_const (1 : ℝ))
      (hPLip n).continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa [ε] using hPbound n x
  have hPsmall : Tendsto (fun n => eLpNorm (gP n) p (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_glued_amplitude (μ := volume.restrict Ω) p gP ε M hscale
      (fun n => Filter.Eventually.of_forall (hPbound n))
  have hPweakFun : WeakLpTendsto p Ω gP 0 :=
    weakLpTendsto_zero_of_eLpNorm_zero hPfunMem hPsmall
  let U (n : ℕ) : Set (Sp N) := ⋃ z ∈
      (Homogenization.finite_gridCells (hε n) hΩb).toFinset, gridCell (ε n) z
  let A (n : ℕ) : Set (Sp N) := Ω \ U n
  have hAmeas (n : ℕ) : MeasurableSet (A n) := by
    have hUopen : IsOpen (U n) := by
      change IsOpen (⋃ z ∈ (Homogenization.finite_gridCells (hε n) hΩb).toFinset,
        gridCell (ε n) z)
      exact isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_cube _ _
    exact hΩo.measurableSet.diff hUopen.measurableSet
  have hAvol : Tendsto (fun n => volume (A n)) atTop (𝓝 0) := by
    change Tendsto (fun n => volume (Set.diff Ω (U n))) atTop (𝓝 0)
    simpa [U, ε] using volume_finiteGridCells_complement_tendsto_zero
      (N := N) hΩo hΩb
  have hderivEq (n : ℕ) (x : Sp N) (hx : x ∈ U n) :
      fderiv ℝ (gF n) x = fderiv ℝ (gP n) x := by
    change x ∈ ⋃ z ∈ (Homogenization.finite_gridCells (hε n) hΩb).toFinset,
      gridCell (ε n) z at hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    have hnear : gF n =ᶠ[𝓝 x] gP n := by
      filter_upwards [(isOpen_cube (ε n)
        (ε n • Homogenization.zcast z)).mem_nhds hxz] with y hy
      calc
        gF n y = Homogenization.zcopy ψ (ε n)
            (ε n • Homogenization.zcast z) y := hFLocal n z hz y hy
        _ = periodicGridCopySum ψ (ε n) y :=
          (periodicGridCopySum_eq_copy hψLip hψzero (hε n) z hy).symm
        _ = gP n y := (congrFun (hPperiodic n) y).symm
    exact hnear.fderiv_eq
  have hlayer := tendsto_eLpNorm_indicator_fderiv_diff_of_vanishing_layer hr A
    hAmeas hAvol (fun n => rfl) hFLip hPLip hderivEq
  have hNormEq (n : ℕ) : eLpNorm
      (Ω.indicator (fun x => fderiv ℝ (gP n) x - fderiv ℝ (gF n) x)) p
      (volume.restrict Ω) = eLpNorm
      (Ω.indicator (fun x => fderiv ℝ (gF n) x) -
        Ω.indicator (fun x => fderiv ℝ (gP n) x)) p (volume.restrict Ω) := by
    have hfun : Ω.indicator (fun x => fderiv ℝ (gP n) x - fderiv ℝ (gF n) x) =
        -(Ω.indicator (fun x => fderiv ℝ (gF n) x) -
          Ω.indicator (fun x => fderiv ℝ (gP n) x)) := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hfun, eLpNorm_neg]
  have hsmallDiff : Tendsto (fun n => eLpNorm
      (Ω.indicator (fun x => fderiv ℝ (gP n) x - fderiv ℝ (gF n) x)) p
      (volume.restrict Ω)) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hlayer
    filter_upwards [] with n
    exact (hNormEq n).symm
  have hweakPderiv : WeakLpTendsto p Ω (fun n x => fderiv ℝ (gP n) x) 0 :=
    weakLpTendsto_zero_of_vanishing_indicator_layer hΩo.measurableSet hFmem hPMem
      hFweakGrad hsmallDiff
  have hweakPgrad : WeakLpTendsto p Ω (fun n x => F + fderiv ℝ (gP n) x)
      (fun _ => F) :=
    weakLpTendsto_add_const_of_zero hconstF hPMem hweakPderiv
  have hzLip : LipschitzWith (0 : ℝ≥0) (fun _ : Sp N => (0 : Tgt m)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp
  obtain ⟨v, hvFun, hvGrad⟩ :=
    exists_W1p_affine_add_lipschitz (p := p) hΩo hΩb 0 F 0 (fun _ => 0) hzLip
  have hvFun' : v.toFun = Homogenization.affineMap 0 F 0 := by
    calc
      v.toFun = Homogenization.affineMap 0 F 0 + (fun _ => 0) := hvFun
      _ = Homogenization.affineMap 0 F 0 := by ext x; simp
  have hvGrad' : v.grad = fun _ => F := by simpa using hvGrad
  have hweakFun : WeakLpTendsto p Ω (fun n x => (uP n).toFun x) v.toFun := by
    have hconstFun : MemLp (Homogenization.affineMap 0 F 0) p
        (volume.restrict Ω) := Homogenization.memLp_affineMap hΩb 0 F 0 p
    have hsum := weakLpTendsto_add_const_of_zero hconstFun hPfunMem hPweakFun
    simpa [hPfun, hvFun'] using hsum
  have hweakGrad : WeakLpTendsto p Ω (fun n x => (uP n).grad x) v.grad := by
    simpa [hPgrad, hvGrad'] using hweakPgrad
  exact ⟨uP, gP, (fun n => ⟨hPperiodic n, hPLip n⟩), hPfun, hPgrad,
    (fun n x => hPbound n x), ⟨v, ⟨hweakFun, hweakGrad⟩, hvFun', hvGrad'⟩⟩
end

end BenBelgacemBennequin
