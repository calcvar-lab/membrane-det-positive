import BenBelgacemBennequin.IntroCondNess
import BenBelgacemBennequin.IntroAff0Compact
import BenBelgacemBennequin.IntroRelaxation
import Homogenization.Step3

/-!
# Dacorogna's relaxation formula

The lower bound for the weak relaxation follows from Acerbi–Fusco applied to `QW`; the upper
bound is a recovery-sequence theorem. Both inputs are named explicitly here. The cell formula
regularity needed to identify `QW` and `ZW` is supplied by the preceding chapter-1 interface.
-/

open MeasureTheory Filter
open Topology
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-! ### Finite patch gluing for the recovery construction -/

/-- A finite sum of globally Lipschitz correctors is globally Lipschitz. -/
theorem exists_lipschitz_finite_sum {ι : Type*} [Fintype ι]
    (g : ι → Sp N → Tgt m) (K : ι → ℝ≥0)
    (hK : ∀ i, LipschitzWith (K i) (g i)) :
    ∃ Ksum : ℝ≥0, LipschitzWith Ksum (∑ i, g i) := by
  classical
  exact ⟨∑ i, K i, Homogenization.lipschitzWith_sum Finset.univ hK⟩

/-- Correctors supported in pairwise disjoint patches reduce to the active corrector on each
patch. This is the pointwise identity used to identify the glued gradient with its local affine
recovery gradient. -/
theorem sum_eq_corrector_on_patch {ι : Type*} [Fintype ι] {U : ι → Set (Sp N)}
    (hUd : Pairwise fun i j => Disjoint (U i) (U j))
    (g : ι → Sp N → Tgt m) (hzero : ∀ i x, x ∉ U i → g i x = 0)
    {i : ι} {x : Sp N} (hx : x ∈ U i) :
    (∑ j, g j) x = g i x := by
  classical
  rw [Finset.sum_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply hzero j x
    intro hxj
    exact (hUd hji).le_bot ⟨hxj, hx⟩
  · simp

/-- The finite glued corrector vanishes away from the union of the patches. -/
theorem sum_eq_zero_off_patches {ι : Type*} [Fintype ι] {U : ι → Set (Sp N)}
    (g : ι → Sp N → Tgt m) (hzero : ∀ i x, x ∉ U i → g i x = 0)
    {x : Sp N} (hx : x ∉ ⋃ i, U i) :
    (∑ i, g i) x = 0 := by
  classical
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact hzero i x (fun hi => hx (Set.mem_iUnion.2 ⟨i, hi⟩))

/-- Adding a finite family of Lipschitz patch correctors to an arbitrary `W¹ᵖ` map gives a
`W¹ᵖ` competitor, with the expected pointwise function and gradient fields. -/
theorem exists_W1p_add_finite_lipschitz_sum {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (u : W1p N m p Ω) (g : ι → Sp N → Tgt m) (K : ι → ℝ≥0)
    (hK : ∀ i, LipschitzWith (K i) (g i)) :
    ∃ w : W1p N m p Ω,
      w.toFun = u.toFun + ∑ i, g i ∧
      w.grad = u.grad + fderiv ℝ (∑ i, g i) := by
  classical
  obtain ⟨Ks, hKs⟩ := exists_lipschitz_finite_sum g K hK
  exact ⟨u.addLip hΩo hΩb (∑ i, g i) hKs, rfl, rfl⟩

/-- A bounded quadratic moment prevents the reciprocal-square energy from tending to zero.
This is the quantitative obstruction behind the missing lower-coercivity hypothesis in
`DacorognaWeakRecovery`: for a probability measure, `∫ (1 + f²)⁻¹ ≥ 1 - ∫ f²`. -/
theorem integral_inv_one_add_sq_ge_one_sub_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hInv : Integrable (fun x => (1 + (f x) ^ 2)⁻¹) μ)
    (hSq : Integrable (fun x => (f x) ^ 2) μ) :
    1 - ∫ x, (f x) ^ 2 ∂μ ≤ ∫ x, (1 + (f x) ^ 2)⁻¹ ∂μ := by
  have hpoint : ∀ x, 1 - (f x) ^ 2 ≤ (1 + (f x) ^ 2)⁻¹ := by
    intro x
    have hd : 0 < 1 + (f x) ^ 2 := by positivity
    rw [← one_div]
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg ((f x) ^ 2)]
  calc
    1 - ∫ x, (f x) ^ 2 ∂μ = ∫ x, (1 - (f x) ^ 2) ∂μ := by
      rw [integral_sub (integrable_const 1) hSq, integral_const]
      simp [Measure.real_def]
    _ ≤ ∫ x, (1 + (f x) ^ 2)⁻¹ ∂μ :=
      integral_mono (integrable_const 1 |>.sub hSq) hInv hpoint

/-- Scaled form of the reciprocal-square bound. If the quadratic moment of `f` is at most `C`,
choosing `R² > C` gives a uniform positive lower bound for the energy with integrand
`t ↦ (1 + (t/R)²)⁻¹`. -/
theorem integral_scaled_inv_one_add_sq_lower_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {R : ℝ} (hR : R ≠ 0)
    (hInv : Integrable (fun x => (1 + (f x / R) ^ 2)⁻¹) μ)
    (hSq : Integrable (fun x => (f x) ^ 2) μ) :
    1 - R⁻¹ ^ 2 * ∫ x, (f x) ^ 2 ∂μ ≤
      ∫ x, (1 + (f x / R) ^ 2)⁻¹ ∂μ := by
  have hscaled : Integrable (fun x => (f x / R) ^ 2) μ := by
    have hmul := hSq.const_mul (R⁻¹ ^ 2)
    convert hmul using 1 <;> ext x <;> field_simp [hR]
  have hbase := integral_inv_one_add_sq_ge_one_sub_integral_sq hInv hscaled
  have hscaledIntegral : ∫ x, (f x / R) ^ 2 ∂μ = R⁻¹ ^ 2 * ∫ x, (f x) ^ 2 ∂μ := by
    rw [show (fun x => (f x / R) ^ 2) = fun x => R⁻¹ ^ 2 * (f x) ^ 2 by
      funext x; field_simp [hR]]
    rw [integral_const_mul]
  rw [hscaledIntegral] at hbase
  exact hbase

/-- A strict version of the preceding estimate: under a uniform second-moment bound below
`R²`, the reciprocal-square energies have a positive lower bound. -/
theorem integral_scaled_inv_one_add_sq_pos_of_moment_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hCR : C < R ^ 2)
    (hInv : Integrable (fun x => (1 + (f x / R) ^ 2)⁻¹) μ)
    (hSq : Integrable (fun x => (f x) ^ 2) μ)
    (hMom : ∫ x, (f x) ^ 2 ∂μ ≤ C) :
    0 < ∫ x, (1 + (f x / R) ^ 2)⁻¹ ∂μ := by
  have h := integral_scaled_inv_one_add_sq_lower_bound (f := f) (R := R)
    (ne_of_gt hR) hInv hSq
  have hmoment0 : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  have hfactor : 0 ≤ R⁻¹ ^ 2 := sq_nonneg _
  have hsmall : R⁻¹ ^ 2 * C < 1 := by
    have hmul := mul_lt_mul_of_pos_left hCR (sq_pos_of_pos hR)
    have heq : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp [ne_of_gt hR]
    nlinarith
  have hbound : R⁻¹ ^ 2 * ∫ x, (f x) ^ 2 ∂μ ≤ R⁻¹ ^ 2 * C :=
    mul_le_mul_of_nonneg_left hMom hfactor
  linarith

/-- A sequence with uniformly bounded quadratic moments cannot have its reciprocal-square
energies tend to zero. This is the exact compactness obstruction used against the recovery target
for an integrand that approaches zero only at infinite gradients. -/
theorem not_tendsto_zero_integral_scaled_inv_one_add_sq_of_uniform_moment
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hCR : C < R ^ 2)
    (f : ℕ → α → ℝ)
    (hInv : ∀ n, Integrable (fun x => (1 + (f n x / R) ^ 2)⁻¹) μ)
    (hSq : ∀ n, Integrable (fun x => (f n x) ^ 2) μ)
    (hMom : ∀ n, ∫ x, (f n x) ^ 2 ∂μ ≤ C) :
    ¬ Tendsto (fun n => ∫ x, (1 + (f n x / R) ^ 2)⁻¹ ∂μ) atTop (𝓝 0) := by
  let δ : ℝ := 1 - R⁻¹ ^ 2 * C
  have hRne : R ≠ 0 := ne_of_gt hR
  have hsmall : R⁻¹ ^ 2 * C < 1 := by
    have hmul := mul_lt_mul_of_pos_left hCR (sq_pos_of_pos hR)
    have heq : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp [hRne]
    nlinarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδle (n : ℕ) : δ ≤ ∫ x, (1 + (f n x / R) ^ 2)⁻¹ ∂μ := by
    have hscaled := integral_scaled_inv_one_add_sq_lower_bound (f := f n) (R := R)
      hRne (hInv n) (hSq n)
    have hnonneg : 0 ≤ ∫ x, (f n x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg (f n x)
    have hfactor : 0 ≤ R⁻¹ ^ 2 := sq_nonneg _
    have hbound : R⁻¹ ^ 2 * ∫ x, (f n x) ^ 2 ∂μ ≤ R⁻¹ ^ 2 * C :=
      mul_le_mul_of_nonneg_left (hMom n) hfactor
    dsimp [δ]
    linarith
  intro ht
  have hevent : ∀ᶠ n : ℕ in atTop,
      (∫ x, (1 + (f n x / R) ^ 2)⁻¹ ∂μ) < δ :=
    ht.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, hn⟩ := hevent.exists
  exact (not_lt_of_ge (hδle n)) hn

/-- Recovery-sequence half of Dacorogna's theorem for the weak `W¹ᵖ` relaxation. -/
def DacorognaWeakRecovery : Prop :=
  ∀ (m N : ℕ) (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞),
    GoodDomain Ω → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) → HasGrowth p W →
    IsCoercive p W → ∀ v : W1p N m (ENNReal.ofReal p) Ω,
      ∃ u : ℕ → W1p N m (ENNReal.ofReal p) Ω,
        WeakW1pTendsto (ENNReal.ofReal p) Ω u v ∧
        Tendsto (fun n => energy W (u n)) atTop
          (𝓝 (∫⁻ x in Ω, QW W (v.grad x)))

/-- Coercivity controls the `p`-moment of the gradients by the energy. This is the bound
needed to keep diagonal recovery sequences in a bounded subset of `W¹ᵖ`. -/
theorem coercivity_lintegral_gradient_le_energy
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hcoer : IsCoercive p W) (u : W1p N m (ENNReal.ofReal p) Ω) :
    ∃ C : ℝ, 0 < C ∧
      (∫⁻ x in Ω, ENNReal.ofReal (C * matrixFrobeniusNorm (u.grad x) ^ p)) ≤
        energy W u := by
  obtain ⟨C, hC, hpoint⟩ := hcoer
  refine ⟨C, hC, ?_⟩
  unfold energy
  apply lintegral_mono
  intro x
  exact hpoint (u.grad x)

/-- A uniform energy bound and coercivity give a uniform `p`-moment bound on the gradients of
the whole sequence. This is the compactness estimate used when selecting a diagonal recovery
sequence. -/
theorem coercivity_uniform_gradient_moment_of_energy_bound
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hcoer : IsCoercive p W) {u : ℕ → W1p N m (ENNReal.ofReal p) Ω}
    {B : ℝ≥0∞} (henergy : ∀ n, energy W (u n) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (∫⁻ x in Ω, ENNReal.ofReal (C * matrixFrobeniusNorm ((u n).grad x) ^ p)) ≤ B := by
  obtain ⟨C, hC, hpoint⟩ := hcoer
  refine ⟨C, hC, fun n => ?_⟩
  calc
    (∫⁻ x in Ω, ENNReal.ofReal (C * matrixFrobeniusNorm ((u n).grad x) ^ p))
        ≤ energy W (u n) := by
          unfold energy
          apply lintegral_mono
          intro x
          exact hpoint ((u n).grad x)
    _ ≤ B := henergy n

/-- A finite limit of nonnegative energies gives one finite bound on every sufficiently late
term. This is the tail form needed when a recovery sequence is only controlled asymptotically. -/
theorem energy_eventually_le_of_tendsto_finite
    {E : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hE : Tendsto E atTop (𝓝 L)) (hL : L ≠ ⊤) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ n in atTop, E n ≤ B := by
  let B := L + 1
  have hBL : L < B := by
    dsimp [B]
    exact ENNReal.lt_add_right hL (by norm_num)
  have hB : B ≠ ⊤ := by
    dsimp [B]
    exact ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩
  have hIio : Set.Iio B ∈ 𝓝 L := Iio_mem_nhds hBL
  refine ⟨B, hB, ?_⟩
  filter_upwards [hE.eventually hIio] with n hn
  exact hn.le

/-- Along any finite-energy-limit sequence, coercivity bounds the gradient `p`-moments
uniformly on a tail. The scalar constant is the same coercivity constant for the whole tail. -/
theorem coercivity_uniform_gradient_moment_eventually_of_energy_tendsto
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hcoer : IsCoercive p W) {u : ℕ → W1p N m (ENNReal.ofReal p) Ω}
    {L : ℝ≥0∞} (henergy : Tendsto (fun n => energy W (u n)) atTop (𝓝 L))
    (hL : L ≠ ⊤) :
    ∃ C : ℝ, ∃ B : ℝ≥0∞, 0 < C ∧ B ≠ ⊤ ∧
      ∀ᶠ n in atTop,
        (∫⁻ x in Ω, ENNReal.ofReal
          (C * matrixFrobeniusNorm ((u n).grad x) ^ p)) ≤ B := by
  obtain ⟨B, hB, hEevent⟩ := energy_eventually_le_of_tendsto_finite henergy hL
  obtain ⟨C, hC, hpoint⟩ := hcoer
  refine ⟨C, B, hC, hB, ?_⟩
  filter_upwards [hEevent] with n hEn
  calc
    (∫⁻ x in Ω, ENNReal.ofReal
        (C * matrixFrobeniusNorm ((u n).grad x) ^ p))
        ≤ energy W (u n) := by
          unfold energy
          apply lintegral_mono
          intro x
          exact hpoint ((u n).grad x)
    _ ≤ B := hEn

/-- The operator norm on `Mat` is controlled by a fixed multiple of the article's Frobenius norm.
This finite-dimensional norm comparison turns the coercivity estimate into an `Lᵖ` bound for
the gradient fields used in weak compactness. -/
theorem exists_operator_norm_le_frobenius
    {m N : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Mat m N,
      ‖ξ‖ ≤ C * matrixFrobeniusNorm ξ := by
  set e := matCoordEquiv m N
  refine ⟨‖(e.symm : (Fin m × Fin N → ℝ) →L[ℝ] Mat m N)‖ + 1,
    by positivity, fun ξ => ?_⟩
  have h1 : ‖e ξ‖ ≤ matrixFrobeniusNorm ξ := by
    refine (pi_norm_le_iff_of_nonneg (by unfold matrixFrobeniusNorm; positivity)).2 fun ij => ?_
    exact PiLp.norm_apply_le (WithLp.toLp 2 (e ξ)) ij
  have hF : 0 ≤ matrixFrobeniusNorm ξ := by
    unfold matrixFrobeniusNorm
    positivity
  calc
    ‖ξ‖ = ‖(e.symm : (Fin m × Fin N → ℝ) →L[ℝ] Mat m N) (e ξ)‖ := by simp
    _ ≤ ‖(e.symm : (Fin m × Fin N → ℝ) →L[ℝ] Mat m N)‖ * ‖e ξ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(e.symm : (Fin m × Fin N → ℝ) →L[ℝ] Mat m N)‖ *
        matrixFrobeniusNorm ξ := by gcongr
    _ ≤ _ := by nlinarith

/-- Convert a bound on the `p`-moment of the norm into the corresponding `Lᵖ` seminorm bound.
This is the numerical step used after the coercivity estimate on gradients. -/
theorem eLpNorm_le_of_lintegral_enorm_rpow_bound
    {α E : Type*} [MeasureSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → E} {B : ℝ≥0∞}
    (hB : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ B) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ B ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_le_rpow hB (by positivity)

/-- Remove a positive scalar from a scaled real `p`-moment. This is the precise coercivity
estimate needed before applying the `eLpNorm` conversion lemma above. -/
theorem lintegral_enorm_rpow_le_div_of_scaled_real_moment
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p C : ℝ}
    (hp : 0 < p) (hC : 0 < C) {f : α → ℝ} {B : ℝ≥0∞}
    (hmeas : Measurable (fun x => ‖f x‖ₑ ^ p))
    (hB : ∫⁻ x, ENNReal.ofReal (C * ‖f x‖ ^ p) ∂μ ≤ B) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ B / ENNReal.ofReal C := by
  let c : ℝ≥0∞ := ENNReal.ofReal C
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpoint (x : α) :
      ENNReal.ofReal (C * ‖f x‖ ^ p) = c * (‖f x‖ₑ ^ p) := by
    rw [ENNReal.ofReal_mul hC.le]
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) hp.le]
    change ENNReal.ofReal C * ENNReal.ofReal ‖f x‖ ^ p =
      ENNReal.ofReal C * ‖f x‖ₑ ^ p
    have hnorm : ‖f x‖ₑ = ENNReal.ofReal ‖f x‖ := by
      simpa [Real.norm_eq_abs] using
        (Real.enorm_eq_ofReal (r := |f x|) (abs_nonneg (f x)))
    rw [hnorm]
  have hscale : c * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤ B := by
    calc
      c * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) =
          ∫⁻ x, c * (‖f x‖ₑ ^ p) ∂μ := by
            symm
            exact lintegral_const_mul c hmeas
      _ = ∫⁻ x, ENNReal.ofReal (C * ‖f x‖ ^ p) ∂μ := by
        apply lintegral_congr
        intro x
        exact (hpoint x).symm
      _ ≤ B := hB
  by_contra hnot
  have hlt : B / c < ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := lt_of_not_ge hnot
  have hmul : B / c * c < (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) * c :=
    (ENNReal.mul_left_strictMono hc0 hctop) hlt
  have hcancel : B / c * c = B := ENNReal.div_mul_cancel hc0 hctop
  rw [hcancel] at hmul
  exact (not_lt_of_ge (by simpa [mul_comm] using hscale)) hmul

/-- A bounded energy sequence has a uniform `Lᵖ` bound on the article's Frobenius gradient
norm. The measurability premise is explicit so this estimate can be reused for arbitrary
representatives of the Sobolev gradient. -/
theorem coercivity_eLpNorm_frobenius_gradient_bound
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hp : 0 < p) (hcoer : IsCoercive p W)
    (u : W1p N m (ENNReal.ofReal p) Ω) {B : ℝ≥0∞}
    (henergy : energy W u ≤ B)
    (hmeas : Measurable (fun x : Sp N =>
      ‖matrixFrobeniusNorm (u.grad x)‖ₑ ^ p)) :
    ∃ C : ℝ, 0 < C ∧
      eLpNorm (fun x : Sp N => matrixFrobeniusNorm (u.grad x))
        (ENNReal.ofReal p) (volume.restrict Ω) ≤
        (B / ENNReal.ofReal C) ^ (1 / p) := by
  obtain ⟨C, hC, hmoment⟩ := coercivity_lintegral_gradient_le_energy hcoer u
  have hmomentB :
      (∫⁻ x in Ω, ENNReal.ofReal
        (C * matrixFrobeniusNorm (u.grad x) ^ p)) ≤ B :=
    hmoment.trans henergy
  have hfrob_nonneg (x : Sp N) :
      0 ≤ matrixFrobeniusNorm (u.grad x) := by
    unfold matrixFrobeniusNorm
    positivity
  have hmomentB' :
      (∫⁻ x in Ω, ENNReal.ofReal
        (C * ‖matrixFrobeniusNorm (u.grad x)‖ ^ p)) ≤ B := by
    simpa only [Real.norm_of_nonneg (hfrob_nonneg _)] using hmomentB
  have hscaled :
      (∫⁻ x in Ω,
        ‖matrixFrobeniusNorm (u.grad x)‖ₑ ^ p) ≤ B / ENNReal.ofReal C :=
    lintegral_enorm_rpow_le_div_of_scaled_real_moment hp hC hmeas hmomentB'
  refine ⟨C, hC, ?_⟩
  have hLp := eLpNorm_le_of_lintegral_enorm_rpow_bound hp hscaled
  simpa [ENNReal.toReal_ofReal hp.le] using hLp

/-- The same estimate needs no extra measurability premise: use the measurable representative
of the weak gradient carried by `W1p`, then transfer the `eLpNorm` bound back almost everywhere
to the original representative. -/
theorem coercivity_eLpNorm_frobenius_gradient_bound_of_W1p
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hp : 0 < p) (hcoer : IsCoercive p W)
    (u : W1p N m (ENNReal.ofReal p) Ω) {B : ℝ≥0∞}
    (henergy : energy W u ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      eLpNorm (fun x : Sp N => matrixFrobeniusNorm (u.grad x))
        (ENNReal.ofReal p) (volume.restrict Ω) ≤
        (B / ENNReal.ofReal C) ^ (1 / p) := by
  let g : Sp N → Mat m N := u.withMeasurableGrad.grad
  have hgmeas : Measurable g := by
    simpa [g] using u.measurable_withMeasurableGrad_grad
  have hcont : Continuous (matrixFrobeniusNorm (m := m) (N := N)) := by
    unfold matrixFrobeniusNorm
    fun_prop
  have hmeas : Measurable (fun x : Sp N =>
      ‖matrixFrobeniusNorm (g x)‖ₑ ^ p) := by
    exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (continuous_enorm.measurable.comp (hcont.measurable.comp hgmeas))
  have hgradAE : u.grad =ᵐ[volume.restrict Ω] g := by
    change u.grad =ᵐ[volume.restrict Ω] u.measurableGrad
    exact u.grad_ae_measurableGrad
  have henergy' : energy W u.withMeasurableGrad ≤ B := by
    have hE : energy W u.withMeasurableGrad = energy W u := by
      unfold energy
      apply lintegral_congr_ae
      filter_upwards [hgradAE] with x hx
      have hx' : u.grad x = u.withMeasurableGrad.grad x := by simpa [g] using hx
      rw [← hx']
    exact hE ▸ henergy
  obtain ⟨C, hC, hmoment⟩ :=
    coercivity_lintegral_gradient_le_energy hcoer u.withMeasurableGrad
  have hmomentB :
      (∫⁻ x in Ω, ENNReal.ofReal
        (C * matrixFrobeniusNorm (g x) ^ p)) ≤ B := by
    simpa [g] using hmoment.trans henergy'
  have hfrob_nonneg (x : Sp N) : 0 ≤ matrixFrobeniusNorm (g x) := by
    unfold matrixFrobeniusNorm
    positivity
  have hmomentB' :
      (∫⁻ x in Ω, ENNReal.ofReal
        (C * ‖matrixFrobeniusNorm (g x)‖ ^ p)) ≤ B := by
    simpa only [Real.norm_of_nonneg (hfrob_nonneg _)] using hmomentB
  have hscaled :
      (∫⁻ x in Ω, ‖matrixFrobeniusNorm (g x)‖ₑ ^ p) ≤ B / ENNReal.ofReal C :=
    lintegral_enorm_rpow_le_div_of_scaled_real_moment hp hC hmeas hmomentB'
  have hLp := eLpNorm_le_of_lintegral_enorm_rpow_bound hp hscaled
  have hLp' : eLpNorm (fun x : Sp N => matrixFrobeniusNorm (g x))
      (ENNReal.ofReal p) (volume.restrict Ω) ≤ (B / ENNReal.ofReal C) ^ (1 / p) := by
    simpa [ENNReal.toReal_ofReal hp.le] using hLp
  refine ⟨C, hC, ?_⟩
  apply (eLpNorm_congr_ae ?_).trans_le hLp'
  filter_upwards [hgradAE] with x hx
  have hx' : u.grad x = u.withMeasurableGrad.grad x := by simpa [g] using hx
  exact congrArg matrixFrobeniusNorm hx'

/-- Coercivity gives a bound in the ambient matrix norm used by the `W1p` weak topology as
well. The finite-dimensional Frobenius/operator norm comparison transfers the preceding scalar
estimate to the actual gradient field. -/
theorem coercivity_eLpNorm_operator_gradient_bound_of_W1p
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hp : 0 < p) (hcoer : IsCoercive p W)
    (u : W1p N m (ENNReal.ofReal p) Ω) {B : ℝ≥0∞}
    (henergy : energy W u ≤ B) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal K * (B / ENNReal.ofReal C) ^ (1 / p) := by
  obtain ⟨C, hC, hFrob⟩ :=
    coercivity_eLpNorm_frobenius_gradient_bound_of_W1p hp hcoer u henergy
  obtain ⟨K, hK, hcompare⟩ := exists_operator_norm_le_frobenius (m := m) (N := N)
  have hpoint : ∀ᵐ x ∂(volume.restrict Ω),
      ‖u.grad x‖ ≤ K * ‖matrixFrobeniusNorm (u.grad x)‖ := by
    filter_upwards [] with x
    have hfrob : 0 ≤ matrixFrobeniusNorm (u.grad x) := by
      unfold matrixFrobeniusNorm
      positivity
    simpa [Real.norm_of_nonneg hfrob] using hcompare (u.grad x)
  have hnorm := MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    hpoint (ENNReal.ofReal p)
  refine ⟨C, K, hC, hK, ?_⟩
  calc
    eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal K * eLpNorm
          (fun x : Sp N => matrixFrobeniusNorm (u.grad x))
          (ENNReal.ofReal p) (volume.restrict Ω) := hnorm
    _ ≤ ENNReal.ofReal K * (B / ENNReal.ofReal C) ^ (1 / p) := by
      exact mul_le_mul_of_nonneg_left hFrob (by positivity)

/-- A common energy bound and the fixed coercivity constant give one common `Lᵖ` bound for the
gradients of an entire sequence of Sobolev maps. -/
theorem coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hp : 0 < p) (hcoer : IsCoercive p W)
    {u : ℕ → W1p N m (ENNReal.ofReal p) Ω} {B : ℝ≥0∞}
    (henergy : ∀ n, energy W (u n) ≤ B) (hB : B ≠ ⊤) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n,
      eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ L := by
  obtain ⟨C, hC, hmoment⟩ :=
    coercivity_uniform_gradient_moment_of_energy_bound hcoer henergy
  obtain ⟨K, hK, hcompare⟩ := exists_operator_norm_le_frobenius (m := m) (N := N)
  let L : ℝ≥0∞ := ENNReal.ofReal K * (B / ENNReal.ofReal C) ^ (1 / p)
  have hden : B / ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.div_ne_top hB (ENNReal.ofReal_pos.mpr hC).ne'
  have hrpow : (B / ENNReal.ofReal C) ^ (1 / p) ≠ ⊤ := by
    intro hh
    rcases (ENNReal.rpow_eq_top_iff.mp hh) with hneg | hpos
    · exact (not_lt_of_ge (le_of_lt (one_div_pos.mpr hp))) hneg.2
    · exact hden hpos.1
  have hLtop : L ≠ ⊤ := by
    dsimp [L]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrpow
  refine ⟨L, hLtop, fun n => ?_⟩
  let g : Sp N → Mat m N := (u n).withMeasurableGrad.grad
  have hgmeas : Measurable g := by
    simpa [g] using (u n).measurable_withMeasurableGrad_grad
  have hgradAE : (u n).grad =ᵐ[volume.restrict Ω] g := by
    change (u n).grad =ᵐ[volume.restrict Ω] (u n).measurableGrad
    exact (u n).grad_ae_measurableGrad
  have hcont : Continuous (matrixFrobeniusNorm (m := m) (N := N)) := by
    unfold matrixFrobeniusNorm
    fun_prop
  have hmeas : Measurable (fun x : Sp N =>
      ‖matrixFrobeniusNorm (g x)‖ₑ ^ p) := by
    exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (continuous_enorm.measurable.comp (hcont.measurable.comp hgmeas))
  have hmomentG : (∫⁻ x in Ω, ENNReal.ofReal
      (C * matrixFrobeniusNorm (g x) ^ p)) ≤ B := by
    calc
      (∫⁻ x in Ω, ENNReal.ofReal
          (C * matrixFrobeniusNorm (g x) ^ p)) =
          (∫⁻ x in Ω, ENNReal.ofReal
            (C * matrixFrobeniusNorm ((u n).grad x) ^ p)) := by
              apply lintegral_congr_ae
              filter_upwards [hgradAE] with x hx
              exact congrArg (fun A : Mat m N => ENNReal.ofReal
                (C * matrixFrobeniusNorm A ^ p)) hx.symm
      _ ≤ B := hmoment n
  have hfrobNonneg (x : Sp N) : 0 ≤ matrixFrobeniusNorm (g x) := by
    unfold matrixFrobeniusNorm
    positivity
  have hmomentG' : (∫⁻ x in Ω, ENNReal.ofReal
      (C * ‖matrixFrobeniusNorm (g x)‖ ^ p)) ≤ B := by
    simpa only [Real.norm_of_nonneg (hfrobNonneg _)] using hmomentG
  have hscaled : (∫⁻ x in Ω, ‖matrixFrobeniusNorm (g x)‖ₑ ^ p) ≤
      B / ENNReal.ofReal C :=
    lintegral_enorm_rpow_le_div_of_scaled_real_moment hp hC hmeas hmomentG'
  have hFrobLp : eLpNorm (fun x : Sp N => matrixFrobeniusNorm (g x))
      (ENNReal.ofReal p) (volume.restrict Ω) ≤
        (B / ENNReal.ofReal C) ^ (1 / p) := by
    have hh := eLpNorm_le_of_lintegral_enorm_rpow_bound hp hscaled
    simpa [ENNReal.toReal_ofReal hp.le] using hh
  have hFrobLp' : eLpNorm (fun x : Sp N => matrixFrobeniusNorm ((u n).grad x))
      (ENNReal.ofReal p) (volume.restrict Ω) ≤
        (B / ENNReal.ofReal C) ^ (1 / p) := by
    apply (eLpNorm_congr_ae ?_).trans_le hFrobLp
    filter_upwards [hgradAE] with x hx
    exact congrArg matrixFrobeniusNorm hx
  have hpoint : ∀ᵐ x ∂(volume.restrict Ω),
      ‖(u n).grad x‖ ≤ K * ‖matrixFrobeniusNorm ((u n).grad x)‖ := by
    filter_upwards [] with x
    have hfrob : 0 ≤ matrixFrobeniusNorm ((u n).grad x) := by
      unfold matrixFrobeniusNorm
      positivity
    simpa [Real.norm_of_nonneg hfrob] using hcompare ((u n).grad x)
  have hnorm := MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    hpoint (ENNReal.ofReal p)
  change eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ L
  calc
    eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal K * eLpNorm
          (fun x : Sp N => matrixFrobeniusNorm ((u n).grad x))
          (ENNReal.ofReal p) (volume.restrict Ω) := hnorm
    _ ≤ L := by
      dsimp [L]
      exact mul_le_mul_of_nonneg_left hFrobLp' (by positivity)

/-- Distributional convergence of gradients from a vanishing amplitude remains valid when the
Lipschitz constants of the correctors vary with the diagonal stage. The local integration-by-parts
argument only needs each individual corrector to be Lipschitz; a uniform gradient bound is used
later to extend the conclusion to all dual `Lᵠ` tests. -/
theorem tendsto_integral_smul_fderiv_of_glued_amplitude_varyingLipschitz
    {m N : ℕ} {p : ℝ} (hp : 1 ≤ p) {g : ℕ → Sp N → Tgt m}
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n))
    (b : ℕ → ℝ) (hb : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0))
    (hbound : ∀ n x, ‖g n x‖ ≤ b n)
    {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψcs : HasCompactSupport ψ)
    (v : Sp N) :
    Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v) atTop (𝓝 0) := by
  let c : Sp N → ℝ := fun x => fderiv ℝ ψ x v
  have hc : Continuous c := by
    exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hccs : HasCompactSupport c := hψcs.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨r, hr⟩ := hccs.isCompact.isBounded.subset_closedBall (0 : Sp N)
  let B : Set (Sp N) := Metric.closedBall (0 : Sp N) r
  have hsupport : ∀ y, c y ≠ 0 → y ∈ B := by
    intro y hy
    exact hr (subset_tsupport c (by simpa [Function.support] using hy))
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let μ : Measure (Sp N) := volume.restrict B
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hsmallμ : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound (μ := μ) (ENNReal.ofReal p) g b hb
      (fun n => Filter.Eventually.of_forall (hbound n))
  let gB : ℕ → Sp N → Tgt m := fun n => B.indicator (g n)
  have hb0 (n : ℕ) : 0 ≤ b n := le_trans (norm_nonneg (g n 0)) (hbound n 0)
  have hmem (n : ℕ) : MemLp (gB n) (ENNReal.ofReal p) volume := by
    obtain ⟨K, hK⟩ := hLip n
    rw [memLp_indicator_iff_restrict hBmeas]
    apply MemLp.of_le_mul (c := b n) (memLp_const (1 : ℝ)) hK.continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hbound n x
  have hsmall : Tendsto
      (fun n => eLpNorm (gB n) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsmallμ
    filter_upwards [] with n
    rw [show eLpNorm (gB n) (ENNReal.ofReal p) volume =
      eLpNorm (g n) (ENNReal.ofReal p) (volume.restrict B) by
        exact eLpNorm_indicator_eq_eLpNorm_restrict hBmeas]
  have hzero : MemLp (fun _ : Sp N => (0 : Tgt m)) (ENNReal.ofReal p) volume := MemLp.zero
  have hsmallDiff : Tendsto
      (fun n => eLpNorm (gB n - (fun _ : Sp N => (0 : Tgt m)))
        (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsmall
    filter_upwards [] with n
    congr 1
    ext x
    simp
  have hI : Tendsto (fun n => ∫ x, c x • gB n x) atTop (𝓝 0) := by
    have h := Homogenization.tendsto_integral_smul_of_eLpNorm hp hc hsupport hmem hzero hsmallDiff
    simpa using h
  have hI' : Tendsto (fun n => ∫ x, c x • g n x) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hI
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : c x = 0
    · simp [hx]
    · have hxB : x ∈ B := hsupport x hx
      simp [gB, hxB]
  have hIBP (n : ℕ) : (∫ x, c x • g n x) =
      -(∫ x, ψ x • fderiv ℝ (g n) x v) := by
    obtain ⟨K, hK⟩ := hLip n
    have hw := hK.hasWeakGrad (Set.univ : Set (Sp N)) ψ hψ hψcs
      (Set.subset_univ _) v
    simpa only [c] using hw
  have hneg : Tendsto (fun n => -(∫ x, c x • g n x)) atTop (𝓝 0) := by
    simpa using hI'.neg
  apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hneg
  filter_upwards [] with n
  rw [hIBP n]
  simp

/-- The same distributional convergence holds against smooth compactly supported matrix fields
when the Lipschitz constants of the correctors vary with the sequence index. The finite matrix
basis reduces the claim to the scalar integration-by-parts estimate above. -/
theorem tendsto_integral_smooth_matrixField_of_varyingLipschitz_distributional_gradient
    {m N : ℕ} {g : ℕ → Sp N → Tgt m}
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n))
    (hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
        atTop (𝓝 0))
    (Ψ : Sp N → Mat m N →L[ℝ] ℝ)
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΨcs : HasCompactSupport Ψ) :
    (∀ n, Integrable (fun x => Ψ x (fderiv ℝ (g n) x))) ∧
      Tendsto (fun n => ∫ x, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
  classical
  let out : Fin m → Tgt m →L[ℝ] ℝ := ContinuousLinearMap.proj
  let c : Fin m × Fin N → Sp N → ℝ := fun ij x =>
    Ψ x (Homogenization.rankOne (Pi.single ij.1 (1 : ℝ))
      (Pi.single ij.2 (1 : ℝ)))
  have hc (ij : Fin m × Fin N) : ContDiff ℝ (⊤ : ℕ∞) (c ij) := by
    dsimp [c]
    exact hΨ.clm_apply contDiff_const
  have hccs (ij : Fin m × Fin N) : HasCompactSupport (c ij) := by
    dsimp [c]
    exact hΨcs.comp_left
      (g := fun L : Mat m N →L[ℝ] ℝ =>
        L (Homogenization.rankOne (Pi.single ij.1 (1 : ℝ))
          (Pi.single ij.2 (1 : ℝ)))) (by simp)
  have htermInt (n : ℕ) (ij : Fin m × Fin N) :
      Integrable (fun x => c ij x * (out ij.1)
        (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ)))) := by
    obtain ⟨K, hK⟩ := hLip n
    obtain ⟨Cψ, hCψ⟩ := (hc ij).continuous.bounded_above_of_compact_support (hccs ij)
    let evalOut : Tgt m →L[ℝ] ℝ := out ij.1
    change Integrable (fun x => c ij x * evalOut
      (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) )
    have hvec : Integrable (fun x => c ij x •
        fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) := by
      rw [← memLp_one_iff_integrable]
      refine ((hccs ij).smul_right
        (f' := fun y => fderiv ℝ (g n) y (Pi.single ij.2 (1 : ℝ)))).memLp_of_bound ?_
        (Cψ * (K * ‖(Pi.single ij.2 (1 : ℝ) : Sp N)‖)) ?_
      · exact (hc ij).continuous.aestronglyMeasurable.smul
          ((measurable_fderiv_apply_const ℝ (g n)
            (Pi.single ij.2 (1 : ℝ))).aestronglyMeasurable)
      · filter_upwards [] with x
        change ‖c ij x • fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul (hCψ x)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right
              (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _)))
          (norm_nonneg _) ((norm_nonneg _).trans (hCψ x))
    have hcomp := evalOut.integrable_comp hvec
    simpa [evalOut, smul_eq_mul, map_smul] using hcomp
  have hterm (ij : Fin m × Fin N) : Tendsto
      (fun n => ∫ x, c ij x * (out ij.1)
        (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ)))) atTop (𝓝 0) := by
    have hs := hDist (c ij) (hc ij) (hccs ij) (Pi.single ij.2 (1 : ℝ))
    have hcL : Tendsto
        (fun n => (out ij.1) (∫ x, c ij x •
          fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ)))) atTop (𝓝 0) := by
      change Tendsto ((out ij.1) ∘ fun n =>
        ∫ x, c ij x • fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) atTop (𝓝 0)
      simpa only [map_zero] using
        ((out ij.1).continuous.tendsto (0 : Tgt m)).comp hs
    have heq (n : ℕ) : (out ij.1) (∫ x, c ij x •
        fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) =
        ∫ x, c ij x * (out ij.1) (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) := by
      have hvec : Integrable (fun x => c ij x •
          fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) := by
        obtain ⟨K, hK⟩ := hLip n
        obtain ⟨Cψ, hCψ⟩ := (hc ij).continuous.bounded_above_of_compact_support (hccs ij)
        rw [← memLp_one_iff_integrable]
        refine ((hccs ij).smul_right
          (f' := fun y => fderiv ℝ (g n) y (Pi.single ij.2 (1 : ℝ)))).memLp_of_bound ?_
          (Cψ * (K * ‖(Pi.single ij.2 (1 : ℝ) : Sp N)‖)) ?_
        · exact (hc ij).continuous.aestronglyMeasurable.smul
            ((measurable_fderiv_apply_const ℝ (g n)
              (Pi.single ij.2 (1 : ℝ))).aestronglyMeasurable)
        · filter_upwards [] with x
          change ‖c ij x • fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))‖ ≤ _
          rw [norm_smul]
          exact mul_le_mul (hCψ x)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right
                (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _)))
            (norm_nonneg _) ((norm_nonneg _).trans (hCψ x))
      calc
        (out ij.1) (∫ x, c ij x • fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) =
            ∫ x, (out ij.1) (c ij x • fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) :=
          ((out ij.1).integral_comp_comm hvec).symm
        _ = ∫ x, c ij x * (out ij.1)
            (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact map_smul (out ij.1) (c ij x)
            (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ)))
    exact hcL.congr' (Filter.Eventually.of_forall fun n => heq n)
  have hpoint (n : ℕ) (x : Sp N) : Ψ x (fderiv ℝ (g n) x) =
      ∑ ij : Fin m × Fin N, c ij x * (out ij.1)
        (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) := by
    rw [clm_apply_eq_sum_rankOne_coords]
    apply Finset.sum_congr rfl
    intro ij hij
    rcases ij with ⟨i, j⟩
    rw [Homogenization.matCoordEquiv_apply]
    simp [c, out, ContinuousLinearMap.proj_apply, mul_comm]
  have hsum (n : ℕ) : ∫ x, Ψ x (fderiv ℝ (g n) x) =
      ∑ ij : Fin m × Fin N, ∫ x, c ij x * (out ij.1)
        (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ))) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (hpoint n))]
    exact integral_finset_sum Finset.univ (fun ij hij => htermInt n ij)
  have hsumT : Tendsto
      (fun n => ∑ ij : Fin m × Fin N, ∫ x, c ij x * (out ij.1)
        (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun ij hij => hterm ij)
  have hInt (n : ℕ) : Integrable (fun x => Ψ x (fderiv ℝ (g n) x)) := by
    have hs : Integrable (fun x => ∑ ij : Fin m × Fin N,
        c ij x * (out ij.1) (fderiv ℝ (g n) x (Pi.single ij.2 (1 : ℝ)))) :=
      integrable_finset_sum Finset.univ (fun ij hij => htermInt n ij)
    exact hs.congr (Filter.Eventually.of_forall fun x => (hpoint n x).symm)
  exact ⟨hInt, hsumT.congr' (Filter.Eventually.of_forall fun n => (hsum n).symm)⟩

set_option maxHeartbeats 1000000

/-- Uniform `Lᵖ` bounds upgrade convergence against smooth compactly supported tests to weak
`Lᵖ` convergence. This formulation is convenient for diagonal recovery sequences: the
Lipschitz constants may vary, provided the resulting gradients have one common `Lᵖ` bound. -/
theorem weakLpTendsto_of_distributional_tests_of_uniform_bound
    {m N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hp : 1 < p) (hpTop : p ≠ ⊤)
    {f : ℕ → Sp N → Mat m N}
    (hMem : ∀ n, MemLp (f n) p (volume.restrict Ω))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hBound : ∀ n,
      eLpNorm (f n) p (volume.restrict Ω) ≤ B)
    (hDist : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x (f n x)) atTop (𝓝 0)) :
    WeakLpTendsto p Ω f 0 := by
  classical
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  intro q ℓ hconj hℓ
  have hHolder : ENNReal.HolderConjugate p q := by
    rw [ENNReal.HolderConjugate, ENNReal.holderTriple_iff]
    simpa [add_comm] using hconj
  have hq1 : 1 ≤ q := by
    letI : ENNReal.HolderConjugate q p := hHolder.symm
    exact ENNReal.HolderConjugate.one_le q p
  have hqTop : q ≠ ⊤ := by
    rw [hHolder.conj_eq]
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact ENNReal.one_ne_top
    · apply ENNReal.inv_ne_top.mpr
      exact ne_of_gt (tsub_pos_of_lt hp)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε / (4 * (B.toReal + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Ψ, hΨ, hΨcs, happrox⟩ :=
    exists_contDiff_compactSupport_eLp_approx hΩo hΩb hq1 hqTop hℓ hδ
  let diffTest : Sp N → Mat m N →L[ℝ] ℝ := fun x => ℓ x - Ψ x
  have hdiffEq : diffTest = ℓ - Ψ := by funext x; rfl
  have hdiffAEMeas : AEStronglyMeasurable diffTest μ :=
    hℓ.aestronglyMeasurable.sub hΨ.continuous.aestronglyMeasurable
  have hdiffMem : MemLp diffTest q μ := by
    refine ⟨hdiffAEMeas, ?_⟩
    rw [hdiffEq]
    simpa [μ] using lt_trans happrox ENNReal.ofReal_lt_top
  have hΨmem : MemLp Ψ q μ := by
    have hsub := hℓ.sub hdiffMem
    have heq : ℓ - diffTest = Ψ := by ext x; simp [diffTest]
    rw [heq] at hsub
    exact hsub
  have hSmooth : Tendsto (fun n => ∫ x in Ω, Ψ x (f n x)) atTop (𝓝 0) :=
    hDist Ψ hΨ hΨcs
  have hSmoothEvent : ∀ᶠ n in atTop,
      dist (∫ x in Ω, Ψ x (f n x)) 0 < ε / 2 :=
    (Metric.tendsto_nhds.1 hSmooth) (ε / 2) (by linarith)
  have hδB : δ * B.toReal < ε / 2 := by
    have hB0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hratio : B.toReal / (4 * (B.toReal + 1)) < (1 : ℝ) / 4 := by
      rw [div_lt_iff₀ (by positivity : 0 < 4 * (B.toReal + 1))]
      nlinarith
    calc
      δ * B.toReal = ε * (B.toReal / (4 * (B.toReal + 1)) : ℝ) := by
        dsimp [δ]; ring
      _ < ε * ((1 : ℝ) / 4) := mul_lt_mul_of_pos_left hratio hε
      _ < ε / 2 := by nlinarith
  filter_upwards [hSmoothEvent] with n hSm
  let I : ℝ := ∫ x in Ω, ℓ x (f n x)
  let J : ℝ := ∫ x in Ω, Ψ x (f n x)
  let E : ℝ := ∫ x in Ω, diffTest x (f n x)
  have hsplit : I = J + E := by
    dsimp [I, J, E, diffTest]
    have hIntJ : Integrable (fun x => Ψ x (f n x)) μ := by
      letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
      have hprod : MemLp (fun x => Ψ x (f n x)) 1 μ := by
        refine MemLp.of_bilin (fun L : (Mat m N →L[ℝ] ℝ) =>
          fun z : Mat m N => L z) 1 hΨmem (hMem n)
          ((ContinuousLinearMap.id ℝ (Mat m N →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
            hΨmem.1 (hMem n).1) ?_
        filter_upwards [] with x
        have hx := (Ψ x).le_opNorm (f n x)
        rw [one_mul]
        exact_mod_cast hx
      exact memLp_one_iff_integrable.mp hprod
    have hIntL : Integrable (fun x => ℓ x (f n x)) μ := by
      letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
      have hprod : MemLp (fun x => ℓ x (f n x)) 1 μ := by
        refine MemLp.of_bilin (fun L : (Mat m N →L[ℝ] ℝ) =>
          fun z : Mat m N => L z) 1 hℓ (hMem n)
          ((ContinuousLinearMap.id ℝ (Mat m N →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
            hℓ.1 (hMem n).1) ?_
        filter_upwards [] with x
        have hx := (ℓ x).le_opNorm (f n x)
        rw [one_mul]
        exact_mod_cast hx
      exact memLp_one_iff_integrable.mp hprod
    rw [show (fun x => diffTest x (f n x)) =
      fun x => ℓ x (f n x) - Ψ x (f n x) by funext x; simp [diffTest]]
    have hsubEq : E = I - J := by
      dsimp [E, I, J, diffTest]
      rw [show (fun x => (ℓ x - Ψ x) (f n x)) =
        fun x => ℓ x (f n x) - Ψ x (f n x) by funext x; simp]
      exact integral_sub hIntL hIntJ
    change I = J + E
    rw [hsubEq]
    ring
  have hErrBound : edist E 0 ≤ eLpNorm diffTest q μ * eLpNorm (f n) p μ := by
    dsimp [E]
    exact edist_integral_clm_apply_le_eLpNorm_mul (hMem n) hdiffMem
  have hApproxEN : eLpNorm diffTest q μ < ENNReal.ofReal δ := by
    rw [hdiffEq]
    simpa [μ] using happrox
  have hErrBound' : edist E 0 ≤ ENNReal.ofReal δ * B := by
    calc
      edist E 0 ≤ eLpNorm diffTest q μ * eLpNorm (f n) p μ := hErrBound
      _ ≤ ENNReal.ofReal δ * B := mul_le_mul hApproxEN.le (hBound n) (by simp) (by simp)
  have hprod : ENNReal.ofReal δ * B = ENNReal.ofReal (δ * B.toReal) := by
    have hBrep : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
    calc
      ENNReal.ofReal δ * B = ENNReal.ofReal δ * ENNReal.ofReal B.toReal :=
        congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal δ * z) hBrep
      _ = ENNReal.ofReal (δ * B.toReal) := (ENNReal.ofReal_mul hδ.le).symm
  have hErrBoundReal : edist E 0 ≤ ENNReal.ofReal (δ * B.toReal) := by
    rw [← hprod]
    exact hErrBound'
  have hdistE : dist E 0 ≤ δ * B.toReal := by
    have hEd : ENNReal.ofReal (dist E 0) ≤ ENNReal.ofReal (δ * B.toReal) := by
      simpa [edist_dist] using hErrBoundReal
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ.le ENNReal.toReal_nonneg)).mp hEd
  have hdist : dist I 0 < ε := by
    have htriangle : dist I 0 ≤ dist J 0 + dist E 0 := by
      rw [hsplit]
      calc
        dist (J + E) 0 ≤ dist (J + E) J + dist J 0 := dist_triangle _ _ _
        _ = dist E 0 + dist J 0 := by simp [dist_add_left, dist_comm]
        _ = dist J 0 + dist E 0 := add_comm _ _
    have hSm' : dist J 0 < ε / 2 := by simpa [J] using hSm
    linarith
  simpa [I] using hdist

/-- The supremum defining `QW` preserves quasiconvexity: each admissible minorant satisfies
the cell inequality, and its values on the perturbed gradients are bounded by `QW`. -/
theorem QW_isQuasiconvex (W : Mat m N → ℝ≥0∞) : IsQuasiconvex (QW W) := by
  intro F φ hφ
  unfold QW
  apply iSup_le
  intro g
  apply iSup_le
  intro hg
  calc
    g F ≤ ∫⁻ y in unitCube N, g (F + fderiv ℝ φ y) := hg.2.1 F φ hφ
    _ ≤ ∫⁻ y in unitCube N, QW W (F + fderiv ℝ φ y) := by
      apply lintegral_mono
      intro y
      exact le_iSup₂_of_le g ⟨hg.1, hg.2.1, hg.2.2⟩ le_rfl

/-- The quasiconvex envelope is a pointwise minorant of the original integrand. -/
theorem QW_le_integrand (W : Mat m N → ℝ≥0∞) : QW W ≤ W := by
  intro F
  unfold QW
  apply iSup_le
  intro g
  apply iSup_le
  intro hg
  exact hg.2.2 F

/-- If the cell formula agrees with the finite quasiconvex envelope, one can choose an
`Aff0` cell corrector with energy arbitrarily close from above to `QW W F`. This is the
corrector-selection step in the recovery-sequence construction. -/
theorem exists_aff0_cell_corrector_energy_lt
    (W : Mat m N → ℝ≥0∞) (hWfinite : ∀ F, W F ≠ ⊤)
    (hformula : QW W = ZW W) (F : Mat m N) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : Sp N → Tgt m,
      φ ∈ (Aff0 (unitCube N) : Set (Sp N → Tgt m)) ∧
      (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) < QW W F + ε := by
  have hqfinite : QW W F ≠ ⊤ := by
    intro htop
    apply hWfinite F
    have hle := QW_le_integrand W F
    rw [htop] at hle
    exact top_le_iff.mp hle
  have hZWfinite : ZW W F ≠ ⊤ := by
    intro htop
    apply hqfinite
    simpa only [hformula] using htop
  have hlt : ZW W F < QW W F + ε := by
    rw [hformula]
    exact ENNReal.lt_add_right hZWfinite hε
  unfold ZW at hlt
  rw [iInf_lt_iff] at hlt
  rcases hlt with ⟨φ, hφlt⟩
  rw [iInf_lt_iff] at hφlt
  rcases hφlt with ⟨hφ, henergy⟩
  exact ⟨φ, hφ, henergy⟩

/-- The `Aff0` cell correctors can be selected as a sequence whose cell energies converge to the
quasiconvex envelope. The lower estimate is quasiconvexity of `QW`; the upper estimate is the
defining infimum in `ZW` and the proved identity `QW = ZW`. -/
theorem exists_aff0_corrector_sequence_energy_tendsto
    (W : Mat m N → ℝ≥0∞) (hWfinite : ∀ F, W F ≠ ⊤)
    (hformula : QW W = ZW W) (F : Mat m N) :
    ∃ φ : ℕ → Sp N → Tgt m,
      (∀ n, φ n ∈ (Aff0 (unitCube N) : Set (Sp N → Tgt m))) ∧
      (∀ n, (∫⁻ y in unitCube N, W (F + fderiv ℝ (φ n) y)) <
        QW W F + ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
      Tendsto (fun n => ∫⁻ y in unitCube N, W (F + fderiv ℝ (φ n) y))
        atTop (𝓝 (QW W F)) := by
  have hδ : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Tendsto (fun n : ℕ => QW W F +
      ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (QW W F)) := by
    simpa using (tendsto_const_nhds (x := QW W F)).add hδ
  choose φ hφ hφEnergy using fun n : ℕ =>
    exists_aff0_cell_corrector_energy_lt W hWfinite hformula F
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < (1 / ((n : ℝ) + 1)))).ne'
  have hlow (n : ℕ) : QW W F ≤
      ∫⁻ y in unitCube N, W (F + fderiv ℝ (φ n) y) := by
    obtain ⟨⟨K, hK⟩, hzero, _hPWAffine⟩ := hφ n
    have hφW1inf0 : φ n ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) :=
      ⟨⟨K, hK⟩, hzero⟩
    calc
      QW W F ≤ ∫⁻ y in unitCube N,
          QW W (F + fderiv ℝ (φ n) y) :=
        QW_isQuasiconvex W F (φ n) hφW1inf0
      _ ≤ ∫⁻ y in unitCube N,
          W (F + fderiv ℝ (φ n) y) := by
        apply lintegral_mono
        intro y
        exact QW_le_integrand W _
  refine ⟨φ, hφ, hφEnergy, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow
    (fun n => (hφEnergy n).le)

/-- For an affine target, each selected `Aff0` cell corrector produces a weak recovery
sequence on the whole bounded open domain. Its energy converges to the domain volume times
the cell energy, and that cell energy is within the prescribed error of `QW(F)`. -/
theorem exists_affine_periodic_recovery_with_cell_error
    {m N : ℕ} {r δ : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hWfinite : ∀ F, W F ≠ ⊤)
    (hformula : QW W = ZW W) (F : Mat m N) (hδ : 0 < δ) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      ∃ v : W1p N m (ENNReal.ofReal r) Ω,
        WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
        v.toFun = Homogenization.affineMap 0 F 0 ∧ (v.grad = fun _ => F) ∧
        ∃ E : ℝ≥0∞,
          E < QW W F + ENNReal.ofReal δ ∧
          Tendsto (fun n => energy W (u n)) atTop (𝓝 (volume Ω * E)) := by
  obtain ⟨φ, hφ, hcell⟩ := exists_aff0_cell_corrector_energy_lt
    W hWfinite hformula F (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨⟨K, hK⟩, hzero, _hPWAffine⟩ := hφ
  have hφW1inf0 : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) :=
    ⟨⟨K, hK⟩, hzero⟩
  obtain ⟨M, hM0, hM⟩ := exists_uniform_bound_W1inf0_unitCube hφW1inf0
  have hF : W F ≠ ⊤ := hWfinite F
  have hcellTop : (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) ≠ ⊤ := by
    have htarget : QW W F + ENNReal.ofReal δ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨
      ne_top_of_le_ne_top hF (QW_le_integrand W F), ENNReal.ofReal_ne_top⟩
    exact ne_of_lt (hcell.trans (lt_top_iff_ne_top.mpr htarget))
  obtain ⟨u, _g, _hgLip, _hfun, _hgrad, _hzeroOutside, _hbound, _hlocal, _hout,
      hv, henergy⟩ := exists_finiteGrid_recovery_sequence_weakW1p_energy
    hr hΩ.1 hΩ.2.1 W F φ hK hzero M hM hM0 hcellTop hF
  rcases hv with ⟨v, hweak, hvFun, hvGrad⟩
  exact ⟨u, v, hweak, hvFun, hvGrad, _, hcell, henergy⟩

/-- A diagonal choice of cell correctors and grid frequencies gives an energy-recovery sequence
for an affine target whose perturbation amplitudes vanish uniformly. At stage `n`, the cell
corrector has energy within `o(1)` of `QW F`; its grid frequency is then chosen large enough both
to realize that cell energy and to make the global periodic perturbation uniformly small. -/
theorem exists_affine_energy_diagonal_vanishing_amplitude
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hWfinite : ∀ F, W F ≠ ⊤)
    (hformula : QW W = ZW W) (F : Mat m N) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      ∃ g : ℕ → Sp N → Tgt m,
        (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
        (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
        (∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n)) ∧
        (∀ n x, x ∉ Ω → g n x = 0) ∧
        (∀ n x, ‖g n x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
        (∀ n, ∀ᵐ x ∂(volume : Measure (Sp N)),
          x ∉ Ω → fderiv ℝ (g n) x = 0) ∧
        (∀ n, energy W (u n) ≤ volume Ω * (QW W F + 1) + 1) ∧
        limsup (fun n => energy W (u n)) atTop ≤ volume Ω * QW W F := by
  classical
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδpos (n : ℕ) : 0 < δ n := by positivity
  obtain ⟨φ, hφ, hcellUpper, hcellLim⟩ :=
    exists_aff0_corrector_sequence_energy_tendsto W hWfinite hformula F
  let cell : ℕ → ℝ≥0∞ := fun n => ∫⁻ y in unitCube N,
    W (F + fderiv ℝ (φ n) y)
  have hφW1inf0 (n : ℕ) :
      φ n ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) := by
    obtain ⟨⟨K, hK⟩, hzero, _⟩ := hφ n
    exact ⟨⟨K, hK⟩, hzero⟩
  let M : ℕ → ℝ := fun n =>
    Classical.choose (exists_uniform_bound_W1inf0_unitCube (hφW1inf0 n))
  have hM0 (n : ℕ) : 0 ≤ M n :=
    (Classical.choose_spec (exists_uniform_bound_W1inf0_unitCube (hφW1inf0 n))).1
  have hM (n : ℕ) (y : Sp N) : ‖φ n y‖ ≤ M n :=
    (Classical.choose_spec (exists_uniform_bound_W1inf0_unitCube (hφW1inf0 n))).2 y
  have hcellDef (n : ℕ) : cell n =
      ∫⁻ y in unitCube N, W (F + fderiv ℝ (φ n) y) := rfl
  have hcellFinite (n : ℕ) : cell n ≠ ⊤ := by
    have hlimFinite : QW W F ≠ ⊤ := by
      intro htop
      apply hWfinite F
      have hle := QW_le_integrand W F
      rw [htop] at hle
      exact top_le_iff.mp hle
    have huppern : cell n < QW W F + ENNReal.ofReal (δ n) := by
      simpa [cell, δ] using hcellUpper n
    exact ne_of_lt (huppern.trans (lt_top_iff_ne_top.mpr
      (ENNReal.add_ne_top.mpr ⟨hlimFinite, ENNReal.ofReal_ne_top⟩)))
  have hvolFinite : volume Ω ≠ ⊤ := hΩ.2.1.measure_lt_top.ne
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : 1 ≤ p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr.le
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  -- Package each fixed corrector's full periodic sequence and its estimates.
  have hseqData (n : ℕ) : ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      ∃ g : ℕ → Sp N → Tgt m,
        (∀ k, (u k).toFun = Homogenization.affineMap 0 F 0 + g k) ∧
        (∀ k, (u k).grad = fun x => F + fderiv ℝ (g k) x) ∧
        (∃ K : ℝ≥0, ∀ k, LipschitzWith K (g k)) ∧
        (∀ k x, x ∉ Ω → g k x = 0) ∧
        (∀ k x, ‖g k x‖ ≤ (1 / ((k : ℝ) + 1)) * M n) ∧
        (∀ k, ∀ᵐ x ∂(volume : Measure (Sp N)),
          x ∉ Ω → fderiv ℝ (g k) x = 0) ∧
        Tendsto (fun k => energy W (u k)) atTop
          (𝓝 (volume Ω * cell n)) := by
    obtain ⟨⟨K, hK⟩, hzero, _⟩ := hφ n
    obtain ⟨u, g, hLip, hfun, hgrad, hzeroOutside, hbound,
        _hlocal, _hout, hderivZero, henergy⟩ := exists_finiteGrid_recovery_sequence_energy_tendsto
      (p := p) hΩ.1 hΩ.2.1 W F (φ n) hK hzero (M n) (hM n)
      (hcellFinite n) (hWfinite F)
    exact ⟨u, g, hfun, hgrad, ⟨K, hLip⟩, hzeroOutside, hbound, hderivZero,
      by simpa [cell] using henergy⟩
  choose uSeq gSeq hfunSeq hgradSeq hLipSeq hzeroOutsideSeq hboundSeq hderivZeroSeq henergySeq using hseqData
  have hamp (n : ℕ) : ∀ᶠ k : ℕ in atTop,
      (1 / ((k : ℝ) + 1)) * M n ≤ δ n := by
    have hlim : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) *
        M n : ℕ → ℝ)
        atTop (𝓝 0) := by
      simpa [mul_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M n))
    exact hlim.eventually (Iio_mem_nhds (hδpos n)) |>.mono fun k hk => hk.le
  have henergyNear (n : ℕ) : ∀ᶠ k : ℕ in atTop,
      energy W (uSeq n k) ≤ volume Ω * cell n + ENNReal.ofReal (δ n) := by
    have hcenterTop : volume Ω * cell n ≠ ⊤ := ENNReal.mul_ne_top hvolFinite (hcellFinite n)
    have hIcc := (ENNReal.tendsto_nhds hcenterTop).1 (henergySeq n)
      (ENNReal.ofReal (δ n)) (ENNReal.ofReal_pos.mpr (hδpos n))
    filter_upwards [hIcc] with k hk
    exact hk.2
  choose k hk using fun n => (hamp n).and (henergyNear n) |>.exists
  refine ⟨fun n => uSeq n (k n), fun n => gSeq n (k n), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hfunSeq n (k n)
  · intro n
    exact hgradSeq n (k n)
  · intro n
    obtain ⟨K, hK⟩ := hLipSeq n
    exact ⟨K, hK (k n)⟩
  · intro n x hx
    exact hzeroOutsideSeq n (k n) x hx
  · intro n x
    exact (hboundSeq n (k n) x).trans (hk n).1
  · intro n
    exact hderivZeroSeq n (k n)
  · refine ⟨?_, ?_⟩
    · intro n
      have hδle : ENNReal.ofReal (δ n) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        change 1 / ((n : ℝ) + 1) ≤ 1
        rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        nlinarith
      have hcellle : cell n ≤ QW W F + 1 := by
        calc
          cell n ≤ QW W F + ENNReal.ofReal (δ n) := (hcellUpper n).le
          _ ≤ QW W F + 1 := by
            simpa [add_comm] using add_le_add_right hδle (QW W F)
      calc
        energy W (uSeq n (k n)) ≤ volume Ω * cell n + ENNReal.ofReal (δ n) := by
          simpa using (hk n).2
        _ ≤ volume Ω * (QW W F + 1) + 1 := by
          gcongr
    · let target : ℝ≥0∞ := volume Ω * QW W F
      let center : ℕ → ℝ≥0∞ := fun n => volume Ω * cell n
      have hcenter : Tendsto center atTop (𝓝 target) := by
        dsimp [center, target]
        exact ENNReal.Tendsto.const_mul hcellLim (Or.inr hvolFinite)
      have herror : Tendsto (fun n : ℕ => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
        dsimp [δ]
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      have hupperT : Tendsto (fun n => center n + ENNReal.ofReal (δ n)) atTop (𝓝 target) := by
        simpa [target] using hcenter.add herror
      have hpoint (n : ℕ) : energy W (uSeq n (k n)) ≤
          center n + ENNReal.ofReal (δ n) := by
        simpa [center] using (hk n).2
      have hlimsup := (limsup_le_limsup (Filter.Eventually.of_forall hpoint)).trans
        hupperT.limsup_eq.le
      simpa [target, center] using hlimsup

/-- A uniformly vanishing amplitude gives weak `Lᵖ` convergence of the function corrections,
even when their Lipschitz constants depend on the sequence index. The bounded-domain hypothesis
is used only to make each Lipschitz correction an `Lᵖ` function. -/
theorem weakLpTendsto_zero_of_varyingLipschitz_vanishing_bound
    {m N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (hΩb : Bornology.IsBounded Ω) {g : ℕ → Sp N → Tgt m}
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n))
    (b : ℕ → ℝ)
    (hb : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0))
    (hbound : ∀ n x, ‖g n x‖ ≤ b n) :
    WeakLpTendsto p Ω g 0 := by
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hb0 (n : ℕ) : 0 ≤ b n := le_trans (norm_nonneg (g n 0)) (hbound n 0)
  have hmem (n : ℕ) : MemLp (g n) p μ := by
    obtain ⟨K, hK⟩ := hLip n
    apply MemLp.of_le_mul (c := b n) (memLp_const (1 : ℝ))
      hK.continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hbound n x
  have hsmall : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound (μ := μ) p g b hb
      (fun n => Filter.Eventually.of_forall (hbound n))
  exact weakLpTendsto_zero_of_eLpNorm_zero hmem hsmall

/-- Restrict the distributional matrix-test convergence to the domain when the corrections have
gradient zero almost everywhere off it. The integrability component is retained explicitly so
the integral over the domain can be split from its complement. -/
theorem tendsto_integral_restricted_smooth_matrixField_of_varyingLipschitz_distributional_gradient
    {m N : ℕ} {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    {g : ℕ → Sp N → Tgt m}
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n))
    (hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
        atTop (𝓝 0))
    (hzero : ∀ n, ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Ω → fderiv ℝ (g n) x = 0)
    (Ψ : Sp N → Mat m N →L[ℝ] ℝ)
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΨcs : HasCompactSupport Ψ) :
    Tendsto (fun n => ∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
  obtain ⟨hInt, hT⟩ := tendsto_integral_smooth_matrixField_of_varyingLipschitz_distributional_gradient
    hLip hDist Ψ hΨ hΨcs
  have hEq (n : ℕ) : (∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) =
      ∫ x, Ψ x (fderiv ℝ (g n) x) := by
    have hzeroComp : ∀ᵐ x ∂(volume.restrict Ωᶜ),
        Ψ x (fderiv ℝ (g n) x) = 0 := by
      rw [ae_restrict_iff' hΩo.measurableSet.compl]
      filter_upwards [hzero n] with x hx hxΩc
      have hxnot : x ∉ Ω := by simpa using hxΩc
      simp [hx hxnot]
    have hcomp : ∫ x in Ωᶜ, Ψ x (fderiv ℝ (g n) x) = 0 :=
      integral_eq_zero_of_ae hzeroComp
    have hsplit := integral_add_compl hΩo.measurableSet (hInt n)
    calc
      ∫ x in Ω, Ψ x (fderiv ℝ (g n) x) =
          (∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) + 0 := (add_zero _).symm
      _ = (∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) +
          ∫ x in Ωᶜ, Ψ x (fderiv ℝ (g n) x) := by rw [hcomp]
      _ = ∫ x, Ψ x (fderiv ℝ (g n) x) := hsplit
  exact hT.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)

/-- The diagonal affine recovery sequence has the required weak convergence of its function
values. This isolates the easy half of weak `W¹ᵖ` convergence; the gradient component still
requires the uniform coercive `Lᵖ` estimate and the distributional-gradient lemma above. -/
theorem exists_affine_function_weak_recovery_with_energy_limsup
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hWfinite : ∀ F, W F ≠ ⊤)
    (hformula : QW W = ZW W) (F : Mat m N) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n)) ∧
      (∀ n x, x ∉ Ω → g n x = 0) ∧
      (∀ n x, ‖g n x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, ∀ᵐ x ∂(volume : Measure (Sp N)),
        x ∉ Ω → fderiv ℝ (g n) x = 0) ∧
      (∀ n, energy W (u n) ≤ volume Ω * (QW W F + 1) + 1) ∧
      WeakLpTendsto (ENNReal.ofReal r) Ω (fun n => (u n).toFun)
        (Homogenization.affineMap 0 F 0) ∧
      limsup (fun n => energy W (u n)) atTop ≤ volume Ω * QW W F := by
  obtain ⟨u, g, hfun, hgrad, hLip, hzeroOutside, hbound, hderivZero, hEbound, henergy⟩ :=
    exists_affine_energy_diagonal_vanishing_amplitude hr hΩ hWfinite hformula F
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hmem (n : ℕ) : MemLp (g n) (ENNReal.ofReal r) μ := by
    obtain ⟨K, hK⟩ := hLip n
    apply MemLp.of_le_mul (c := 1 / ((n : ℝ) + 1)) (memLp_const (1 : ℝ))
      hK.continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hbound n x
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall := weakLpTendsto_zero_of_varyingLipschitz_vanishing_bound
    (p := ENNReal.ofReal r) hΩ.2.1 hLip (fun n => 1 / ((n : ℝ) + 1)) hb hbound
  have hconst : MemLp (Homogenization.affineMap 0 F 0)
      (ENNReal.ofReal r) μ := Homogenization.memLp_affineMap hΩ.2.1 0 F 0 _
  have hfunWeak := weakLpTendsto_add_const_of_zero hconst hmem hsmall
  refine ⟨u, g, hfun, hgrad, hLip, hzeroOutside, hbound, hderivZero, hEbound, ?_, henergy⟩
  have hfunEq : (fun n => (u n).toFun) =
      (fun n => Homogenization.affineMap 0 F 0 + g n) := by
    funext n
    exact hfun n
  rw [hfunEq]
  exact hfunWeak

/-- Coercivity upgrades the affine diagonal construction to weak `W¹ᵖ` convergence. The
function component follows from the vanishing amplitude; the gradient component follows by
testing the distributional convergence against smooth fields and using the uniform coercive
`Lᵖ` bound to pass to all dual tests. -/
theorem exists_affine_weakW1p_recovery_with_energy_limsup
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hWfinite : ∀ F, W F ≠ ⊤)
    (hcoer : IsCoercive r W) (hformula : QW W = ZW W) (F : Mat m N) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      ∃ v : W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      v.toFun = Homogenization.affineMap 0 F 0 ∧ (v.grad = fun _ => F) ∧
      limsup (fun n => energy W (u n)) atTop ≤ volume Ω * QW W F := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by dsimp [p]; exact ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p := le_of_lt hp
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  obtain ⟨u, g, hfun, hgrad, hLip, hzeroOutside, hbound, hderivZero, hEnergyBound,
      hfunWeak, hEnergyLimsup⟩ :=
    exists_affine_function_weak_recovery_with_energy_limsup hr hΩ hWfinite hformula F
  let B : ℝ≥0∞ := volume Ω * (QW W F + 1) + 1
  have hQfinite : QW W F ≠ ⊤ := by
    intro htop
    apply hWfinite F
    have hle := QW_le_integrand W F
    rw [htop] at hle
    exact top_le_iff.mp hle
  have hB : B ≠ ⊤ := by
    dsimp [B]
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.mul_ne_top hΩ.2.1.measure_lt_top.ne
      (ENNReal.add_ne_top.mpr ⟨hQfinite, ENNReal.one_ne_top⟩), ENNReal.one_ne_top⟩
  have hgradBound :=
    coercivity_uniform_eLpNorm_operator_gradient_bound_of_W1p
      (p := r) (Ω := Ω) (W := W) (u := u) hrpos hcoer
      (fun n => by simpa [B] using hEnergyBound n) hB
  obtain ⟨L, hLtop, hL⟩ := hgradBound
  have hconstMem : MemLp (fun _ : Sp N => F) p μ := memLp_const F
  have hconstTop : eLpNorm (fun _ : Sp N => F) p μ ≠ ⊤ := hconstMem.eLpNorm_ne_top
  have hderivMem (n : ℕ) : MemLp (fderiv ℝ (g n)) p μ := by
    obtain ⟨K, hK⟩ := hLip n
    exact memLp_fderiv_of_lipschitz_bounded_domain hΩ.2.1 hK
  have hderivBound (n : ℕ) : eLpNorm (fderiv ℝ (g n)) p μ ≤
      L + eLpNorm (fun _ : Sp N => F) p μ := by
    have heq : (fun x : Sp N => fderiv ℝ (g n) x) =
        (u n).grad - (fun _ : Sp N => F) := by
      funext x
      rw [hgrad n]
      simp
    change eLpNorm (fun x => fderiv ℝ (g n) x) p μ ≤ _
    rw [heq]
    calc
      eLpNorm ((u n).grad - (fun _ : Sp N => F)) p μ ≤
          eLpNorm (u n).grad p μ + eLpNorm (fun _ : Sp N => F) p μ :=
        eLpNorm_sub_le (u n).memLp_grad.1 hconstMem.1 hp1
      _ ≤ L + eLpNorm (fun _ : Sp N => F) p μ :=
        by
          gcongr
          exact hL n
  have hderivBoundFinite : L + eLpNorm (fun _ : Sp N => F) p μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hLtop, hconstTop⟩
  have hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto
        (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v) atTop (𝓝 0) := by
    intro ψ hψ hψcs v
    exact tendsto_integral_smul_fderiv_of_glued_amplitude_varyingLipschitz
      hr.le hLip (fun n => 1 / ((n : ℝ) + 1))
      (by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      hbound hψ hψcs v
  have hDistMatrix : ∀ (Ψ : Sp N → Mat m N →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ →
      Tendsto (fun n => ∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
    intro Ψ hΨ hΨcs
    exact tendsto_integral_restricted_smooth_matrixField_of_varyingLipschitz_distributional_gradient
      hΩ.1 hLip hDist hderivZero Ψ hΨ hΨcs
  have hWeakGradZero : WeakLpTendsto p Ω (fun n x => fderiv ℝ (g n) x) 0 :=
    weakLpTendsto_of_distributional_tests_of_uniform_bound hΩ.1 hΩ.2.1 hp hpTop
      hderivMem hderivBoundFinite hderivBound hDistMatrix
  have hWeakGrad : WeakLpTendsto p Ω (fun n x => (u n).grad x) (fun _ => F) := by
    have hsum := weakLpTendsto_add_const_of_zero
      (p := p) (Ω := Ω) (g := fun n x => fderiv ℝ (g n) x)
      (c := fun _ => F) hconstMem hderivMem hWeakGradZero
    have heq : (fun n x => (u n).grad x) =
        fun n x => F + fderiv ℝ (g n) x := by
      funext n x
      rw [hgrad n]
    rw [heq]
    exact hsum
  have hzLip : LipschitzWith (0 : ℝ≥0) (fun _ : Sp N => (0 : Tgt m)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp
  obtain ⟨v₀, hvFun, hvGrad⟩ := exists_W1p_affine_add_lipschitz
    (p := p) hΩ.1 hΩ.2.1 0 F 0 (fun _ => 0)
    hzLip
  have hvFun' : v₀.toFun = Homogenization.affineMap 0 F 0 := by
    calc
      v₀.toFun = Homogenization.affineMap 0 F 0 + (fun _ => 0) := hvFun
      _ = Homogenization.affineMap 0 F 0 := by ext x; simp
  have hvGrad' : v₀.grad = fun _ => F := by simpa using hvGrad
  have hWeak : WeakW1pTendsto p Ω u v₀ := by
    refine ⟨?_, ?_⟩
    · have heq : (fun n => (u n).toFun) =
        (fun n => Homogenization.affineMap 0 F 0 + g n) := by
        funext n
        exact hfun n
      rw [hvFun']
      exact hfunWeak
    · rw [hvGrad']
      exact hWeakGrad
  exact ⟨u, v₀, hWeak, hvFun', hvGrad', hEnergyLimsup⟩

/-- In the affine case, the Acerbi--Fusco lower bound for the continuous quasiconvex envelope
turns the diagonal limsup estimate into a full energy-recovery sequence. -/
theorem exists_affine_weakW1p_recovery_energy_tendsto
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hW : Continuous W)
    (hWfinite : ∀ F, W F ≠ ⊤) (hGrowth : HasGrowth r W)
    (hAF : acerbiFuscoTheorem) (hcoer : IsCoercive r W)
    (hformula : QW W = ZW W) (F : Mat m N) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω,
      ∃ v : W1p N m (ENNReal.ofReal r) Ω,
      WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
      v.toFun = Homogenization.affineMap 0 F 0 ∧ (v.grad = fun _ => F) ∧
      Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (volume Ω * QW W F)) := by
  obtain ⟨u, v, hWeak, hvFun, hvGrad, hLsup⟩ :=
    exists_affine_weakW1p_recovery_with_energy_limsup hr hΩ hWfinite hcoer hformula F
  have hQfinite : ∀ A, QW W A ≠ ⊤ := by
    intro A htop
    apply hWfinite A
    have hle := QW_le_integrand W A
    rw [htop] at hle
    exact top_le_iff.mp hle
  have hQcont : Continuous (QW W) := by
    rw [hformula]
    exact continuous_ZW_of_finite hWfinite
  have hQqc : IsQuasiconvex (QW W) := by
    rw [hformula]
    exact isQuasiconvex_ZW_of_aff0_energy_density
      (Aff0EnergyDensityOnUnitCube_of_gradient_compact_approximation
        aff0GradientCompactApproximation_proof) hWfinite
  have hQgrowth : HasGrowth r (QW W) := by
    obtain ⟨c, hc, hbound⟩ := hGrowth
    refine ⟨c, hc, fun A => ?_⟩
    exact (QW_le_integrand W A).trans (hbound A)
  have hQswlsc := hAF m N r Ω (QW W) hΩ hr hQcont hQfinite hQqc hQgrowth
  have hlower := hQswlsc u v hWeak
  have htarget : energy (QW W) v = volume Ω * QW W F := by
    unfold energy
    rw [hvGrad]
    calc
      (∫⁻ x in Ω, QW W F) = QW W F * volume Ω := by simp
      _ = volume Ω * QW W F := mul_comm _ _
  have hpoint (n : ℕ) : energy (QW W) (u n) ≤ energy W (u n) := by
    unfold energy
    exact lintegral_mono fun x => QW_le_integrand W ((u n).grad x)
  have hmono : liminf (fun n => energy (QW W) (u n)) atTop ≤
      liminf (fun n => energy W (u n)) atTop := by
    rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
    apply iSup_le
    intro k
    apply le_iSup_of_le k
    apply le_iInf
    intro n
    apply le_iInf
    intro hkn
    exact iInf_le_of_le n (iInf_le_of_le hkn (hpoint n))
  have hlow : volume Ω * QW W F ≤ liminf (fun n => energy W (u n)) atTop := by
    rw [← htarget]
    exact hlower.trans hmono
  have hIL : liminf (fun n => energy W (u n)) atTop ≤
      limsup (fun n => energy W (u n)) atTop :=
    Filter.liminf_le_limsup
  have hlimsupEq : limsup (fun n => energy W (u n)) atTop = volume Ω * QW W F :=
    le_antisymm hLsup (hlow.trans hIL)
  have hliminfEq : liminf (fun n => energy W (u n)) atTop = volume Ω * QW W F :=
    le_antisymm (hIL.trans hLsup) hlow
  refine ⟨u, v, hWeak, hvFun, hvGrad, ?_⟩
  exact tendsto_of_liminf_eq_limsup hliminfEq hlimsupEq

/-- The periodic cell construction gives the upper bound for the relaxed energy at affine
targets, without first diagonalizing over correctors: each cell corrector supplies an entire
weakly convergent sequence, which is an admissible competitor in the defining infimum. -/
theorem relaxedEnergy_le_affine_cell_error
    {m N : ℕ} {r δ : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω) (hWfinite : ∀ F, W F ≠ ⊤)
    (hformula : QW W = ZW W) (F : Mat m N) (hδ : 0 < δ) :
    ∃ v : W1p N m (ENNReal.ofReal r) Ω,
      v.toFun = Homogenization.affineMap 0 F 0 ∧ v.grad = (fun _ => F) ∧
      relaxedEnergy (ENNReal.ofReal r) Ω W v ≤
        volume Ω * (QW W F + ENNReal.ofReal δ) := by
  obtain ⟨u, v, hweak, hvFun, hvGrad, E, hE, henergy⟩ :=
    exists_affine_periodic_recovery_with_cell_error hr hΩ hWfinite hformula F hδ
  have hrelax : relaxedEnergy (ENNReal.ofReal r) Ω W v ≤
      liminf (fun n => energy W (u n)) atTop := by
    unfold relaxedEnergy
    exact iInf_le_of_le u (iInf_le_of_le hweak le_rfl)
  refine ⟨v, hvFun, hvGrad, hrelax.trans ?_⟩
  rw [henergy.liminf_eq]
  exact mul_le_mul_of_nonneg_left (le_of_lt hE) (by positivity)

/-- Dacorogna's formula, assuming only the two substantive cited ingredients: the
Acerbi–Fusco lower bound and the recovery-sequence upper bound. -/
theorem dacorognaTheorem_of_AcerbiFusco_and_recovery
    (hAF : acerbiFuscoTheorem) (hrec : DacorognaWeakRecovery) :
    dacorognaTheorem := by
  intro m N p Ω W hΩ hp hW hWfinite hgrowth hcoer
  have hWm : Measurable W := hW.measurable
  have hZWqc : IsQuasiconvex (ZW W) := by
    rw [← QW_eq_ZW_of_continuous_quasiconvex W
      (continuous_ZW_of_finite hWfinite)
      (isQuasiconvex_ZW_of_aff0_energy_density
        (Aff0EnergyDensityOnUnitCube_of_gradient_compact_approximation
          aff0GradientCompactApproximation_proof) hWfinite)]
    exact QW_isQuasiconvex W
  have hZWcont := continuous_ZW_of_finite hWfinite
  have hformula : QW W = ZW W :=
    QW_eq_ZW_of_continuous_quasiconvex W hZWcont hZWqc
  have hQcont : Continuous (QW W) := by rw [hformula]; exact hZWcont
  have hQqc : IsQuasiconvex (QW W) := by rw [hformula]; exact hZWqc
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F htop
    have hle : QW W F ≤ W F := by
      rw [hformula]
      exact ZW_le_of_isQuasiconvex_domain F
    apply hWfinite F
    exact top_le_iff.mp (htop ▸ hle)
  have hQgrowth : HasGrowth p (QW W) := by
    rcases hgrowth with ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun F => ?_⟩
    exact (show QW W F ≤ W F from by
      rw [hformula]
      exact ZW_le_of_isQuasiconvex_domain F).trans (hbound F)
  have hQswlsc : IsSWLSC (ENNReal.ofReal p) Ω (QW W) :=
    hAF m N p Ω (QW W) hΩ hp hQcont hQfinite hQqc hQgrowth
  have hformulaTarget : QW W = ZW W := hformula
  refine ⟨hformulaTarget, ?_⟩
  intro v
  apply le_antisymm
  · unfold relaxedEnergy
    obtain ⟨u, huweak, huenergy⟩ := hrec m N p Ω W hΩ hp hW hWfinite hgrowth hcoer v
    calc
      (⨅ u', ⨅ _ : WeakW1pTendsto (ENNReal.ofReal p) Ω u' v,
        liminf (fun n => energy W (u' n)) atTop) ≤
        ⨅ _ : WeakW1pTendsto (ENNReal.ofReal p) Ω u v,
          liminf (fun n => energy W (u n)) atTop := iInf_le _ u
      _ ≤ liminf (fun n => energy W (u n)) atTop := iInf_le _ huweak
      _ = ∫⁻ x in Ω, QW W (v.grad x) := huenergy.liminf_eq
  · unfold relaxedEnergy
    apply le_iInf
    intro u
    apply le_iInf
    intro huweak
    have hbase := hQswlsc u v huweak
    have hmono : liminf (fun n => energy (QW W) (u n)) atTop ≤
        liminf (fun n => energy W (u n)) atTop := by
      have hpoint (n : ℕ) : energy (QW W) (u n) ≤ energy W (u n) :=
        lintegral_mono fun x => by
          rw [hformula]
          exact ZW_le_of_isQuasiconvex_domain ((u n).grad x)
      rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
      apply iSup_le
      intro k
      apply le_iSup_of_le k
      apply le_iInf
      intro n
      apply le_iInf
      intro hkn
      exact (iInf_le_of_le n (iInf_le_of_le hkn (hpoint n)))
    exact hbase.trans hmono

/-- Once the recovery sequence is proved, the sole classical lower-bound input needed for
Dacorogna's relaxation formula is Acerbi--Fusco. -/
theorem dacorognaTheorem_of_acerbiFusco
    (hAF : acerbiFuscoTheorem) (hrec : DacorognaWeakRecovery) :
    dacorognaTheorem := dacorognaTheorem_of_AcerbiFusco_and_recovery hAF hrec

/-- Dacorogna's relaxation formula with the cell formula justified by the `Aff0`
energy-density lemma from the preceding module. This removes the intermediate assumption
that `ZW` is quasiconvex and exposes `Aff0EnergyDensityOnUnitCube` as the only shared
cell-formula input for the results in §1.3. -/
theorem dacorognaTheorem_of_Aff0EnergyDensity_and_recovery
    (hAF : acerbiFuscoTheorem) (hrec : DacorognaWeakRecovery) :
    dacorognaTheorem := by
  exact dacorognaTheorem_of_AcerbiFusco_and_recovery hAF hrec

/-- Dacorogna's relaxation formula now follows from the two named classical inputs: the
Acerbi--Fusco lower bound and a recovery-sequence principle for continuous finite integrands
with `p`-growth. The cell formula `QW = ZW` and its quasiconvexity are proved in this project. -/
theorem dacorognaTheorem_proof
    (hAF : acerbiFuscoTheorem) (hrec : DacorognaWeakRecovery) :
    dacorognaTheorem :=
  dacorognaTheorem_of_AcerbiFusco_and_recovery hAF hrec

/-- If the original finite integrand is already quasiconvex, the Dacorogna recovery sequence is
the constant sequence. This is the zero-oscillation case of the recovery theorem. -/
theorem dacorognaWeakRecovery_of_quasiconvex
    {m N : ℕ} {p : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hΩ : GoodDomain Ω) (hp : 1 < p) (hW : Continuous W)
    (hWfinite : ∀ F, W F ≠ ⊤) (hGrowth : HasGrowth p W)
    (hqc : IsQuasiconvex W) :
    ∀ v : W1p N m (ENNReal.ofReal p) Ω,
      ∃ u : ℕ → W1p N m (ENNReal.ofReal p) Ω,
        WeakW1pTendsto (ENNReal.ofReal p) Ω u v ∧
        Tendsto (fun n => energy W (u n)) atTop
          (𝓝 (∫⁻ x in Ω, QW W (v.grad x))) := by
  have hdense := Aff0EnergyDensityOnUnitCube_of_gradient_compact_approximation
    aff0GradientCompactApproximation_proof
  have hZWqc : IsQuasiconvex (ZW W) :=
    isQuasiconvex_ZW_of_aff0_energy_density hdense hWfinite
  have hZWcont : Continuous (ZW W) := continuous_ZW_of_finite hWfinite
  have hQeq : QW W = W := by
    funext F
    calc
      QW W F = ZW W F := congrFun
        (QW_eq_ZW_of_continuous_quasiconvex W hZWcont hZWqc) F
      _ = W F := ZW_eq_of_isQuasiconvex hqc F
  intro v
  refine ⟨fun _ => v, weakW1pTendsto_const v, ?_⟩
  simpa [energy, hQeq] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => energy W v) atTop (𝓝 (energy W v)))

end

end BenBelgacemBennequin
