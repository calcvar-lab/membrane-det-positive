/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Bornitude des suites faiblement convergentes dans `Lᵖ(Ω)` (théorème de Banach–Steinhaus).

* `integrable_dotProduct` : Hölder pour le produit scalaire `f · φ`, `f ∈ Lᵖ`, `φ ∈ L^q` ;
* `pairCLM` : la forme linéaire continue `ψ ↦ ∫ f ψ` sur `L^q(μ)` ;
* `exists_lintegral_bound_of_weak` : si `fₙ ⇀ f₀` dans `Lᵖ(Ω)` (`|Ω| < ∞`), alors
  `sup_n ∫_Ω |fₙ| < ∞`.
-/
import Det3D2D.Weak.Chart

open Set Filter Topology MeasureTheory Metric Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Weak

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {N m : ℕ}

/-! ### Hölder -/

lemma memLp_apply {p : ℝ≥0∞} {f : α → Tgt m} (hf : MemLp f p μ) (i : Fin m) :
    MemLp (fun x => f x i) p μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp_memLp' hf

lemma integrable_mul_of_holder {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f ψ : α → ℝ}
    (hf : MemLp f p μ) (hψ : MemLp ψ q μ) : Integrable (fun x => f x * ψ x) μ := by
  have := MemLp.smul (r := 1) hf hψ
  rw [memLp_one_iff_integrable] at this
  have e : (fun x => f x * ψ x) = ψ • f := by funext x; simp [mul_comm]
  rw [e]; exact this

lemma integrable_dotProduct {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f φ : α → Tgt m}
    (hf : MemLp f p μ) (hφ : MemLp φ q μ) : Integrable (fun x => f x ⬝ᵥ φ x) μ := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ =>
    integrable_mul_of_holder (memLp_apply hf i) (memLp_apply hφ i)

lemma abs_integral_mul_le {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f ψ : α → ℝ}
    (hf : MemLp f p μ) (hψ : MemLp ψ q μ) :
    |∫ x, f x * ψ x ∂μ| ≤ (eLpNorm ψ q μ).toReal * (eLpNorm f p μ).toReal := by
  have hint := integrable_mul_of_holder hf hψ
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_enorm hint.1, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hψ.eLpNorm_ne_top hf.eLpNorm_ne_top) ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1) hf.1 hψ.1
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  simpa [smul_eq_mul, mul_comm] using h

/-! ### La forme linéaire `ψ ↦ ∫ f ψ` -/

/-- `ψ ↦ ∫ f ψ` sur `L^q(μ)`. -/
noncomputable def pairCLM {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] [Fact (1 ≤ q)]
    {f : α → ℝ} (hf : MemLp f p μ) : Lp ℝ q μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ x, f x * ψ x ∂μ
      map_add' := fun ψ₁ ψ₂ => by
        have h1 := integrable_mul_of_holder hf (Lp.memLp ψ₁)
        have h2 := integrable_mul_of_holder hf (Lp.memLp ψ₂)
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c ψ] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    (eLpNorm f p μ).toReal fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      refine (abs_integral_mul_le hf (Lp.memLp ψ)).trans (le_of_eq ?_)
      rw [Lp.norm_def, mul_comm]

lemma pairCLM_apply {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] [Fact (1 ≤ q)] {f : α → ℝ}
    (hf : MemLp f p μ) (ψ : Lp ℝ q μ) : pairCLM hf ψ = ∫ x, f x * ψ x ∂μ := rfl

/-! ### Bornitude -/

/-- **Banach–Steinhaus** : une suite faiblement convergente dans `Lᵖ(Ω)`, `|Ω| < ∞`, est bornée
dans `L¹(Ω)`. -/
theorem exists_lintegral_bound_of_weak {Ω : Set (Sp N)} (hΩf : volume Ω ≠ ∞) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] [Fact (1 ≤ q)] {w : ℕ → Sp N → Tgt m} {w₀ : Sp N → Tgt m}
    (hwm : ∀ n, Measurable (w n)) (hw : ∀ n, MemLp (w n) p (volume.restrict Ω))
    (hwk : WeakLpTendsto q Ω w w₀) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n, ∫⁻ x in Ω, ‖w n x‖ₑ ≤ M := by
  set μ := volume.restrict Ω
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, hΩf.lt_top]⟩
  -- borne coordonnée par coordonnée
  have hcoord : ∀ i : Fin m, ∃ D : ℝ, ∀ n, ∫ x, |w n x i| ∂μ ≤ D := by
    intro i
    set Λ : ℕ → Lp ℝ q μ →L[ℝ] ℝ := fun n => pairCLM (memLp_apply (hw n) i)
    have hpt : ∀ ψ : Lp ℝ q μ, ∃ C, ∀ n, ‖Λ n ψ‖ ≤ C := by
      intro ψ
      set φ : Sp N → Tgt m := fun x j => if j = i then ψ x else 0
      have hφ : MemLp φ q μ := by
        have : φ = fun x => (ψ x) • (Pi.single i 1 : Tgt m) := by
          funext x j; by_cases hj : j = i <;> simp [φ, hj]
        rw [this]
        exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1 : Tgt m)).comp_memLp'
          (Lp.memLp ψ)
      have hT := hwk φ hφ
      have heq : ∀ n, Λ n ψ = ∫ x in Ω, w n x ⬝ᵥ φ x := by
        intro n
        rw [pairCLM_apply]
        congr 1; funext x
        simp [φ, dotProduct]
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hT)
      exact ⟨C, fun n => by rw [heq]; exact hC _ (mem_range_self n)⟩
    obtain ⟨C', hC'⟩ := banach_steinhaus hpt
    set E : ℝ≥0∞ := μ univ ^ q.toReal⁻¹ * ENNReal.ofReal 1
    refine ⟨C' * E.toReal, fun n => ?_⟩
    set f : Sp N → ℝ := fun x => w n x i
    have hfm : Measurable f := (measurable_pi_apply i).comp (hwm n)
    set s : Sp N → ℝ := fun x => if 0 ≤ f x then 1 else -1
    have hsm : Measurable s := Measurable.ite (measurableSet_le measurable_const hfm)
      measurable_const measurable_const
    have hsb : ∀ x, ‖s x‖ ≤ 1 := fun x => by by_cases h : 0 ≤ f x <;> simp [s, h]
    have hsL : MemLp s q μ := MemLp.of_bound hsm.aestronglyMeasurable 1
      (Eventually.of_forall hsb)
    have hsE : eLpNorm s q μ ≤ E := eLpNorm_le_of_ae_bound (Eventually.of_forall hsb)
    have hEt : E ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (measure_ne_top μ univ)) ENNReal.ofReal_ne_top
    have h1 : ∫ x, |w n x i| ∂μ = Λ n (hsL.toLp s) := by
      rw [pairCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [hsL.coeFn_toLp] with x hx
      rw [hx]
      by_cases h : 0 ≤ f x
      · simp [s, h, f, abs_of_nonneg h]
      · push Not at h; simp [s, h.not_ge, f, abs_of_neg h]
    rw [h1]
    calc Λ n (hsL.toLp s) ≤ ‖Λ n (hsL.toLp s)‖ := Real.le_norm_self _
      _ ≤ ‖Λ n‖ * ‖hsL.toLp s‖ := (Λ n).le_opNorm _
      _ ≤ C' * E.toReal := by
          gcongr
          · exact (norm_nonneg _).trans (hC' 0)
          · exact hC' n
          · rw [Lp.norm_toLp]; exact ENNReal.toReal_mono hEt hsE
  choose D hD using hcoord
  refine ⟨∑ i, ENNReal.ofReal (D i), ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top,
    fun n => ?_⟩
  calc ∫⁻ x in Ω, ‖w n x‖ₑ ≤ ∫⁻ x in Ω, ∑ i, ‖w n x i‖ₑ := by
        refine lintegral_mono fun x => ?_
        simp_rw [← ofReal_norm]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
            fun i => Finset.single_le_sum (f := fun j => ‖w n x j‖) (fun _ _ => norm_nonneg _)
              (Finset.mem_univ i))
    _ = ∑ i, ∫⁻ x in Ω, ‖w n x i‖ₑ := lintegral_finsetSum _ fun i _ =>
          ((measurable_pi_apply i).comp (hwm n)).enorm
    _ ≤ ∑ i, ENNReal.ofReal (D i) := Finset.sum_le_sum fun i _ => by
          have hint : Integrable (fun x => w n x i) μ :=
            (memLp_apply (hw n) i).integrable (ENNReal.HolderConjugate.one_le (p := p) (q := q))
          rw [← ofReal_integral_norm_eq_lintegral_enorm hint]
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hD i n)

end Weak

end Det3D2D
