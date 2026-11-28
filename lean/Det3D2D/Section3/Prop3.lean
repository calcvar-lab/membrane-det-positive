/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.3.2 — Proposition `det>0Prop3` (borne `limsup` par `W₀`).

Pour `ψ ∈ C¹(ℝ²;ℝ³)` lipschitzienne avec `∂₁ψ ∧ ∂₂ψ ≠ 0` sur `Σ̄` (`ψ ∈ C¹_*`) :
`limsup_{ε→0⁺} 𝓘_ε(ψ) ≤ ∫_Σ W₀(∇ψ(x)) dx`.

Preuve :
1. `∫_Σ W₀(∇ψ) = inf_j inf_{φ ∈ C(Σ̄;Λ^j)} ∫_Σ W(∇ψ | φ)` (`lintegral_W0_eq_iInf`) ;
2. une sélection continue `φ` de `Λ^j` (p.p.) l'est partout sur `Σ̄` (`Σ` ouvert) ; on la prolonge
   à `ℝ²` (Tietze) ;
3. on l'approche uniformément sur `Σ̄` par des `φ_n ∈ C^∞_c` (convolution + troncature), qui
   vérifient `det(∇ψ | φ_n) ≥ 1/(2(j+1))` sur `Σ̄` ;
4. `limsup 𝓘_ε(ψ) ≤ ∫_Σ W(∇ψ | φ_n)` (`limsup_energyRed_le`) et
   `∫_Σ W(∇ψ | φ_n) → ∫_Σ W(∇ψ | φ)` (convergence dominée, `Hyp3Example:m=N`).
-/
import Det3D2D.Section3.RecoverySequence
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal ContDiff

namespace Det3D2D

namespace Sec3

/-! ### Approximation uniforme par des fonctions lisses à support compact -/

/-- Une fonction continue est, sur un compact, limite uniforme de fonctions `C^∞` à support
compact. -/
theorem exists_contDiff_hasCompactSupport_approx {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {K : Set E} (hK : IsCompact K) {f : E → F} (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ K, dist (g x) (f x) < ε := by
  -- Approximation lisse (preuve de `ContinuousMap.dense_setOfPred_contDiff`).
  have hu : UniformContinuousOn f (Metric.cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε) with ⟨δ, hδ, hfδ⟩
  rcases hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ) with
    ⟨g₀, hg₀c, hg₀⟩
  have hg₀K : ∀ x ∈ K, dist (g₀ x) (f x) < ε := fun x hx =>
    (hg₀ _ _ fun y hy => by
      rw [Metric.mem_ball, lt_min_iff] at hy
      exact (hfδ _ (Metric.mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) _
        (Metric.self_subset_cthickening _ hx) hy.2).le).trans_lt (half_lt_self hε)
  -- Troncature par une fonction plateau égale à `1` sur `K`.
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let c : ContDiffBump (0 : E) := ⟨R', R' + 1, hR', by linarith⟩
  refine ⟨fun x => c x • g₀ x, c.contDiff.smul hg₀c, c.hasCompactSupport.smul_right,
    fun x hx => ?_⟩
  have hx' : x ∈ Metric.closedBall (0 : E) c.rIn :=
    Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx)
  simp only [c.one_of_mem_closedBall hx', one_smul]
  exact hg₀K x hx

/-! ### Lemmes auxiliaires -/

/-- Sur un ouvert, une inégalité p.p. entre fonctions continues vaut partout sur l'adhérence. -/
lemma le_of_ae_restrict_open {S : Set (Sp 2)} (hSo : IsOpen S) {D : Sp 2 → ℝ}
    (hD : Continuous D) {c : ℝ} (h : ∀ᵐ y ∂(volume.restrict S), c ≤ D y) :
    ∀ x ∈ closure S, c ≤ D x := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hO : IsOpen {y | D y < c} := isOpen_lt hD continuous_const
  have hne : ({y | D y < c} ∩ S).Nonempty := mem_closure_iff.1 hx _ hO hlt
  have hpos : 0 < volume ({y | D y < c} ∩ S) := (hO.inter hSo).measure_pos volume hne
  rw [ae_restrict_iff' hSo.measurableSet, ae_iff] at h
  refine hpos.ne' (measure_mono_null (fun y hy => ?_) h)
  exact fun h' => (not_le.2 hy.1) (h' hy.2)

/-- `|u ⬝ v| ≤ 3 ‖u‖ ‖v‖` dans `ℝ³` (norme sup). -/
lemma abs_dotProduct_le (u v : V3) : |u ⬝ᵥ v| ≤ 3 * (‖u‖ * ‖v‖) := by
  rw [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |u i * v i| ≤ ∑ _i : Fin 3, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _)
          (norm_nonneg _)
    _ = 3 * (‖u‖ * ‖v‖) := by simp

/-! ### Proposition `det>0Prop3` -/

/-- Convergence dominée : si `φ_n → g` uniformément sur `Σ̄` avec `det(A | φ_n) ≥ a > 0` sur `Σ̄`,
alors `∫_Σ W(A | φ_n) → ∫_Σ W(A | g)`. -/
theorem tendsto_lintegral_W_approx {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSm : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {A : Sp 2 → M32} (hA : Continuous A) {g : Sp 2 → V3}
    (hg : Continuous g) {φs : ℕ → Sp 2 → V3} (hφs : ∀ n, Continuous (φs n)) {a : ℝ}
    (ha : 0 < a) (hdet : ∀ n, ∀ x ∈ closure S, a ≤ wedge (A x) ⬝ᵥ φs n x) {η : ℝ}
    (hd : ∀ n : ℕ, ∀ x ∈ closure S, dist (φs n x) (g x) ≤ η * (1 / ((n : ℝ) + 1))) :
    Tendsto (fun n : ℕ => ∫⁻ x in S, W (aug (A x) (φs n x))) atTop
      (𝓝 (∫⁻ x in S, W (aug (A x) (g x)))) := by
  have hKc : IsCompact (closure S) := hSb.isCompact_closure
  obtain ⟨MA, hMA⟩ := hKc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨Mg, hMg⟩ := hKc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨c, hc, hcW⟩ := hgrowth a ha
  have hd1 : ∀ n : ℕ, ∀ x ∈ closure S, dist (φs n x) (g x) ≤ |η| := fun n x hx => by
    refine (hd n x hx).trans ?_
    have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc η * (1 / ((n : ℝ) + 1)) ≤ |η| * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self η) h0.le
      _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg η)
      _ = |η| := mul_one _
  refine tendsto_lintegral_of_dominated_convergence
    (fun _ => ENNReal.ofReal (c * (1 + (MA + (Mg + |η|)) ^ p))) (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact (hW.comp (continuous_aug.comp (hA.prodMk (hφs n)))).measurable
  · refine ae_restrict_of_forall_mem hSm fun x hxS => ?_
    have hx : x ∈ closure S := subset_closure hxS
    refine (hcW _ (by rw [det33_aug]; exact hdet n x hx)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn : ‖aug (A x) (φs n x)‖ ≤ MA + (Mg + |η|) := by
      refine (norm_aug_le _ _).trans (add_le_add (hMA x hx) ?_)
      have h1 := norm_le_norm_add_norm_sub' (φs n x) (g x)
      rw [← dist_eq_norm] at h1
      linarith [hMg x hx, hd1 n x hx]
    have := Real.rpow_le_rpow (norm_nonneg _) hn hp
    nlinarith
  · rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSb.measure_lt_top.ne
  · refine ae_restrict_of_forall_mem hSm fun x hxS => ?_
    have hx : x ∈ closure S := subset_closure hxS
    have hconv : Tendsto (fun n => φs n x) atTop (𝓝 (g x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => hd n x hx) ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul η
    exact (hW.tendsto _).comp ((continuous_aug.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hconv))

/-- Borne `limsup` pour une sélection seulement **continue** `g` avec `det(∇ψ | g) ≥ a > 0` sur
`Σ̄` (approximation par des `φ_n ∈ C^∞_c`). -/
theorem limsup_energyRed_le_of_continuous {P : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSm : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {ψ : Sp 2 → Tgt 3} (hψ : ContDiff ℝ 1 ψ) {K₀ : ℝ≥0}
    (hψL : LipschitzWith K₀ ψ) {g : Sp 2 → V3} (hgc : Continuous g) {a : ℝ} (ha : 0 < a)
    (hlow : ∀ x ∈ closure S, a ≤ wedge (fderiv ℝ ψ x) ⬝ᵥ g x) :
    limsup (fun ε => energyRed W ε (W1p.ofLipschitz (P := P) hSm hSb hψL)) (𝓝[>] 0) ≤
      ∫⁻ x in S, W (aug (fderiv ℝ ψ x) (g x)) := by
  have hKc : IsCompact (closure S) := hSb.isCompact_closure
  have hfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨Mw, hMw⟩ := hKc.exists_bound_of_continuousOn (continuous_wedge.comp hfd).continuousOn
  obtain ⟨η, hη, hηM⟩ : ∃ η : ℝ, 0 < η ∧ 3 * (max Mw 1 * η) = a / 2 :=
    ⟨a / (2 * (3 * max Mw 1)), by positivity, by field_simp⟩
  have happrox : ∀ n : ℕ, ∃ h : Sp 2 → V3, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      ∀ x ∈ closure S, dist (h x) (g x) < η * (1 / ((n : ℝ) + 1)) := fun n =>
    exists_contDiff_hasCompactSupport_approx hKc hgc (by positivity)
  choose φs hφs hφsc hφsd using happrox
  have hdetn : ∀ n, ∀ x ∈ closure S, a / 2 ≤ wedge (fderiv ℝ ψ x) ⬝ᵥ φs n x := by
    intro n x hx
    have h1 := abs_dotProduct_le (wedge (fderiv ℝ ψ x)) (φs n x - g x)
    have h2 : ‖wedge (fderiv ℝ ψ x)‖ ≤ max Mw 1 := (hMw x hx).trans (le_max_left _ _)
    have h4 : ‖φs n x - g x‖ ≤ η := by
      rw [← dist_eq_norm]
      refine (hφsd n x hx).le.trans ?_
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have h3 : 3 * (‖wedge (fderiv ℝ ψ x)‖ * ‖φs n x - g x‖) ≤ a / 2 := by
      rw [← hηM]
      have := mul_le_mul h2 h4 (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))
      linarith
    rw [dotProduct_sub] at h1
    linarith [(abs_le.1 (h1.trans h3)).1, hlow x hx]
  have hLn : ∀ n : ℕ, limsup (fun ε => energyRed W ε (W1p.ofLipschitz (P := P) hSm hSb hψL))
      (𝓝[>] 0) ≤ ∫⁻ x in S, W (aug (fderiv ℝ ψ x) (φs n x)) := fun n =>
    limsup_energyRed_le hp hW hgrowth hSm hSb hψ ((hφs n).of_le (by simp))
      (hφsc n) (half_pos ha) (hdetn n) hψL
  exact ge_of_tendsto' (tendsto_lintegral_W_approx hp hW hgrowth hSm hSb hfd hgc
    (fun n => (hφs n).continuous) (half_pos ha) hdetn fun n x hx => (hφsd n x hx).le) hLn

/-- **Proposition `det>0Prop3`** (partie `limsup`) : pour `Σ` ouvert borné, `W` continue vérifiant
`Cst1` et `Hyp3Example:m=N`, et `ψ ∈ C¹` lipschitzienne avec `∂₁ψ ∧ ∂₂ψ ≠ 0` sur `Σ̄`,
`limsup_{ε→0⁺} 𝓘_ε(ψ) ≤ ∫_Σ W₀(∇ψ)`. -/
theorem limsup_energyRed_le_W0 {P : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hdetW : DetPos W) (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) {ψ : Sp 2 → Tgt 3} (hψ : ContDiff ℝ 1 ψ)
    {K₀ : ℝ≥0} (hψL : LipschitzWith K₀ ψ) (hrank : ∀ x ∈ closure S, wedge (fderiv ℝ ψ x) ≠ 0) :
    limsup (fun ε => energyRed W ε (W1p.ofLipschitz (P := P) hSo.measurableSet hSb hψL))
      (𝓝[>] 0) ≤ ∫⁻ x in S, W0 W (fderiv ℝ ψ x) := by
  have hKc : IsCompact (closure S) := hSb.isCompact_closure
  have hKm : MeasurableSet (closure S) := isClosed_closure.measurableSet
  have : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hKc
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
  set μ' : Measure (closure S) := (volume.restrict S).comap Subtype.val
  have : IsFiniteMeasure μ' :=
    ⟨by rw [(MeasurableEmbedding.subtype_coe hKm).comap_apply]; exact measure_lt_top _ _⟩
  have hrestr : (volume.restrict S).restrict (closure S) = volume.restrict S := by
    rw [Measure.restrict_restrict hKm, inter_eq_right.2 subset_closure]
  have hsub : ∀ f : Sp 2 → ℝ≥0∞, ∫⁻ x : closure S, f x ∂μ' = ∫⁻ x in S, f x := fun f => by
    rw [lintegral_subtype_comap hKm, hrestr]
  have hfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hF : Continuous fun x : closure S => fderiv ℝ ψ x := hfd.comp continuous_subtype_val
  rw [← hsub (fun y => W0 W (fderiv ℝ ψ y)),
    lintegral_W0_eq_iInf μ' hp hW hdetW hgrowth hF fun x => hrank x x.2]
  refine le_iInf fun j => le_iInf₂ fun φ hφ => ?_
  -- Prolongement de Tietze de `φ`.
  obtain ⟨g, hgc, hgφ⟩ : ∃ g : Sp 2 → V3, Continuous g ∧ ∀ x : closure S, g x = φ x := by
    obtain ⟨ge, hge⟩ := ContinuousMap.exists_restrict_eq isClosed_closure ⟨φ, hφ.1⟩
    exact ⟨ge, ge.continuous, fun x => DFunLike.congr_fun hge x⟩
  have hint : (∫⁻ x, W (aug (fderiv ℝ ψ x) (φ x)) ∂μ') =
      ∫⁻ x in S, W (aug (fderiv ℝ ψ x) (g x)) := by
    rw [← hsub]; exact lintegral_congr fun x => by rw [hgφ]
  rw [hint]
  -- `det(∇ψ | g) ≥ 1/(j+1)` partout sur `Σ̄`.
  have hDc : Continuous fun x => wedge (fderiv ℝ ψ x) ⬝ᵥ g x :=
    (continuous_wedge.comp hfd).dotProduct hgc
  have hlow : ∀ x ∈ closure S, 1 / ((j : ℝ) + 1) ≤ wedge (fderiv ℝ ψ x) ⬝ᵥ g x := by
    have hae : ∀ᵐ (x : closure S) ∂μ', 1 / ((j : ℝ) + 1) ≤ wedge (fderiv ℝ ψ x) ⬝ᵥ g x :=
      hφ.2.mono fun x hx => by rw [mem_Lam] at hx; rw [hgφ]; exact hx
    have h2 := (ae_restrict_iff_subtype (μ := volume.restrict S) hKm
      (p := fun y => 1 / ((j : ℝ) + 1) ≤ wedge (fderiv ℝ ψ y) ⬝ᵥ g y)).2 hae
    rw [hrestr] at h2
    exact le_of_ae_restrict_open hSo hDc h2
  exact limsup_energyRed_le_of_continuous hp hW hgrowth hSo.measurableSet hSb hψ hψL
    hgc (by positivity) hlow

end Sec3

end Det3D2D
