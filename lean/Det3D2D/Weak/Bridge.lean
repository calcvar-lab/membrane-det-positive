/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Relaxée faible et relaxée `Lᵖ`.** L'article définit `Ī` par la convergence faible de
`W^{1,p}(Σ;ℝ³)` (`DefFunctRelax`), le Lean par la convergence `Lᵖ` des fonctions (topologie de
`W1p`). Sous coercivité de `W` et pour `1 < p`, `Σ` ouvert borné à bord lipschitzien, les deux
coïncident (`IbarWeak_eq_Ibar`).

* `W1pWeakTendsto q s u` : convergence faible dans `W^{1,p}` (fonctions et coefficients des
  gradients testés contre `L^q`, `q` conjugué de `p`) ;
* `IbarWeak q W u = inf { liminf 𝓘(uₙ) : uₙ ⇀ u faiblement dans W^{1,p} }` ;
* `IbarWeak_le_Ibar` : une suite qui converge dans `Lᵖ` à énergie bornée converge faiblement
  (intégration par parties et densité) ;
* `Ibar_le_IbarWeak` : une suite faiblement convergente à énergie bornée converge dans `Lᵖ`
  (Banach–Steinhaus et `tendsto_lintegral_of_weak`).
-/
import Det3D2D.Weak.WeakGrad
import Det3D2D.Section3.Theorem37
import Homogenization.Step3

open Set Filter Topology MeasureTheory Metric Homogenization Det3D2D.Sec3
open scoped ENNReal NNReal

namespace Det3D2D

namespace Weak

variable {N m : ℕ}

/-! ### Convergence faible dans `W^{1,p}` -/

/-- Convergence faible des gradients : chaque coefficient `(gₙ)_{ij}` converge faiblement dans
`Lᵖ(Ω)` (testé contre `L^q(Ω)`). -/
def WeakLpTendstoMat (q : ℝ≥0∞) (Ω : Set (Sp N)) (g : ℕ → Sp N → Mat m N)
    (g₀ : Sp N → Mat m N) : Prop :=
  ∀ i j, ∀ φ : Sp N → ℝ, MemLp φ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, mcoef (g n x) i j * φ x) atTop
      (𝓝 (∫ x in Ω, mcoef (g₀ x) i j * φ x))

/-- **Convergence faible dans `W^{1,p}(Ω;ℝᵐ)`.** -/
def W1pWeakTendsto {P : ℝ≥0∞} (q : ℝ≥0∞) {Ω : Set (Sp N)} (s : ℕ → W1p N m P Ω)
    (u : W1p N m P Ω) : Prop :=
  WeakLpTendsto q Ω (fun n => (s n).toFun) u.toFun ∧
    WeakLpTendstoMat q Ω (fun n => (s n).grad) u.grad

/-- La convergence forte dans `Lᵖ` entraîne la convergence faible. -/
theorem weakLpTendsto_of_strong {Ω : Set (Sp N)} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f : ℕ → Sp N → Tgt m} {f₀ : Sp N → Tgt m} (hf : ∀ k, MemLp (f k) p (volume.restrict Ω))
    (hf₀ : MemLp f₀ p (volume.restrict Ω))
    (hconv : Tendsto (fun k => eLpNorm (f k - f₀) p (volume.restrict Ω)) atTop (𝓝 0)) :
    WeakLpTendsto q Ω f f₀ := by
  intro φ hφ
  set μ := volume.restrict Ω
  rw [← tendsto_sub_nhds_zero_iff]
  have heq : ∀ k, (∫ x in Ω, f k x ⬝ᵥ φ x) - ∫ x in Ω, f₀ x ⬝ᵥ φ x =
      ∑ i, ∫ x in Ω, (f k x i - f₀ x i) * φ x i := by
    intro k
    have hI : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun x => (f k x i - f₀ x i) * φ x i) μ := fun i _ =>
      integrable_mul_of_holder ((memLp_apply (hf k) i).sub (memLp_apply hf₀ i))
        (memLp_apply hφ i)
    rw [← integral_sub (integrable_dotProduct (hf k) hφ) (integrable_dotProduct hf₀ hφ),
      ← integral_finsetSum _ hI]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show f k x ⬝ᵥ φ x - f₀ x ⬝ᵥ φ x = ∑ i, (f k x i - f₀ x i) * φ x i
    simp only [dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  rw [tendsto_congr heq, show (0 : ℝ) = ∑ _i : Fin m, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine squeeze_zero_norm (a := fun k => (eLpNorm (fun x => φ x i) q μ).toReal *
    (eLpNorm (f k - f₀) p μ).toReal) (fun k => ?_) ?_
  · rw [Real.norm_eq_abs]
    refine (abs_integral_mul_le ((memLp_apply (hf k) i).sub (memLp_apply hf₀ i))
      (memLp_apply hφ i)).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ((hf k).sub hf₀).eLpNorm_ne_top
      (eLpNorm_mono fun x => norm_le_pi_norm ((f k - f₀) x) i)) ENNReal.toReal_nonneg
  · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa using this.const_mul (eLpNorm (fun x => φ x i) q μ).toReal

/-! ### Coercivité -/

lemma norm_le_norm_aug_left (ξ : M32) (ζ : V3) : ‖ξ‖ ≤ ‖aug ξ ζ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  set x : Sp 3 := Fin.snoc y 0
  have hx : (fun i : Fin 2 => x (Fin.castSucc i)) = y := by
    funext i; simp [x]
  have hx2 : x 2 = 0 := Fin.snoc_last (α := fun _ : Fin 3 => ℝ) (0 : ℝ) y
  have hnx : ‖x‖ ≤ ‖y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun k => ?_
    refine Fin.lastCases ?_ (fun i => ?_) k
    · show ‖(Fin.snoc y 0 : Fin 3 → ℝ) (Fin.last 2)‖ ≤ ‖y‖
      rw [Fin.snoc_last, norm_zero]; exact norm_nonneg _
    · show ‖(Fin.snoc y 0 : Fin 3 → ℝ) (Fin.castSucc i)‖ ≤ ‖y‖
      rw [Fin.snoc_castSucc]; exact norm_le_pi_norm y i
  have := (aug ξ ζ).le_opNorm x
  rw [aug_apply, hx, hx2, zero_smul, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left hnx (norm_nonneg _))

lemma W0_coercive {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} (hcoer : IsCoercive3 p W) :
    ∃ C > 0, ∀ ξ, ENNReal.ofReal (C * ‖ξ‖ ^ p) ≤ W0 W ξ := by
  obtain ⟨C, hC, hCW⟩ := hcoer
  refine ⟨C, hC, fun ξ => le_iInf fun ζ => (ENNReal.ofReal_le_ofReal ?_).trans (hCW _)⟩
  gcongr
  exact norm_le_norm_aug_left ξ ζ

/-- Borne du gradient par l'énergie. -/
lemma eLpNorm_grad_le_of_I0 {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} (hcoer : IsCoercive3 p W)
    {S : Set (Sp 2)} :
    ∃ C > 0, ∀ (u : W1p 2 3 (ENNReal.ofReal p) S) (E : ℝ≥0∞), I0 W u ≤ E →
      eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict S) ≤
        (E / ENNReal.ofReal C) ^ (1 / p) := by
  obtain ⟨C, hC, hCW⟩ := W0_coercive hp0 hcoer
  refine ⟨C, hC, fun u E hE => ?_⟩
  have h1 : ENNReal.ofReal C * ∫⁻ x in S, ‖u.grad x‖ₑ ^ p ≤ E := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono fun x => ?_) hE
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul hC.le]
    exact hCW _
  have h2 : ∫⁻ x in S, ‖u.grad x‖ₑ ^ p ≤ E / ENNReal.ofReal C := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hC)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact h1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  gcongr

/-! ### La relaxée faible -/

variable {P : ℝ≥0∞} [Fact (1 ≤ P)] {S : Set (Sp 2)}

/-- `Ī` au sens de l'article : relaxée pour la convergence faible de `W^{1,p}`. -/
noncomputable def IbarWeak (q : ℝ≥0∞) (W : M33 → ℝ≥0∞) (u : W1p 2 3 P S) : ℝ≥0∞ :=
  ⨅ (s : ℕ → W1p 2 3 P S) (_ : W1pWeakTendsto q s u), liminf (fun n => I0 W (s n)) atTop

omit [Fact (1 ≤ P)] in
lemma IbarWeak_le {q : ℝ≥0∞} {W : M33 → ℝ≥0∞} {u : W1p 2 3 P S} {s : ℕ → W1p 2 3 P S}
    (hs : W1pWeakTendsto q s u) : IbarWeak q W u ≤ liminf (fun n => I0 W (s n)) atTop :=
  iInf₂_le_of_le s hs le_rfl

/-- Extraction d'une sous-suite d'énergie `< L + ε`. -/
lemma exists_subseq_lt {a : ℕ → ℝ≥0∞} {ε : ℝ≥0∞} (hε : 0 < ε)
    (hL : liminf a atTop < ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, a (φ k) < liminf a atTop + ε :=
  extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL.ne hε.ne'))

/-- **`Ī_faible ≤ Ī`.** Une suite convergeant dans `Lᵖ`, d'énergie bornée, converge faiblement
dans `W^{1,p}` (coercivité, intégration par parties, densité). -/
theorem IbarWeak_le_Ibar {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] (hq : q ≠ ∞) {W : M33 → ℝ≥0∞}
    (hcoer : IsCoercive3 p W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) : IbarWeak q W u ≤ Ibar W u := by
  obtain ⟨C, hC, hgrad⟩ := eLpNorm_grad_le_of_I0 (S := S) hp0 hcoer
  have hSf : volume S ≠ ∞ := hSb.measure_lt_top.ne
  refine le_iInf fun s => le_iInf fun _ => le_iInf fun hlim => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hL => ?_
  have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  obtain ⟨φ, hφ, hφL⟩ := exists_subseq_lt hε' hL
  set L := liminf (fun n => I0 W (s n)) atTop
  set t : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun k => s (φ k)
  have ht : Tendsto t atTop (𝓝 u) := hlim.comp hφ.tendsto_atTop
  set B : ℝ≥0∞ := ((L + ε) / ENNReal.ofReal C) ^ (1 / p)
  have hBt : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hL.ne, by exact_mod_cast ENNReal.coe_ne_top⟩)
      (by simpa using hC))
  have hB : ∀ k, eLpNorm (t k).grad (ENNReal.ofReal p) (volume.restrict S) ≤ B :=
    fun k => hgrad _ _ (hφL k).le
  have hconv : Tendsto (fun k => eLpNorm ((t k).toFun - u.toFun) (ENNReal.ofReal p)
      (volume.restrict S)) atTop (𝓝 0) := by
    have := tendsto_iff_edist_tendsto_0.1 ht
    simpa [W1p.edist_def] using this
  have hweak : W1pWeakTendsto q t u :=
    ⟨weakLpTendsto_of_strong (fun k => (t k).memLp) u.memLp hconv,
      fun i j ψ hψ => tendsto_integral_grad_mul_of_strong hSo hSf hq (fun k => (t k).memLp)
        (fun k => (t k).memLp_grad) (fun k => (t k).weak) u.memLp u.memLp_grad u.weak hconv hBt
        hB i j hψ⟩
  calc IbarWeak q W u ≤ liminf (fun k => I0 W (t k)) atTop := IbarWeak_le hweak
    _ ≤ L + ε := liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hφL k).le)

/-! ### `Ī ≤ Ī_faible` -/

omit [Fact (1 ≤ P)] in
lemma hasWeakGrad_congr_ae {U : Set (Sp N)} (hU : MeasurableSet U) {f f' : Sp N → Tgt m}
    {g : Sp N → Mat m N} (h : HasWeakGrad U f g) (hf : f =ᵐ[volume.restrict U] f') :
    HasWeakGrad U f' g := by
  intro ψ hψ hcs hsupp v
  rw [← h ψ hψ hcs hsupp v]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hU).1 hf] with y hy
  by_cases hyU : y ∈ U
  · rw [hy hyU]
  · have : fderiv ℝ ψ y = 0 := by
      by_contra h'; exact hyU (hsupp (support_fderiv_subset ℝ h'))
    simp [this]

/-- **`Ī ≤ Ī_faible`.** Une suite faiblement convergente dans `W^{1,p}`, d'énergie bornée,
converge dans `Lᵖ` (Banach–Steinhaus et `tendsto_lintegral_of_weak`). -/
theorem Ibar_le_IbarWeak {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] {W : M33 → ℝ≥0∞}
    (hcoer : IsCoercive3 p W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) (u : W1p 2 3 (ENNReal.ofReal p) S) :
    Ibar W u ≤ IbarWeak q W u := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
  obtain ⟨C, hC, hgrad⟩ := eLpNorm_grad_le_of_I0 (S := S) hp0 hcoer
  have hSm : MeasurableSet S := hSo.measurableSet
  have hSf : volume S ≠ ∞ := hSb.measure_lt_top.ne
  set μ := volume.restrict S
  refine le_iInf fun s => le_iInf fun hs => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hL => ?_
  have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  obtain ⟨φ, hφ, hφL⟩ := exists_subseq_lt hε' hL
  set L := liminf (fun n => I0 W (s n)) atTop
  set t : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun k => s (φ k)
  set B : ℝ≥0∞ := ((L + ε) / ENNReal.ofReal C) ^ (1 / p)
  have hBt : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hL.ne, by exact_mod_cast ENNReal.coe_ne_top⟩)
      (by simpa using hC))
  have hB : ∀ k, eLpNorm (t k).grad (ENNReal.ofReal p) μ ≤ B := fun k => hgrad _ _ (hφL k).le
  -- la suite des différences (représentants mesurables)
  have hD : ∀ k, MemLp ((t k).toFun - u.toFun) (ENNReal.ofReal p) μ := fun k => (t k).memLp.sub u.memLp
  set w : ℕ → Sp 2 → Tgt 3 := fun k => (hD k).1.mk _ with hwdef
  have hwae : ∀ k, (t k).toFun - u.toFun =ᵐ[μ] w k := fun k => (hD k).1.ae_eq_mk
  have hwm : ∀ k, Measurable (w k) := fun k => (hD k).1.stronglyMeasurable_mk.measurable
  have hwL : ∀ k, MemLp (w k) (ENNReal.ofReal p) μ := fun k => (hD k).ae_eq (hwae k)
  set G : ℕ → Sp 2 → Mat 3 2 := fun k => (t k).grad - u.grad
  have hGL : ∀ k, MemLp (G k) (ENNReal.ofReal p) μ := fun k => (t k).memLp_grad.sub u.memLp_grad
  have hweak : ∀ k, HasWeakGrad S (w k) (G k) := by
    intro k
    have h := HasWeakGrad.add (P := (ENNReal.ofReal p)) hSo hSb (t k).memLp (t k).memLp_grad
      (u.memLp.const_smul (-1 : ℝ)) (u.memLp_grad.const_smul (-1 : ℝ)) (t k).weak
      (u.weak.const_smul (-1))
    have h' : HasWeakGrad S ((t k).toFun - u.toFun) (G k) := by
      convert h using 1 <;> (funext y; simp [G, sub_eq_add_neg, neg_smul, one_smul])
    exact hasWeakGrad_congr_ae hSm h' (hwae k)
  have hwk : WeakLpTendsto q S w 0 := by
    intro ψ hψ
    have h := hs.1 ψ hψ
    rw [← tendsto_sub_nhds_zero_iff] at h
    have h' := h.comp hφ.tendsto_atTop
    simp only [Pi.zero_apply, zero_dotProduct, integral_zero]
    refine h'.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [← integral_sub (integrable_dotProduct (s (φ k)).memLp hψ)
      (integrable_dotProduct u.memLp hψ)]
    refine integral_congr_ae ?_
    filter_upwards [hwae k] with x hx
    rw [← hx, Pi.sub_apply, sub_dotProduct]
  obtain ⟨M, hMt, hM⟩ := exists_lintegral_bound_of_weak hSf hwm hwL hwk
  set B2 : ℝ≥0∞ := B + eLpNorm u.grad (ENNReal.ofReal p) μ
  have hB2t : B2 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hBt, u.memLp_grad.eLpNorm_ne_top⟩
  have hGB : ∀ k, ∫⁻ x in S, ‖G k x‖ₑ ^ p ≤ B2 ^ p := by
    intro k
    have h1 : eLpNorm (G k) (ENNReal.ofReal p) μ ≤ B2 :=
      (eLpNorm_sub_le (t k).memLp_grad.1 u.memLp_grad.1 (Fact.out)).trans
        (add_le_add_left (hB k) _)
    have h2 := lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := G k) (μ := μ) hp0
    have h3 : eLpNorm' (G k) p μ = eLpNorm (G k) (ENNReal.ofReal p) μ := by
      rw [eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le]
    rw [h2, h3]
    gcongr
  have hlim := tendsto_lintegral_of_weak (N := 2) hp1 hSo hSb hSL hwm hwL hGL hweak
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hB2t) hGB hMt hM hwk
  have hconv : Tendsto t atTop (𝓝 u) := by
    rw [tendsto_iff_edist_tendsto_0]
    have : ∀ k, edist (t k) u = (∫⁻ x in S, ‖w k x‖ₑ ^ p) ^ (1 / p) := by
      intro k
      rw [W1p.edist_def, eLpNorm_congr_ae (hwae k), eLpNorm_eq_lintegral_rpow_enorm_toReal
        (by simpa using hp0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    simp_rw [this]
    have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hlim
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  calc Ibar W u ≤ liminf (fun k => I0 W (t k)) atTop :=
        relaxOn_le (fun _ => mem_univ _) hconv
    _ ≤ L + ε := liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hφL k).le)

/-- **Les deux relaxées coïncident** (coercivité, `1 < p`, `Σ` ouvert borné à bord
lipschitzien). -/
theorem IbarWeak_eq_Ibar {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {W : M33 → ℝ≥0∞} (hcoer : IsCoercive3 p W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) (u : W1p 2 3 (ENNReal.ofReal p) S) :
    IbarWeak q W u = Ibar W u :=
  le_antisymm (IbarWeak_le_Ibar hp0 hq hcoer hSo hSb u)
    (Ibar_le_IbarWeak hp0 hcoer hSo hSb hSL u)

end Weak

end Det3D2D
