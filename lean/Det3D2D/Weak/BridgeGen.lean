/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Pont faible/`Lᵖ` pour un intégrande coercif quelconque** : pour `f : 𝕄^{m×N} → [0,∞]` avec
`f(F) ≥ C|F|ᵖ`, `1 < p` et `Ω ⊂ ℝᴺ` ouvert borné à bord lipschitzien, la relaxée de
`∫_Ω f(∇·)` pour la convergence faible de `W^{1,p}` (`IWeakRelax`) coïncide avec sa relaxée `Lᵖ`
(`IWeakRelax_eq_relaxL`). Généralisation de `IbarWeak_eq_Ibar`.
-/
import Det3D2D.Section2.Cited

set_option maxHeartbeats 1000000

open Set Filter Topology MeasureTheory Homogenization Det3D2D.Sec3 Det3D2D.Sec2
open scoped ENNReal NNReal

namespace Det3D2D

namespace Weak

variable {N m : ℕ} {Ω : Set (Sp N)}

/-- The internal dot-product formulation of weak `Lᵖ` convergence implies the
continuous-dual formulation used by the membrane paper. -/
theorem citedWeakLpTendsto_of_weakLpTendsto
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f : ℕ → Sp N → Tgt m} {f₀ : Sp N → Tgt m}
    (hweak : WeakLpTendsto q Ω f f₀) :
    BenBelgacemBennequin.WeakLpTendsto p Ω f f₀ := by
  intro q' ℓ hconj hℓ
  have hconj' : ENNReal.HolderConjugate p q' :=
    (ENNReal.holderConjugate_iff).2 hconj
  letI : ENNReal.HolderConjugate p q' := hconj'
  let coords : (Tgt m →L[ℝ] ℝ) →L[ℝ] Tgt m :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  let φ : Sp N → Tgt m := fun x => coords (ℓ x)
  have hφ : MemLp φ q' (volume.restrict Ω) := coords.comp_memLp' hℓ
  have hq : q = q' := ENNReal.HolderConjugate.unique p q q'
  have hφ' : MemLp φ q (volume.restrict Ω) := by simpa [hq] using hφ
  have htest (x : Sp N) (z : Tgt m) : ℓ x z = z ⬝ᵥ φ x := by
    classical
    rw [show z = ∑ i : Fin m, z i • (Pi.single i (1 : ℝ)) by
      ext j
      simp [Pi.single_apply]]
    rw [map_sum]
    simp [φ, coords, dotProduct, Pi.single_apply]
  have hseq : (fun n => ∫ x in Ω, ℓ x (f n x)) =
      fun n => ∫ x in Ω, f n x ⬝ᵥ φ x := by
    funext n
    apply integral_congr_ae
    exact Eventually.of_forall fun x => htest x (f n x)
  have hlim := hweak φ hφ'
  rw [hseq]
  convert hlim using 1
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => htest x (f₀ x)

/-- The coordinate-test formulation for matrix fields implies the continuous-dual
formulation, provided the fields themselves belong to `Lᵖ`. -/
theorem citedWeakLpTendstoMat_of_weakLpTendstoMat
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {g : ℕ → Sp N → Mat m N} {g₀ : Sp N → Mat m N}
    (hweak : WeakLpTendstoMat q Ω g g₀)
    (hg : ∀ n, MemLp (g n) p (volume.restrict Ω))
    (hg₀ : MemLp g₀ p (volume.restrict Ω)) :
    BenBelgacemBennequin.WeakLpTendsto p Ω g g₀ := by
  intro q' ℓ hconj hℓ
  have hconj' : ENNReal.HolderConjugate p q' :=
    (ENNReal.holderConjugate_iff).2 hconj
  letI : ENNReal.HolderConjugate p q' := hconj'
  let basis (ij : Fin m × Fin N) : Mat m N :=
    (matCoordEquiv m N).symm (Pi.single ij (1 : ℝ))
  let coords : (Mat m N →L[ℝ] ℝ) →L[ℝ] (Fin m × Fin N → ℝ) :=
    ContinuousLinearMap.pi fun ij =>
      ContinuousLinearMap.apply ℝ ℝ (basis ij)
  let φ : Sp N → Mat m N := fun x => (matCoordEquiv m N).symm (coords (ℓ x))
  have hφ0 : MemLp (fun x => coords (ℓ x)) q' (volume.restrict Ω) :=
    by simpa only [Function.comp_def] using (coords.comp_memLp' hℓ)
  have hφ : MemLp φ q' (volume.restrict Ω) := by
    simpa [φ, Function.comp_def] using
      (matCoordEquiv m N).symm.toContinuousLinearMap.comp_memLp' hφ0
  have hq : q = q' := ENNReal.HolderConjugate.unique p q q'
  have hφ' : MemLp φ q (volume.restrict Ω) := by simpa [hq] using hφ
  have hcoord (A : Mat m N) (i : Fin m) (j : Fin N) :
      matCoordEquiv m N A (i, j) = mcoef A i j := by
    rw [matCoordEquiv_apply]
    rfl
  have hrepr (A : Mat m N) :
      A = ∑ ij : Fin m × Fin N, mcoef A ij.1 ij.2 • basis ij := by
    calc
      A = (matCoordEquiv m N).symm (matCoordEquiv m N A) := by simp
      _ = (matCoordEquiv m N).symm
          (∑ ij : Fin m × Fin N, mcoef A ij.1 ij.2 • Pi.single ij (1 : ℝ)) := by
            congr 1
            ext ij
            rw [hcoord]
            simp [Pi.single_apply]
      _ = ∑ ij : Fin m × Fin N, mcoef A ij.1 ij.2 • basis ij := by
            simp [basis, map_sum]
  have hφcoord (x : Sp N) (i : Fin m) (j : Fin N) :
      mcoef (φ x) i j = ℓ x (basis (i, j)) := by
    rw [← hcoord]
    simp [φ, basis, coords]
  have htest (x : Sp N) (A : Mat m N) :
      ℓ x A = ∑ ij : Fin m × Fin N, mcoef A ij.1 ij.2 * mcoef (φ x) ij.1 ij.2 := by
    calc
      ℓ x A = ℓ x (∑ ij : Fin m × Fin N,
          mcoef A ij.1 ij.2 • basis ij) := congrArg (ℓ x) (hrepr A)
      _ = ∑ ij : Fin m × Fin N,
          mcoef A ij.1 ij.2 * ℓ x (basis ij) := by simp [map_sum]
      _ = ∑ ij : Fin m × Fin N,
          mcoef A ij.1 ij.2 * mcoef (φ x) ij.1 ij.2 := by
            apply Finset.sum_congr rfl
            intro ij _
            rw [← hφcoord]
  have hsum (n : ℕ) :
      ∫ x in Ω, ℓ x (g n x) =
        ∑ ij : Fin m × Fin N, ∫ x in Ω,
          mcoef (g n x) ij.1 ij.2 * mcoef (φ x) ij.1 ij.2 := by
    have hI : ∀ ij ∈ (Finset.univ : Finset (Fin m × Fin N)),
        Integrable (fun x => mcoef (g n x) ij.1 ij.2 * mcoef (φ x) ij.1 ij.2)
          (volume.restrict Ω) := by
      intro ij _
      exact integrable_mul_of_holder (memLp_mcoef (hg n) ij.1 ij.2)
        (memLp_mcoef hφ' ij.1 ij.2)
    rw [← integral_finsetSum _ hI]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simpa using htest x (g n x)
  have hsum₀ :
      ∫ x in Ω, ℓ x (g₀ x) =
        ∑ ij : Fin m × Fin N, ∫ x in Ω,
          mcoef (g₀ x) ij.1 ij.2 * mcoef (φ x) ij.1 ij.2 := by
    have hI : ∀ ij ∈ (Finset.univ : Finset (Fin m × Fin N)),
        Integrable (fun x => mcoef (g₀ x) ij.1 ij.2 * mcoef (φ x) ij.1 ij.2)
          (volume.restrict Ω) := by
      intro ij _
      exact integrable_mul_of_holder (memLp_mcoef hg₀ ij.1 ij.2)
        (memLp_mcoef hφ' ij.1 ij.2)
    rw [← integral_finsetSum _ hI]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simpa using htest x (g₀ x)
  have hterms : Tendsto
      (fun n => ∑ ij : Fin m × Fin N, ∫ x in Ω,
        mcoef (g n x) ij.1 ij.2 * mcoef (φ x) ij.1 ij.2) atTop
      (𝓝 (∑ ij : Fin m × Fin N, ∫ x in Ω,
        mcoef (g₀ x) ij.1 ij.2 * mcoef (φ x) ij.1 ij.2)) := by
    refine tendsto_finsetSum _ fun ij _ => ?_
    exact hweak ij.1 ij.2 (fun x => mcoef (φ x) ij.1 ij.2)
      (memLp_mcoef hφ' ij.1 ij.2)
  simpa only [hsum, hsum₀] using hterms

/-- Convert both components of the internal weak `W¹ᵖ` notion to the
continuous-dual formulation of the membrane paper. -/
theorem citedW1pWeakTendsto_of_internal
    {P q : ℝ≥0∞} [ENNReal.HolderConjugate P q]
    {s : ℕ → W1p N m P Ω} {u : W1p N m P Ω}
    (hweak : W1pWeakTendsto q s u) :
    BenBelgacemBennequin.WeakW1pTendsto P Ω s u := by
  exact ⟨citedWeakLpTendsto_of_weakLpTendsto hweak.1,
    citedWeakLpTendstoMat_of_weakLpTendstoMat hweak.2
      (fun n => (s n).memLp_grad) u.memLp_grad⟩

/-- Coercivité d'ordre `p`. -/
def IsCoerciveP (p : ℝ) (f : Mat m N → ℝ≥0∞) : Prop :=
  ∃ C > 0, ∀ F, ENNReal.ofReal (C * ‖F‖ ^ p) ≤ f F

/-- `J(u) = ∫_Ω f(∇u)`. -/
noncomputable def JInt {P : ℝ≥0∞} (f : Mat m N → ℝ≥0∞) (u : W1p N m P Ω) : ℝ≥0∞ :=
  ∫⁻ x in Ω, f (u.grad x)

lemma eLpNorm_grad_le_of_JInt {p : ℝ} (hp0 : 0 < p) {f : Mat m N → ℝ≥0∞}
    (hcoer : IsCoerciveP p f) :
    ∃ C > 0, ∀ (u : W1p N m (ENNReal.ofReal p) Ω) (E : ℝ≥0∞), JInt f u ≤ E →
      eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict Ω) ≤
        (E / ENNReal.ofReal C) ^ (1 / p) := by
  obtain ⟨C, hC, hCW⟩ := hcoer
  refine ⟨C, hC, fun u E hE => ?_⟩
  have h1 : ENNReal.ofReal C * ∫⁻ x in Ω, ‖u.grad x‖ₑ ^ p ≤ E := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono fun x => ?_) hE
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul hC.le]
    exact hCW _
  have h2 : ∫⁻ x in Ω, ‖u.grad x‖ₑ ^ p ≤ E / ENNReal.ofReal C := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hC)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact h1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  gcongr

/-- Strong `Lᵖ` convergence of the functions together with a uniform `Lᵖ`
bound on their weak gradients implies weak `W¹ᵖ` convergence. -/
theorem W1pWeakTendsto.of_strong_grad_bound {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {q : ℝ≥0∞} [ENNReal.HolderConjugate (ENNReal.ofReal p) q] (hq : q ≠ ∞)
    (hp0 : 0 < p) (hSo : IsOpen Ω) (hSb : Bornology.IsBounded Ω)
    {s : ℕ → W1p N m (ENNReal.ofReal p) Ω} {u : W1p N m (ENNReal.ofReal p) Ω}
    (hconv : Tendsto (fun n => eLpNorm ((s n).toFun - u.toFun)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0))
    {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hB : ∀ n, eLpNorm (s n).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B) :
    W1pWeakTendsto q s u := by
  have hSf : volume Ω ≠ ∞ := hSb.measure_lt_top.ne
  refine ⟨weakLpTendsto_of_strong (fun n => (s n).memLp) u.memLp hconv, ?_⟩
  intro i j φ hφ
  exact tendsto_integral_grad_mul_of_strong hSo hSf hq
    (fun n => (s n).memLp) (fun n => (s n).memLp_grad) (fun n => (s n).weak)
    u.memLp u.memLp_grad u.weak hconv hBt hB i j hφ

lemma IWeakRelax_le {P : ℝ≥0∞} {q : ℝ≥0∞} {f : Mat m N → ℝ≥0∞} {u : W1p N m P Ω}
    {s : ℕ → W1p N m P Ω} (hs : W1pWeakTendsto q s u) :
    IWeakRelax q f u ≤ liminf (fun n => JInt f (s n)) atTop :=
  iInf₂_le_of_le s hs le_rfl

/-- **`Ī_faible ≤ Ī`.** Une suite convergeant dans `Lᵖ`, d'énergie bornée, converge faiblement
dans `W^{1,p}` (coercivité, intégration par parties, densité). -/
theorem IWeakRelax_le_relaxL {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] (hq : q ≠ ∞) {f : Mat m N → ℝ≥0∞}
    (hcoer : IsCoerciveP p f) (hSo : IsOpen Ω) (hSb : Bornology.IsBounded Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) : IWeakRelax q f u ≤ relaxOn univ (JInt f) u := by
  obtain ⟨C, hC, hgrad⟩ := eLpNorm_grad_le_of_JInt (Ω := Ω) hp0 hcoer
  have hSf : volume Ω ≠ ∞ := hSb.measure_lt_top.ne
  refine le_iInf fun s => le_iInf fun _ => le_iInf fun hlim => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hL => ?_
  have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  obtain ⟨φ, hφ, hφL⟩ := exists_subseq_lt hε' hL
  set L := liminf (fun n => JInt f (s n)) atTop
  set t : ℕ → W1p N m (ENNReal.ofReal p) Ω := fun k => s (φ k)
  have ht : Tendsto t atTop (𝓝 u) := hlim.comp hφ.tendsto_atTop
  set B : ℝ≥0∞ := ((L + ε) / ENNReal.ofReal C) ^ (1 / p)
  have hBt : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hL.ne, by exact_mod_cast ENNReal.coe_ne_top⟩)
      (by simpa using hC))
  have hB : ∀ k, eLpNorm (t k).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B :=
    fun k => hgrad _ _ (hφL k).le
  have hconv : Tendsto (fun k => eLpNorm ((t k).toFun - u.toFun) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have := tendsto_iff_edist_tendsto_0.1 ht
    simpa [W1p.edist_def] using this
  have hweak : W1pWeakTendsto q t u :=
    ⟨weakLpTendsto_of_strong (fun k => (t k).memLp) u.memLp hconv,
      fun i j ψ hψ => tendsto_integral_grad_mul_of_strong hSo hSf hq (fun k => (t k).memLp)
        (fun k => (t k).memLp_grad) (fun k => (t k).weak) u.memLp u.memLp_grad u.weak hconv hBt
        hB i j hψ⟩
  calc IWeakRelax q f u ≤ liminf (fun k => JInt f (t k)) atTop := IWeakRelax_le hweak
    _ ≤ L + ε := liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hφL k).le)

/-- **Faible ⇒ fort (Rellich).** Sur un ouvert borné à bord lipschitzien, une suite de
`W^{1,p}` convergeant faiblement dans `Lᵖ`, de gradients bornés dans `Lᵖ`, converge dans `Lᵖ`. -/
theorem tendsto_of_weakLp_of_grad_bdd [NeZero N] {p : ℝ} (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞} [ENNReal.HolderConjugate (ENNReal.ofReal p) q]
    [Fact (1 ≤ q)] (hSo : IsOpen Ω) (hSb : Bornology.IsBounded Ω)
    (hSL : HasLipschitzBoundary Ω) {t : ℕ → W1p N m (ENNReal.ofReal p) Ω}
    {u : W1p N m (ENNReal.ofReal p) Ω}
    (hwkT : WeakLpTendsto q Ω (fun k => (t k).toFun) u.toFun) {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hB : ∀ k, eLpNorm (t k).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B) :
    Tendsto t atTop (𝓝 u) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
  have hSm : MeasurableSet Ω := hSo.measurableSet
  have hSf : volume Ω ≠ ∞ := hSb.measure_lt_top.ne
  set μ := volume.restrict Ω
  -- la suite des différences (représentants mesurables)
  have hD : ∀ k, MemLp ((t k).toFun - u.toFun) (ENNReal.ofReal p) μ := fun k => (t k).memLp.sub u.memLp
  set w : ℕ → Sp N → Tgt m := fun k => (hD k).1.mk _ with hwdef
  have hwae : ∀ k, (t k).toFun - u.toFun =ᵐ[μ] w k := fun k => (hD k).1.ae_eq_mk
  have hwm : ∀ k, Measurable (w k) := fun k => (hD k).1.stronglyMeasurable_mk.measurable
  have hwL : ∀ k, MemLp (w k) (ENNReal.ofReal p) μ := fun k => (hD k).ae_eq (hwae k)
  set G : ℕ → Sp N → Mat m N := fun k => (t k).grad - u.grad
  have hGL : ∀ k, MemLp (G k) (ENNReal.ofReal p) μ := fun k => (t k).memLp_grad.sub u.memLp_grad
  have hweak : ∀ k, HasWeakGrad Ω (w k) (G k) := by
    intro k
    have h := HasWeakGrad.add (P := (ENNReal.ofReal p)) hSo hSb (t k).memLp (t k).memLp_grad
      (u.memLp.const_smul (-1 : ℝ)) (u.memLp_grad.const_smul (-1 : ℝ)) (t k).weak
      (u.weak.const_smul (-1))
    have h' : HasWeakGrad Ω ((t k).toFun - u.toFun) (G k) := by
      convert h using 1 <;> (funext y; simp [G, sub_eq_add_neg, neg_smul, one_smul])
    exact hasWeakGrad_congr_ae hSm h' (hwae k)
  have hwk : WeakLpTendsto q Ω w 0 := by
    intro ψ hψ
    have h := hwkT ψ hψ
    rw [← tendsto_sub_nhds_zero_iff] at h
    have h' := h
    simp only [Pi.zero_apply, zero_dotProduct, integral_zero]
    refine h'.congr fun k => ?_
    rw [← integral_sub (integrable_dotProduct (t k).memLp hψ)
      (integrable_dotProduct u.memLp hψ)]
    refine integral_congr_ae ?_
    filter_upwards [hwae k] with x hx
    rw [← hx, Pi.sub_apply, sub_dotProduct]
  obtain ⟨M, hMt, hM⟩ := exists_lintegral_bound_of_weak hSf hwm hwL hwk
  set B2 : ℝ≥0∞ := B + eLpNorm u.grad (ENNReal.ofReal p) μ
  have hB2t : B2 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hBt, u.memLp_grad.eLpNorm_ne_top⟩
  have hGB : ∀ k, ∫⁻ x in Ω, ‖G k x‖ₑ ^ p ≤ B2 ^ p := by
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
  have hlim := tendsto_lintegral_of_weak (N := N) hp1 hSo hSb hSL hwm hwL hGL hweak
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hB2t) hGB hMt hM hwk
  rw [tendsto_iff_edist_tendsto_0]
  have : ∀ k, edist (t k) u = (∫⁻ x in Ω, ‖w k x‖ₑ ^ p) ^ (1 / p) := by
    intro k
    rw [W1p.edist_def, eLpNorm_congr_ae (hwae k), eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by simpa using hp0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  simp_rw [this]
  have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this

/-- **`Ī ≤ Ī_faible`.** Une suite faiblement convergente dans `W^{1,p}`, d'énergie bornée,
converge dans `Lᵖ` (Banach–Steinhaus et `tendsto_lintegral_of_weak`). -/
theorem relaxL_le_IWeakRelax [NeZero N] {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] {f : Mat m N → ℝ≥0∞}
    (hcoer : IsCoerciveP p f) (hSo : IsOpen Ω) (hSb : Bornology.IsBounded Ω)
    (hSL : HasLipschitzBoundary Ω) (u : W1p N m (ENNReal.ofReal p) Ω) :
    relaxOn univ (JInt f) u ≤ IWeakRelax q f u := by
  obtain ⟨C, hC, hgrad⟩ := eLpNorm_grad_le_of_JInt (Ω := Ω) hp0 hcoer
  set μ := volume.restrict Ω
  refine le_iInf fun s => le_iInf fun hs => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hL => ?_
  have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  obtain ⟨φ, hφ, hφL⟩ := exists_subseq_lt hε' hL
  set L := liminf (fun n => JInt f (s n)) atTop
  set t : ℕ → W1p N m (ENNReal.ofReal p) Ω := fun k => s (φ k)
  set B : ℝ≥0∞ := ((L + ε) / ENNReal.ofReal C) ^ (1 / p)
  have hBt : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hL.ne, by exact_mod_cast ENNReal.coe_ne_top⟩)
      (by simpa using hC))
  have hB : ∀ k, eLpNorm (t k).grad (ENNReal.ofReal p) μ ≤ B := fun k => hgrad _ _ (hφL k).le
  have hconv : Tendsto t atTop (𝓝 u) :=
    tendsto_of_weakLp_of_grad_bdd hp0 hSo hSb hSL
      (fun ψ hψ => (hs.1 ψ hψ).comp hφ.tendsto_atTop) hBt hB
  calc relaxOn univ (JInt f) u ≤ liminf (fun k => JInt f (t k)) atTop :=
        relaxOn_le (fun _ => mem_univ _) hconv
    _ ≤ L + ε := liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hφL k).le)

/-- **Les deux relaxées coïncident.** -/
theorem IWeakRelax_eq_relaxL [NeZero N] {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {q : ℝ≥0∞} [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {f : Mat m N → ℝ≥0∞} (hcoer : IsCoerciveP p f) (hSo : IsOpen Ω)
    (hSb : Bornology.IsBounded Ω) (hSL : HasLipschitzBoundary Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) :
    IWeakRelax q f u = relaxOn univ (JInt f) u :=
  le_antisymm (IWeakRelax_le_relaxL hp0 hq hcoer hSo hSb u)
    (relaxL_le_IWeakRelax hp0 hcoer hSo hSb hSL u)

end Weak

end Det3D2D
