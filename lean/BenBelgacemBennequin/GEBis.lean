import BenBelgacemBennequin.GEVectorField
import BenBelgacemBennequin.GEMollify
import BenBelgacemBennequin.FinalReduction

/-!
# Theorem GEapproxTheo-bis (Gromov–Eliashberg) from Whitney's theorem

`replace_step` is Steps 1–3 (and 3.1–3.3) of the article: starting from an
immersion `g ⊕ h` on a compact set `K`, Whitney's theorem gives a typical `h'`
`C¹`-close to `h` (`g ⊕ h'` stays an immersion by Lemma `conservimm`), and
Proposition `approxchampsvecteurs` gives `f'`, `W^{1,p}`-close to a prescribed
`f`, with `f' ⊕ h'` an immersion. Applied twice (first to `x₁ ⊕ (x₂, ψ₃)`, then to
`h₂ ⊕ (h₁, h₃)`) it yields `C^∞` immersions `W^{1,p}`-close to `ψ` (Step 4). The
iterated limits of the article are replaced by an `ε`-budget.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory Homogenization
open scoped ENNReal NNReal

noncomputable section

/-! ### Coordinates -/

/-- Standard basis of `E3`. -/
def e3 (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by simp [e3]

/-- Assembly of three scalar maps. -/
def tri (a b c : E2 → ℝ) : E2 → E3 := fun x => a x • e3 0 + b x • e3 1 + c x • e3 2

/-- Assembly of three linear forms. -/
def triL (A B C : E2 →L[ℝ] ℝ) : E2 →L[ℝ] E3 :=
  A.smulRight (e3 0) + B.smulRight (e3 1) + C.smulRight (e3 2)

theorem hasFDerivAt_tri {a b c : E2 → ℝ} {x : E2} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) :
    HasFDerivAt (tri a b c) (triL (fderiv ℝ a x) (fderiv ℝ b x) (fderiv ℝ c x)) x :=
  ((ha.hasFDerivAt.smul_const _).add (hb.hasFDerivAt.smul_const _)).add
    (hc.hasFDerivAt.smul_const _)

theorem triL_apply_coord (A B C : E2 →L[ℝ] ℝ) (v : E2) :
    triL A B C v 0 = A v ∧ triL A B C v 1 = B v ∧ triL A B C v 2 = C v := by
  simp [triL, e3, PiLp.single_apply]

theorem triL_injective {A B C : E2 →L[ℝ] ℝ}
    (h : ∀ v, A v = 0 → B v = 0 → C v = 0 → v = 0) : Function.Injective (triL A B C) := by
  intro v w hvw
  have hz : triL A B C (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  obtain ⟨h0, h1, h2⟩ := triL_apply_coord A B C (v - w)
  rw [hz] at h0 h1 h2
  exact sub_eq_zero.mp (h _ (by simpa using h0.symm) (by simpa using h1.symm)
    (by simpa using h2.symm))

theorem norm_tri_le (a b c : E2 → ℝ) (x : E2) : ‖tri a b c x‖ ≤ |a x| + |b x| + |c x| := by
  unfold tri
  calc ‖a x • e3 0 + b x • e3 1 + c x • e3 2‖
      ≤ ‖a x • e3 0‖ + ‖b x • e3 1‖ + ‖c x • e3 2‖ := norm_add₃_le
    _ = |a x| + |b x| + |c x| := by simp [norm_smul, norm_e3]

theorem norm_triL_le (A B C : E2 →L[ℝ] ℝ) : ‖triL A B C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ := by
  unfold triL
  calc ‖A.smulRight (e3 0) + B.smulRight (e3 1) + C.smulRight (e3 2)‖
      ≤ ‖A.smulRight (e3 0)‖ + ‖B.smulRight (e3 1)‖ + ‖C.smulRight (e3 2)‖ := norm_add₃_le
    _ = ‖A‖ + ‖B‖ + ‖C‖ := by simp [ContinuousLinearMap.norm_smulRight_apply, norm_e3]

theorem tri_sub (a b c a' b' c' : E2 → ℝ) (x : E2) :
    tri a b c x - tri a' b' c' x =
      tri (fun y => a y - a' y) (fun y => b y - b' y) (fun y => c y - c' y) x := by
  simp only [tri, sub_smul]; abel

theorem triL_sub (A B C A' B' C' : E2 →L[ℝ] ℝ) :
    triL A B C - triL A' B' C' = triL (A - A') (B - B') (C - C') := by
  ext v : 1
  simp only [triL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, sub_smul]
  abel

/-- Coordinates of a map to the plane. -/
def comp2 (h : E2 → E2) (i : Fin 2) : E2 → ℝ := fun x => h x i

/-- A map to the plane from two scalars. -/
def pair (a b : E2 → ℝ) : E2 → E2 := fun x => a x • basisVector 0 + b x • basisVector 1

theorem hasFDerivAt_comp2 {h : E2 → E2} {x : E2} (hh : DifferentiableAt ℝ h x) (i : Fin 2) :
    HasFDerivAt (comp2 h i) ((EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).comp
      (fderiv ℝ h x)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).hasFDerivAt.comp x hh.hasFDerivAt

theorem fderiv_comp2_apply {h : E2 → E2} {x : E2} (hh : DifferentiableAt ℝ h x) (i : Fin 2)
    (v : E2) : fderiv ℝ (comp2 h i) x v = fderiv ℝ h x v i := by
  rw [(hasFDerivAt_comp2 hh i).fderiv]; rfl

theorem hasFDerivAt_pair {a b : E2 → ℝ} {x : E2} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    HasFDerivAt (pair a b)
      ((fderiv ℝ a x).smulRight (basisVector 0) + (fderiv ℝ b x).smulRight (basisVector 1)) x :=
  (ha.hasFDerivAt.smul_const _).add (hb.hasFDerivAt.smul_const _)

theorem fderiv_pair_apply {a b : E2 → ℝ} {x : E2} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (v : E2) (i : Fin 2) :
    fderiv ℝ (pair a b) x v i = if i = 0 then fderiv ℝ a x v else fderiv ℝ b x v := by
  rw [(hasFDerivAt_pair ha hb).fderiv]
  fin_cases i <;> simp [basisVector_apply]

theorem pair_comp2 (h : E2 → E2) : pair (comp2 h 0) (comp2 h 1) = h := by
  funext x; exact (plane_vector_expansion (h x)).symm

theorem contDiff_comp2 {h : E2 → E2} {n : WithTop ℕ∞} (hh : ContDiff ℝ n h) (i : Fin 2) :
    ContDiff ℝ n (comp2 h i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff.comp hh

theorem contDiff_pair {a b : E2 → ℝ} {n : WithTop ℕ∞} (ha : ContDiff ℝ n a)
    (hb : ContDiff ℝ n b) : ContDiff ℝ n (pair a b) :=
  (ha.smul contDiff_const).add (hb.smul contDiff_const)

theorem contDiff_tri {a b c : E2 → ℝ} {n : WithTop ℕ∞} (ha : ContDiff ℝ n a)
    (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) : ContDiff ℝ n (tri a b c) :=
  ((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)

theorem eq_zero_of_coords {w : E2} (h0 : w 0 = 0) (h1 : w 1 = 0) : w = 0 := by
  rw [plane_vector_expansion w, h0, h1]; simp

/-! ### The replacement step -/

/-- **Steps 1–3 of the proof of Theorem GEapproxTheo-bis.** -/
theorem replace_step (hW : WhitneyTypicalDensity) {K : Set E2} (hK : IsCompact K)
    {g : E2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {h : E2 → E2} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hI : ∀ x ∈ K, ImmPairAt g h x) {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h' : E2 → E2, ∃ f' : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) h' ∧ ContDiff ℝ (⊤ : ℕ∞) f' ∧
      (∀ x ∈ K, ‖h' x - h x‖ ≤ δ ∧ ‖fderiv ℝ h' x - fderiv ℝ h x‖ ≤ δ) ∧
      eLpNorm (fun x => f' x - f x) p volume ≤ η ∧
      eLpNorm (fun x => fderiv ℝ f' x - fderiv ℝ f x) p volume ≤ η ∧
      ∀ x ∈ K, ImmPairAt f' h' x := by
  obtain ⟨c, hc, hcK⟩ := exists_immLin_constant hK (hg.continuous_fderiv (by simp))
    (hh.continuous_fderiv (by simp)) hI
  obtain ⟨h', ⟨hh's, hh'0, hh'reg, hh'cusp⟩, hclose⟩ :=
    hW h hh K hK (min δ (c / 2)) (lt_min hδ (by positivity))
  have hI' : ∀ x ∈ K, ImmPairAt g h' x := fun x hx =>
    immLin_of_close (hcK x hx) (lt_of_le_of_lt ((hclose x hx).2.trans (min_le_right _ _))
      (by linarith))
  obtain ⟨f', hf's, hf'v, hf'g, hf'pos⟩ :=
    exists_positive_along_kernel hg hh's hK hI' hh'reg hh'cusp hf hp1 hp hη
  refine ⟨h', f', hh's, hf's, fun x hx => ⟨(hclose x hx).1.trans (min_le_left _ _),
    (hclose x hx).2.trans (min_le_left _ _)⟩, hf'v, hf'g, fun x hx => ?_⟩
  apply immLin_of_pos_kerVecN (hI' x hx)
  intro hdet
  exact hf'pos x hx (by rw [planeJac_eq_det22]; exact hdet)

/-! ### Uniform bounds give `Lᵖ` bounds on a bounded set -/

theorem exists_uniform_budget {U : Set E2} (hUb : Bornology.IsBounded U) {p : ℝ≥0∞}
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ volume U ^ p.toReal⁻¹ * ENNReal.ofReal δ ≤ η := by
  have hM : volume U ^ p.toReal⁻¹ < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (hUb.measure_lt_top).ne
  set M := volume U ^ p.toReal⁻¹
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, by rw [hηt]; exact le_top⟩
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt
  set m := M.toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨η.toReal / (m + 1), by positivity, ?_⟩
  have hMm : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hM.ne).symm
  calc M * ENNReal.ofReal (η.toReal / (m + 1))
      = ENNReal.ofReal (m * (η.toReal / (m + 1))) := by
        rw [hMm, ← ENNReal.ofReal_mul hm0]
    _ ≤ ENNReal.ofReal η.toReal := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
    _ = η := ENNReal.ofReal_toReal hηt

theorem eLpNorm_restrict_le_of_bound {F : Type*} [NormedAddCommGroup F] {U : Set E2}
    (hUm : MeasurableSet U) {p : ℝ≥0∞} {δ : ℝ} {f : E2 → F} (hf : ∀ x ∈ U, ‖f x‖ ≤ δ) :
    eLpNorm f p (volume.restrict U) ≤ volume U ^ p.toReal⁻¹ * ENNReal.ofReal δ := by
  have := eLpNorm_le_of_ae_bound (μ := volume.restrict U) (p := p)
    ((ae_restrict_iff' hUm).mpr (Eventually.of_forall hf))
  rwa [Measure.restrict_apply_univ] at this

theorem eLpNorm_restrict_le_volume {F : Type*} [NormedAddCommGroup F] {U : Set E2}
    {p : ℝ≥0∞} (f : E2 → F) : eLpNorm f p (volume.restrict U) ≤ eLpNorm f p volume :=
  eLpNorm_mono_measure f Measure.restrict_le_self

/-! ### Theorem GEapproxTheo-bis, Euclidean form -/

theorem eLpNorm_add5_le {E : Type*} [NormedAddCommGroup E] {μ : Measure E2} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {f₁ f₂ f₃ f₄ f₅ : E2 → E} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (h₄ : Continuous f₄) (h₅ : Continuous f₅) :
    eLpNorm (f₁ + f₂ + f₃ + f₄ + f₅) p μ ≤
      eLpNorm f₁ p μ + eLpNorm f₂ p μ + eLpNorm f₃ p μ + eLpNorm f₄ p μ + eLpNorm f₅ p μ := by
  have m : ∀ {f : E2 → E}, Continuous f → AEStronglyMeasurable f μ := fun hf =>
    hf.aestronglyMeasurable
  calc eLpNorm (f₁ + f₂ + f₃ + f₄ + f₅) p μ
      ≤ eLpNorm (f₁ + f₂ + f₃ + f₄) p μ + eLpNorm f₅ p μ :=
        eLpNorm_add_le (m (((h₁.add h₂).add h₃).add h₄)) (m h₅) hp1
    _ ≤ eLpNorm (f₁ + f₂ + f₃) p μ + eLpNorm f₄ p μ + eLpNorm f₅ p μ := by
        gcongr; exact eLpNorm_add_le (m ((h₁.add h₂).add h₃)) (m h₄) hp1
    _ ≤ eLpNorm (f₁ + f₂) p μ + eLpNorm f₃ p μ + eLpNorm f₄ p μ + eLpNorm f₅ p μ := by
        gcongr; exact eLpNorm_add_le (m (h₁.add h₂)) (m h₃) hp1
    _ ≤ _ := by gcongr; exact eLpNorm_add_le (m h₁) (m h₂) hp1

theorem norm_proj_comp_le (A : E2 →L[ℝ] E2) (i : Fin 2) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).comp A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    (PiLp.norm_apply_le (A v) i).trans (A.le_opNorm v)

theorem abs_coord_le (w : E2) (i : Fin 2) : |w i| ≤ ‖w‖ := by
  have := PiLp.norm_apply_le w i
  rwa [Real.norm_eq_abs] at this

/-- Closeness of a map to `pair a b` controls its coordinates. -/
theorem coord_close {h : E2 → E2} {a b : E2 → ℝ} {x : E2} (hh : DifferentiableAt ℝ h x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) {δ : ℝ}
    (hv : ‖h x - pair a b x‖ ≤ δ) (hd : ‖fderiv ℝ h x - fderiv ℝ (pair a b) x‖ ≤ δ) :
    |comp2 h 0 x - a x| ≤ δ ∧ |comp2 h 1 x - b x| ≤ δ ∧
      ‖fderiv ℝ (comp2 h 0) x - fderiv ℝ a x‖ ≤ δ ∧
      ‖fderiv ℝ (comp2 h 1) x - fderiv ℝ b x‖ ≤ δ := by
  have hpv0 : pair a b x 0 = a x := by simp [pair, basisVector_apply]
  have hpv1 : pair a b x 1 = b x := by simp [pair, basisVector_apply]
  have hD0 : fderiv ℝ (comp2 h 0) x - fderiv ℝ a x =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).comp
        (fderiv ℝ h x - fderiv ℝ (pair a b) x) := by
    ext v
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      fderiv_comp2_apply hh]
    show _ = (fderiv ℝ h x v - fderiv ℝ (pair a b) x v) 0
    rw [PiLp.sub_apply, fderiv_pair_apply ha hb]; simp
  have hD1 : fderiv ℝ (comp2 h 1) x - fderiv ℝ b x =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).comp
        (fderiv ℝ h x - fderiv ℝ (pair a b) x) := by
    ext v
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      fderiv_comp2_apply hh]
    show _ = (fderiv ℝ h x v - fderiv ℝ (pair a b) x v) 1
    rw [PiLp.sub_apply, fderiv_pair_apply ha hb]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_coord_le (h x - pair a b x) 0
    simp only [PiLp.sub_apply, hpv0] at this
    exact this.trans hv
  · have := abs_coord_le (h x - pair a b x) 1
    simp only [PiLp.sub_apply, hpv1] at this
    exact this.trans hv
  · rw [hD0]; exact (norm_proj_comp_le _ 0).trans hd
  · rw [hD1]; exact (norm_proj_comp_le _ 1).trans hd

set_option maxHeartbeats 2000000 in
/-- **Theorem GEapproxTheo-bis** (Euclidean form): from Whitney's theorem, every
`C¹` map is `W^{1,p}(U)`-close to a `C^∞` map which immerses `closure U`. -/
theorem geBis_euclidean (hW : WhitneyTypicalDensity) {U : Set E2} (hUm : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {F : E2 → E3} (hF : ContDiff ℝ 1 F) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G : E2 → E3, ContDiff ℝ (⊤ : ℕ∞) G ∧ (∀ y ∈ closure U, 0 < jacobian2 G y) ∧
      eLpNorm (fun x => G x - F x) p (volume.restrict U) ≤ ε ∧
      eLpNorm (fun x => fderiv ℝ G x - fderiv ℝ F x) p (volume.restrict U) ≤ ε := by
  set K := closure U
  have hK : IsCompact K := hUb.isCompact_closure
  have hUK : U ⊆ K := subset_closure
  set η := ε / 5
  have hη : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, hδ, hδη⟩ := exists_uniform_budget hUb (p := p) hη
  have hsum : η + η + η + η + η ≤ ε := by
    have : η + η + η + η + η = 5 * η := by ring
    rw [this]; exact ENNReal.mul_div_le
  have htop1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hd : ∀ {φ : E2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ x, DifferentiableAt ℝ φ x :=
    fun hφ x => hφ.differentiable (by simp) x
  have hd2 : ∀ {φ : E2 → E2}, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ x, DifferentiableAt ℝ φ x :=
    fun hφ x => hφ.differentiable (by simp) x
  -- Step 0: smoothing
  set δ' := δ / 2
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ψ, hψs, hψF⟩ := exists_smooth_C1_approx hF hK hδ'
  set s : Fin 3 → E2 → ℝ := fun i x => ψ x i
  have hss : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (s i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).contDiff.comp hψs
  have hψtri : ψ = tri (s 0) (s 1) (s 2) := by
    funext x
    apply WithLp.ofLp_injective 2
    funext i; fin_cases i <;> simp [tri, s, e3, PiLp.single_apply]
  -- Step 1–3: first replacement, g = x₁, h = (x₂, ψ₃), f = ψ₁
  set x0 : E2 → ℝ := fun x => x 0
  set x1 : E2 → ℝ := fun x => x 1
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) x0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) x1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hx0d : ∀ x v, fderiv ℝ x0 x v = v 0 := fun x v => by
    have : HasFDerivAt x0 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
    rw [this.fderiv]; rfl
  have hx1d : ∀ x v, fderiv ℝ x1 x v = v 1 := fun x v => by
    have : HasFDerivAt x1 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
    rw [this.fderiv]; rfl
  have hI1 : ∀ x ∈ K, ImmPairAt x0 (pair x1 (s 2)) x := by
    intro x _ v hv0 hv1
    have h0 := congrArg (fun w : E2 => w 0) hv1
    simp only [fderiv_pair_apply (hd hx1 x) (hd (hss 2) x), if_pos rfl, hx1d] at h0
    rw [hx0d] at hv0
    exact eq_zero_of_coords hv0 h0
  obtain ⟨h1, f1, hh1s, hf1s, hh1c, hf1v, hf1g, hI1'⟩ :=
    replace_step hW hK hx0 (contDiff_pair hx1 (hss 2)) hI1 (hss 0) hp1 hp hη hδ'
  -- second replacement, g = h1₀, h = (f1, h1₁), f = ψ₂
  set a := comp2 h1 0
  set c := comp2 h1 1
  have has : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_comp2 hh1s 0
  have hcs : ContDiff ℝ (⊤ : ℕ∞) c := contDiff_comp2 hh1s 1
  have hI2 : ∀ x ∈ K, ImmPairAt a (pair f1 c) x := by
    intro x hx v hva hvp
    have h0 := congrArg (fun w : E2 => w 0) hvp
    have h1' := congrArg (fun w : E2 => w 1) hvp
    simp only [fderiv_pair_apply (hd hf1s x) (hd hcs x), if_pos rfl,
      show (1 : Fin 2) ≠ 0 by decide, if_false, PiLp.zero_apply] at h0 h1'
    rw [fderiv_comp2_apply (hd2 hh1s x)] at hva h1'
    exact hI1' x hx v h0 (eq_zero_of_coords hva h1')
  obtain ⟨h2, f2, hh2s, hf2s, hh2c, hf2v, hf2g, hI2'⟩ :=
    replace_step hW hK has (contDiff_pair hf1s hcs) hI2 (hss 1) hp1 hp hη hδ'
  set b0 := comp2 h2 0
  set b1 := comp2 h2 1
  have hb0s : ContDiff ℝ (⊤ : ℕ∞) b0 := contDiff_comp2 hh2s 0
  have hb1s : ContDiff ℝ (⊤ : ℕ∞) b1 := contDiff_comp2 hh2s 1
  set G := tri b0 f2 b1
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_tri hb0s hf2s hb1s
  have hGd : ∀ x, fderiv ℝ G x = triL (fderiv ℝ b0 x) (fderiv ℝ f2 x) (fderiv ℝ b1 x) :=
    fun x => (hasFDerivAt_tri (hd hb0s x) (hd hf2s x) (hd hb1s x)).fderiv
  -- closeness of coordinates
  have hcl2 : ∀ x ∈ K, |b0 x - f1 x| ≤ δ' ∧ |b1 x - c x| ≤ δ' ∧
      ‖fderiv ℝ b0 x - fderiv ℝ f1 x‖ ≤ δ' ∧ ‖fderiv ℝ b1 x - fderiv ℝ c x‖ ≤ δ' :=
    fun x hx => coord_close (hd2 hh2s x) (hd hf1s x) (hd hcs x) (hh2c x hx).1 (hh2c x hx).2
  have hcl1 : ∀ x ∈ K, |c x - s 2 x| ≤ δ' ∧ ‖fderiv ℝ c x - fderiv ℝ (s 2) x‖ ≤ δ' :=
    fun x hx => by
      have := coord_close (hd2 hh1s x) (hd hx1 x) (hd (hss 2) x) (hh1c x hx).1 (hh1c x hx).2
      exact ⟨this.2.1, this.2.2.2⟩
  have hδδ : δ' + δ' = δ := by simp only [δ']; ring
  have hδ'le : δ' ≤ δ := by linarith
  set T1 := tri f1 f2 c
  set T2 := tri f1 (s 1) c
  set T3 := tri (s 0) (s 1) c
  have hcontT : ∀ {a' b' c' : E2 → ℝ}, Continuous a' → Continuous b' → Continuous c' →
      Continuous (tri a' b' c') := fun ha hb hc => by unfold tri; fun_prop
  have hcf : ∀ {φ : E2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → Continuous φ := fun hφ => hφ.continuous
  have hdT : ∀ {a' b' c' : E2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) a' → ContDiff ℝ (⊤ : ℕ∞) b' →
      ContDiff ℝ (⊤ : ℕ∞) c' → ∀ x, fderiv ℝ (tri a' b' c') x =
        triL (fderiv ℝ a' x) (fderiv ℝ b' x) (fderiv ℝ c' x) :=
    fun ha hb hc x => (hasFDerivAt_tri (hd ha x) (hd hb x) (hd hc x)).fderiv
  have hcfd : ∀ {φ : E2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → Continuous (fderiv ℝ φ) :=
    fun hφ => hφ.continuous_fderiv (by simp)
  have hscal : ∀ {φ₁ φ₂ : E2 → ℝ},
      eLpNorm (fun x => φ₁ x - φ₂ x) p (volume.restrict U) ≤ eLpNorm (fun x => φ₁ x - φ₂ x) p volume :=
    fun {φ₁ φ₂} => eLpNorm_restrict_le_volume _
  refine ⟨G, hGs, ?_, ?_, ?_⟩
  · -- immersion
    intro y hy
    unfold jacobian2
    rw [hGd]
    apply jacobian2Linear_pos_of_injective
    apply triL_injective
    intro v hv0 hvf hv1
    rw [fderiv_comp2_apply (hd2 hh2s y)] at hv0 hv1
    exact hI2' y hy v hvf (eq_zero_of_coords hv0 hv1)
  · -- values
    have hdecomp : (fun x => G x - F x) = (fun x => G x - T1 x) + (fun x => T1 x - T2 x) +
        (fun x => T2 x - T3 x) + (fun x => T3 x - ψ x) + (fun x => ψ x - F x) := by
      funext x; simp only [Pi.add_apply]; abel
    rw [hdecomp]
    refine (eLpNorm_add5_le hp1 (hGs.continuous.sub (hcontT (hcf hf1s) (hcf hf2s) (hcf hcs)))
      ((hcontT (hcf hf1s) (hcf hf2s) (hcf hcs)).sub (hcontT (hcf hf1s) (hcf (hss 1)) (hcf hcs)))
      ((hcontT (hcf hf1s) (hcf (hss 1)) (hcf hcs)).sub
        (hcontT (hcf (hss 0)) (hcf (hss 1)) (hcf hcs)))
      ((hcontT (hcf (hss 0)) (hcf (hss 1)) (hcf hcs)).sub hψs.continuous)
      (hψs.continuous.sub hF.continuous)).trans (le_trans ?_ hsum)
    gcongr
    · refine (eLpNorm_restrict_le_of_bound hUm (δ := δ) fun x hx => ?_).trans hδη
      show ‖tri b0 f2 b1 x - tri f1 f2 c x‖ ≤ δ
      rw [tri_sub]
      refine (norm_tri_le _ _ _ x).trans ?_
      have := hcl2 x (hUK hx)
      simp only [sub_self, abs_zero, add_zero]
      linarith [this.1, this.2.1]
    · refine (eLpNorm_mono fun x => ?_).trans (hscal.trans hf2v)
      show ‖tri f1 f2 c x - tri f1 (s 1) c x‖ ≤ _
      rw [tri_sub]
      refine (norm_tri_le _ _ _ x).trans ?_
      simp [Real.norm_eq_abs]
    · refine (eLpNorm_mono fun x => ?_).trans (hscal.trans hf1v)
      show ‖tri f1 (s 1) c x - tri (s 0) (s 1) c x‖ ≤ _
      rw [tri_sub]
      refine (norm_tri_le _ _ _ x).trans ?_
      simp [Real.norm_eq_abs]
    · refine (eLpNorm_restrict_le_of_bound hUm (δ := δ) fun x hx => ?_).trans hδη
      show ‖tri (s 0) (s 1) c x - ψ x‖ ≤ δ
      rw [hψtri, tri_sub]
      refine (norm_tri_le _ _ _ x).trans ?_
      simp only [sub_self, abs_zero, zero_add]
      linarith [(hcl1 x (hUK hx)).1]
    · refine (eLpNorm_restrict_le_of_bound hUm (δ := δ) fun x hx => ?_).trans hδη
      show ‖ψ x - F x‖ ≤ δ
      exact (hψF x (hUK hx)).1.trans hδ'le
  · -- derivatives
    have hψd : ∀ x, fderiv ℝ ψ x = triL (fderiv ℝ (s 0) x) (fderiv ℝ (s 1) x)
        (fderiv ℝ (s 2) x) := fun x => by
      rw [hψtri]; exact hdT (hss 0) (hss 1) (hss 2) x
    have hdecomp : (fun x => fderiv ℝ G x - fderiv ℝ F x) =
        (fun x => fderiv ℝ G x - fderiv ℝ T1 x) + (fun x => fderiv ℝ T1 x - fderiv ℝ T2 x) +
        (fun x => fderiv ℝ T2 x - fderiv ℝ T3 x) + (fun x => fderiv ℝ T3 x - fderiv ℝ ψ x) +
        (fun x => fderiv ℝ ψ x - fderiv ℝ F x) := by
      funext x; simp only [Pi.add_apply]; abel
    rw [hdecomp]
    have hc : ∀ {a' b' c' : E2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) a' → ContDiff ℝ (⊤ : ℕ∞) b' →
        ContDiff ℝ (⊤ : ℕ∞) c' → Continuous (fderiv ℝ (tri a' b' c')) :=
      fun ha hb hc' => (contDiff_tri ha hb hc').continuous_fderiv (by simp)
    have hFd : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
    refine (eLpNorm_add5_le hp1 ((hGs.continuous_fderiv (by simp)).sub (hc hf1s hf2s hcs))
      ((hc hf1s hf2s hcs).sub (hc hf1s (hss 1) hcs))
      ((hc hf1s (hss 1) hcs).sub (hc (hss 0) (hss 1) hcs))
      ((hc (hss 0) (hss 1) hcs).sub (hψs.continuous_fderiv (by simp)))
      ((hψs.continuous_fderiv (by simp)).sub hFd)).trans (le_trans ?_ hsum)
    have hdscal : ∀ {φ₁ φ₂ : E2 → ℝ}, eLpNorm (fun x => fderiv ℝ φ₁ x - fderiv ℝ φ₂ x) p
        (volume.restrict U) ≤ eLpNorm (fun x => fderiv ℝ φ₁ x - fderiv ℝ φ₂ x) p volume :=
      fun {φ₁ φ₂} => eLpNorm_restrict_le_volume _
    gcongr
    · refine (eLpNorm_restrict_le_of_bound hUm (δ := δ) fun x hx => ?_).trans hδη
      show ‖fderiv ℝ G x - fderiv ℝ (tri f1 f2 c) x‖ ≤ δ
      rw [hGd, hdT hf1s hf2s hcs, triL_sub]
      refine (norm_triL_le _ _ _).trans ?_
      have := hcl2 x (hUK hx)
      simp only [sub_self, norm_zero, add_zero]
      linarith [this.2.2.1, this.2.2.2]
    · refine (eLpNorm_mono fun x => ?_).trans (hdscal.trans hf2g)
      show ‖fderiv ℝ (tri f1 f2 c) x - fderiv ℝ (tri f1 (s 1) c) x‖ ≤ _
      rw [hdT hf1s hf2s hcs, hdT hf1s (hss 1) hcs, triL_sub]
      refine (norm_triL_le _ _ _).trans ?_
      simp
    · refine (eLpNorm_mono fun x => ?_).trans (hdscal.trans hf1g)
      show ‖fderiv ℝ (tri f1 (s 1) c) x - fderiv ℝ (tri (s 0) (s 1) c) x‖ ≤ _
      rw [hdT hf1s (hss 1) hcs, hdT (hss 0) (hss 1) hcs, triL_sub]
      refine (norm_triL_le _ _ _).trans ?_
      simp
    · refine (eLpNorm_restrict_le_of_bound hUm (δ := δ) fun x hx => ?_).trans hδη
      show ‖fderiv ℝ (tri (s 0) (s 1) c) x - fderiv ℝ ψ x‖ ≤ δ
      rw [hdT (hss 0) (hss 1) hcs, hψd, triL_sub]
      refine (norm_triL_le _ _ _).trans ?_
      simp only [sub_self, norm_zero, zero_add]
      linarith [(hcl1 x (hUK hx)).2]
    · refine (eLpNorm_restrict_le_of_bound hUm (δ := δ) fun x hx => ?_).trans hδη
      show ‖fderiv ℝ ψ x - fderiv ℝ F x‖ ≤ δ
      exact (hψF x (hUK hx)).2.trans hδ'le
/-- **Theorem GEapproxTheo-bis** (target statement), from Whitney's theorem. -/
theorem gromovEliashbergBis_of_whitney (hW : WhitneyTypicalDensity) : gromovEliashbergBis := by
  intro Ω p ψ hΩ hΩb hp1 hpt hψ
  set F : E2 → E3 := fun y => toTgt3.symm (ψ (toSp2 y))
  have hF : ContDiff ℝ 1 F :=
    (toTgt3.symm : Tgt 3 →L[ℝ] E3).contDiff.comp (hψ.comp (toSp2 : E2 →L[ℝ] Sp 2).contDiff)
  have hψF : toModel F = ψ := by
    funext y; simp [toModel, F]
  set U := toSp2 ⁻¹' Ω
  have hUm : MeasurableSet U := (hΩ.preimage toSp2.continuous).measurableSet
  have hUb : Bornology.IsBounded U := by
    have : U = (toSp2.symm : Sp 2 → E2) '' Ω := by
      ext y
      simp only [U, mem_preimage, mem_image]
      constructor
      · intro hy; exact ⟨toSp2 y, hy, by simp⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [this]
    exact (toSp2.symm : Sp 2 →L[ℝ] E2).lipschitz.isBounded_image hΩb
  have hp : p ≠ ⊤ := hpt.ne
  have hε : ∀ n : ℕ, 0 < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  choose G hGs hGJ hGv hGd using fun n : ℕ =>
    geBis_euclidean hW hUm hUb hF hp1 hp (hε n)
  have hclosure : ∀ x ∈ closure Ω, toSp2.symm x ∈ closure U := by
    intro x hx
    have : closure U = toSp2 ⁻¹' closure Ω := (toSp2.toHomeomorph.preimage_closure Ω).symm
    rw [this]; simpa using hx
  have hlim : ∀ C : ℝ≥0, Tendsto (fun n : ℕ => (C : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    intro C
    have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at this
  have hmeasv : ∀ n, AEStronglyMeasurable (G n - F) (volume.restrict (toSp2 ⁻¹' Ω)) := fun n =>
    ((hGs n).continuous.sub hF.continuous).aestronglyMeasurable
  have hmeasd : ∀ n, AEStronglyMeasurable (fun y => fderiv ℝ (G n) y - fderiv ℝ F y)
      (volume.restrict (toSp2 ⁻¹' Ω)) := fun n =>
    (((hGs n).continuous_fderiv (by simp)).sub
      (hF.continuous_fderiv one_ne_zero)).aestronglyMeasurable
  refine ⟨fun n => toModel (G n), fun n => contDiff_toModel ((hGs n).of_le (by
      exact_mod_cast le_top)), fun n x hx => ?_, ?_, ?_⟩
  · rw [modelJacobian_toModel]; exact hGJ n _ (hclosure x hx)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim ‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊) (fun n => bot_le) fun n => ?_
    rw [← hψF]
    refine (eLpNorm_toModel_sub_le hΩ.measurableSet (hmeasv n)).trans ?_
    rw [ENNReal.smul_def, smul_eq_mul]
    gcongr
    exact hGv n
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim (‖(toTgt3 : E3 →L[ℝ] Tgt 3)‖₊ * ‖(toSp2.symm : Sp 2 →L[ℝ] E2)‖₊))
      (fun n => bot_le) fun n => ?_
    rw [← hψF]
    refine (eLpNorm_fderiv_toModel_sub_le hΩ.measurableSet (hmeasd n)).trans ?_
    rw [ENNReal.smul_def, smul_eq_mul]
    gcongr
    exact hGd n

end

end BenBelgacemBennequin
