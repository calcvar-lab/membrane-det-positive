import Det3D2D.Section3.Approximation
import Det3D2D.Section3.RefinedMesh
import BenBelgacemBennequin.ArticleFinalBridge
import BenBelgacemBennequin.GEStatement
import BenBelgacemBennequin.GERegularMeshBridge

/-! A finite global vertex-label interface for the colleague's triangle-indexed meshes. -/

namespace Det3D2D.Bridge

open Set Homogenization Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- A bounded open planar domain admits a smooth compactly supported plateau
which is identically one on its closure. -/
lemma exists_C1_plateau_of_bounded_open {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X] [HasContDiffBump X]
    {Ω : Set X} (hΩb : Bornology.IsBounded Ω) :
    ∃ χ : X → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ ∃ R > 0,
      closure Ω ⊆ Metric.ball 0 R ∧ ∀ x ∈ Metric.closedBall 0 R, χ x = 1 := by
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : X)
  let R := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let χb : ContDiffBump (0 : X) := ⟨R, R + 1, hR, by linarith⟩
  have hχsmooth : ContDiff ℝ (⊤ : ℕ∞) (χb : _ → ℝ) := by
    simpa using (χb.contDiff (n := (⊤ : ℕ∞)))
  refine ⟨χb, hχsmooth.of_le (by simp), χb.hasCompactSupport, R, hR, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖x‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    dsimp [R]
    linarith [le_max_left R₀ 0]
  · intro x hx
    apply χb.one_of_mem_closedBall
    simpa [Metric.mem_closedBall] using hx

/-- Multiplying a global `C¹` map by a compactly supported `C¹` scalar
plateau makes the resulting map globally Lipschitz. -/
lemma lipschitz_of_C1_compact_cutoff {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {f : X → Y} (hf : ContDiff ℝ 1 f) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => χ x • f x) := by
  have hprod : ContDiff ℝ 1 (fun x => χ x • f x) := hχ.smul hf
  have hsupp : HasCompactSupport (fun x => χ x • f x) := hχs.smul_right
  exact hprod.lipschitzWith_of_hasCompactSupport hsupp (by simp)

/-- A plateau equal to one on a closed ball is locally constant at every point
of the corresponding open ball. -/
lemma plateau_eventually_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {χ : X → ℝ} {R : ℝ} (hχ : ∀ y ∈ Metric.closedBall 0 R, χ y = 1)
    {x : X} (hx : x ∈ Metric.ball 0 R) : χ =ᶠ[𝓝 x] 1 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact hχ y (Metric.ball_subset_closedBall hy)

/-- The derivative of a compactly supported cutoff product agrees with the
uncut derivative wherever the cutoff is locally one. -/
lemma fderiv_cutoff_smul_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {χ : X → ℝ} {f : X → Y} {x : X}
    (hχ : χ =ᶠ[𝓝 x] 1) :
    fderiv ℝ (fun y => χ y • f y) x = fderiv ℝ f x := by
  have hloc : (fun y => χ y • f y) =ᶠ[𝓝 x] f := by
    filter_upwards [hχ] with y hy
    simp [hy]
  exact hloc.fderiv_eq

/-- Cut off a `C¹` map on a bounded domain: the result is globally Lipschitz,
and its derivative is unchanged on the domain closure. -/
lemma exists_lipschitz_cutoff_agree_fderiv {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X] [HasContDiffBump X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ω : Set X}
    (hΩb : Bornology.IsBounded Ω) {f : X → Y} (hf : ContDiff ℝ 1 f) :
    ∃ g : X → Y, ContDiff ℝ 1 g ∧ ∃ K : ℝ≥0, LipschitzWith K g ∧
      (∀ x ∈ closure Ω, g x = f x) ∧
      (∀ x ∈ closure Ω, fderiv ℝ g x = fderiv ℝ f x) := by
  obtain ⟨χ, hχ, hχs, R, hR, hclosure, hplateau⟩ :=
    exists_C1_plateau_of_bounded_open (X := X) hΩb
  let g : X → Y := fun x => χ x • f x
  obtain ⟨K, hK⟩ := lipschitz_of_C1_compact_cutoff hχ hχs hf
  have hprod : ContDiff ℝ 1 g := by
    dsimp [g]
    exact hχ.smul hf
  refine ⟨g, hprod, K, ?_, ?_, ?_⟩
  · simpa [g] using hK
  · intro x hx
    simp [g, hplateau x (Metric.ball_subset_closedBall (hclosure hx))]
  · intro x hx
    simpa [g] using fderiv_cutoff_smul_eq
      (f := f) (plateau_eventually_one hplateau (hclosure hx))

/-- Package one cutoff approximant as a Sobolev representative, retaining the
pointwise value and derivative on the domain closure. -/
lemma exists_W1p_lipschitz_cutoff {Ω : Set (Sp 2)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {P : ℝ≥0∞} {f : Sp 2 → Tgt 3}
    (hf : ContDiff ℝ 1 f) :
    ∃ (g : Sp 2 → Tgt 3) (u : W1p 2 3 P Ω) (K : ℝ≥0),
      ContDiff ℝ 1 g ∧ LipschitzWith K g ∧ u.toFun = g ∧
      u.grad = fderiv ℝ g ∧
      (∀ x ∈ closure Ω, g x = f x) ∧
      (∀ x ∈ closure Ω, fderiv ℝ g x = fderiv ℝ f x) := by
  obtain ⟨g, hg, K, hK, hval, hder⟩ :=
    exists_lipschitz_cutoff_agree_fderiv hΩb hf
  let u : W1p 2 3 P Ω := Sec3.W1p.ofLipschitz hΩ.measurableSet hΩb hK
  exact ⟨g, u, K, hg, hK, rfl, rfl, hval, hder⟩

/-- Cutting off a strongly convergent sequence of `C¹` maps preserves its
strong `W1p` convergence whenever the target gradient is its classical
derivative almost everywhere. -/
lemma W1pStrongTendsto_of_C1_cutoffs {P : ℝ≥0∞} {Ω : Set (Sp 2)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (u : W1p 2 3 P Ω)
    (hUgrad : u.grad =ᵐ[volume.restrict Ω] fderiv ℝ u.toFun)
    (f : ℕ → Sp 2 → Tgt 3) (hf : ∀ n, ContDiff ℝ 1 (f n))
    (hval : Tendsto (fun n => eLpNorm (f n - u.toFun) P
      (volume.restrict Ω)) atTop (𝓝 0))
    (hder : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (f n) x - fderiv ℝ u.toFun x) P
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ s : ℕ → W1p 2 3 P Ω, Sec3.W1pStrongTendsto s u := by
  have hcut : ∀ n, ∃ g : Sp 2 → Tgt 3, ∃ v : W1p 2 3 P Ω, ∃ K : ℝ≥0,
      ContDiff ℝ 1 g ∧ LipschitzWith K g ∧ v.toFun = g ∧
      v.grad = fderiv ℝ g ∧
      (∀ x ∈ closure Ω, g x = f n x) ∧
      (∀ x ∈ closure Ω, fderiv ℝ g x = fderiv ℝ (f n) x) := fun n =>
    exists_W1p_lipschitz_cutoff hΩ hΩb (hf n)
  choose g s K hg hK hsfun hsgrad hval' hder' using hcut
  have hvalEq : ∀ n, eLpNorm ((s n).toFun - u.toFun) P (volume.restrict Ω) =
      eLpNorm (f n - u.toFun) P (volume.restrict Ω) := by
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [hsfun n]
    change g n x - u.toFun x = f n x - u.toFun x
    rw [hval' n x (subset_closure hx)]
  have hderEq : ∀ n, eLpNorm ((s n).grad - u.grad) P (volume.restrict Ω) =
      eLpNorm (fun x => fderiv ℝ (f n) x - fderiv ℝ u.toFun x) P
        (volume.restrict Ω) := by
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hUgrad] with x hx hu
    rw [hsgrad n]
    change fderiv ℝ (g n) x - u.grad x =
      fderiv ℝ (f n) x - fderiv ℝ u.toFun x
    rw [hder' n x (subset_closure hx), hu]
  refine ⟨s, ?_⟩
  constructor
  · have hfun : (fun n => eLpNorm ((s n).toFun - u.toFun) P
        (volume.restrict Ω)) =
        (fun n => eLpNorm (f n - u.toFun) P (volume.restrict Ω)) := by
      funext n; exact hvalEq n
    simpa [hfun] using hval
  · have hfun : (fun n => eLpNorm ((s n).grad - u.grad) P
        (volume.restrict Ω)) =
        (fun n => eLpNorm (fun x => fderiv ℝ (f n) x - fderiv ℝ u.toFun x) P
          (volume.restrict Ω)) := by
      funext n; exact hderEq n
    simpa [hfun] using hder

/-- A continuous uniform lower bound on an open set extends to its closure. -/
lemma continuous_lower_bound_on_closure {X : Type*} [TopologicalSpace X]
    {Ω : Set X} {f : X → ℝ} (hf : Continuous f) {a : ℝ}
    (hΩ : ∀ x ∈ Ω, a ≤ f x) : ∀ x ∈ closure Ω, a ≤ f x := by
  apply closure_minimal hΩ
  exact isClosed_le continuous_const hf

/-- The model Jacobian of a `C¹` map is continuous. -/
lemma modelJacobian_continuous_of_contDiff {ψ : Sp 2 → Tgt 3}
    (hψ : ContDiff ℝ 1 ψ) : Continuous (BenBelgacemBennequin.modelJacobian ψ) := by
  have hF : ContDiff ℝ 1
      (fun y : BenBelgacemBennequin.E2 =>
        BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 y))) := by
    fun_prop
  have hder : Continuous (fun y : BenBelgacemBennequin.E2 =>
      fderiv ℝ (fun z : BenBelgacemBennequin.E2 =>
        BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 z))) y) :=
    hF.continuous_fderiv (by norm_num)
  have h0 : Continuous (fun y : BenBelgacemBennequin.E2 =>
      fderiv ℝ (fun z : BenBelgacemBennequin.E2 =>
        BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 z))) y
          (BenBelgacemBennequin.basisVector 0)) :=
    ((ContinuousLinearMap.apply ℝ BenBelgacemBennequin.E3
      (BenBelgacemBennequin.basisVector 0)).continuous.comp hder)
  have h1 : Continuous (fun y : BenBelgacemBennequin.E2 =>
      fderiv ℝ (fun z : BenBelgacemBennequin.E2 =>
        BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 z))) y
          (BenBelgacemBennequin.basisVector 1)) :=
    ((ContinuousLinearMap.apply ℝ BenBelgacemBennequin.E3
      (BenBelgacemBennequin.basisVector 1)).continuous.comp hder)
  unfold BenBelgacemBennequin.modelJacobian BenBelgacemBennequin.jacobian2
    BenBelgacemBennequin.jacobian2Linear
  exact (continuous_norm.comp (BenBelgacemBennequin.continuous_cross.comp
    (h0.prodMk h1))).comp BenBelgacemBennequin.toSp2.symm.continuous

/-- The model Jacobian depends only on the differential at the point. -/
lemma modelJacobian_eq_of_fderiv_eq {f g : Sp 2 → Tgt 3} {x : Sp 2}
    (h : fderiv ℝ f x = fderiv ℝ g x) :
    BenBelgacemBennequin.modelJacobian f x = BenBelgacemBennequin.modelJacobian g x := by
  let F : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3 := fun y =>
    BenBelgacemBennequin.toTgt3.symm (f (BenBelgacemBennequin.toSp2 y))
  let G : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3 := fun y =>
    BenBelgacemBennequin.toTgt3.symm (g (BenBelgacemBennequin.toSp2 y))
  have hF : BenBelgacemBennequin.toModel F = f := by
    funext y
    simp [F, BenBelgacemBennequin.toModel]
  have hG : BenBelgacemBennequin.toModel G = g := by
    funext y
    simp [G, BenBelgacemBennequin.toModel]
  have hF' : fderiv ℝ f x =
      (BenBelgacemBennequin.toTgt3 : BenBelgacemBennequin.E3 →L[ℝ] Tgt 3).comp
        ((fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)).comp
          (BenBelgacemBennequin.toSp2.symm : Sp 2 →L[ℝ] BenBelgacemBennequin.E2)) := by
    simpa only [hF] using BenBelgacemBennequin.fderiv_toModel F x
  have hG' : fderiv ℝ g x =
      (BenBelgacemBennequin.toTgt3 : BenBelgacemBennequin.E3 →L[ℝ] Tgt 3).comp
        ((fderiv ℝ G (BenBelgacemBennequin.toSp2.symm x)).comp
          (BenBelgacemBennequin.toSp2.symm : Sp 2 →L[ℝ] BenBelgacemBennequin.E2)) := by
    simpa only [hG] using BenBelgacemBennequin.fderiv_toModel G x
  have hcomp : (BenBelgacemBennequin.toTgt3 : BenBelgacemBennequin.E3 →L[ℝ] Tgt 3).comp
        ((fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)).comp
          (BenBelgacemBennequin.toSp2.symm : Sp 2 →L[ℝ] BenBelgacemBennequin.E2)) =
      (BenBelgacemBennequin.toTgt3 : BenBelgacemBennequin.E3 →L[ℝ] Tgt 3).comp
        ((fderiv ℝ G (BenBelgacemBennequin.toSp2.symm x)).comp
          (BenBelgacemBennequin.toSp2.symm : Sp 2 →L[ℝ] BenBelgacemBennequin.E2)) := by
    rw [← hF', ← hG']
    exact h
  have hder : fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x) =
      fderiv ℝ G (BenBelgacemBennequin.toSp2.symm x) := by
    apply ContinuousLinearMap.ext
    intro y
    apply BenBelgacemBennequin.toTgt3.injective
    have hy := congrArg (fun A => A (BenBelgacemBennequin.toSp2 y)) hcomp
    change BenBelgacemBennequin.toTgt3 ((fderiv ℝ F
      (BenBelgacemBennequin.toSp2.symm x)) y) =
      BenBelgacemBennequin.toTgt3 ((fderiv ℝ G
        (BenBelgacemBennequin.toSp2.symm x)) y) at hy
    exact hy
  unfold BenBelgacemBennequin.modelJacobian
  rw [BenBelgacemBennequin.jacobian2, BenBelgacemBennequin.jacobian2, hder]

/-- A uniform model-Jacobian bound on an open domain extends to its closure
for each `C¹` approximant. -/
lemma modelJacobian_lower_bound_on_closure {Ω : Set (Sp 2)}
    {ψ : Sp 2 → Tgt 3} (hψ : ContDiff ℝ 1 ψ) {δ : ℝ}
    (hδ : ∀ x ∈ Ω, δ ≤ BenBelgacemBennequin.modelJacobian ψ x) :
    ∀ x ∈ closure Ω, δ ≤ BenBelgacemBennequin.modelJacobian ψ x :=
  continuous_lower_bound_on_closure (modelJacobian_continuous_of_contDiff hψ) hδ

/-- The Euclidean model Jacobian controls from below the exterior-product norm
used in the article's `CitedBenBelgacemBennequin` statement. -/
lemma norm_wedge_fderiv_le_modelJacobian {ψ : Sp 2 → Tgt 3} (x : Sp 2) :
    ‖Sec3.wedge (fderiv ℝ ψ x)‖ ≤ BenBelgacemBennequin.modelJacobian ψ x := by
  let F : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3 := fun y =>
    BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 y))
  have hmodel : BenBelgacemBennequin.toModel F = ψ := by
    funext y
    simp [F, BenBelgacemBennequin.toModel]
  have h0 : fderiv ℝ ψ x (Pi.single 0 1) =
      BenBelgacemBennequin.toTgt3
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 0)) := by
    rw [← hmodel, BenBelgacemBennequin.fderiv_toModel]
    simp [BenBelgacemBennequin.toSp2, BenBelgacemBennequin.basisVector]
  have h1 : fderiv ℝ ψ x (Pi.single 1 1) =
      BenBelgacemBennequin.toTgt3
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 1)) := by
    rw [← hmodel, BenBelgacemBennequin.fderiv_toModel]
    simp [BenBelgacemBennequin.toSp2, BenBelgacemBennequin.basisVector]
  have hcross : WithLp.toLp 2 (Sec3.wedge (fderiv ℝ ψ x)) =
      BenBelgacemBennequin.cross
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 0))
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 1)) := by
    simp [Sec3.wedge, Sec3.col, BenBelgacemBennequin.cross, h0, h1,
      BenBelgacemBennequin.toTgt3, EuclideanSpace.equiv,
      PiLp.coe_continuousLinearEquiv]
  rw [← hmodel, BenBelgacemBennequin.modelJacobian_toModel F x]
  calc
    ‖Sec3.wedge (fderiv ℝ ψ x)‖ ≤
        ‖WithLp.toLp 2 (Sec3.wedge (fderiv ℝ ψ x))‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      simpa using PiLp.norm_apply_le
        (WithLp.toLp 2 (Sec3.wedge (fderiv ℝ ψ x))) i
    _ = ‖BenBelgacemBennequin.cross
          (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
            (BenBelgacemBennequin.basisVector 0))
          (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
            (BenBelgacemBennequin.basisVector 1))‖ := congrArg norm hcross
    _ = BenBelgacemBennequin.jacobian2 F (BenBelgacemBennequin.toSp2.symm x) := by
      simp [BenBelgacemBennequin.jacobian2, BenBelgacemBennequin.jacobian2Linear]

/-- In three coordinates, the Euclidean norm is at most three times the
supremum norm. -/
lemma euclidean_norm_le_three_sup (v : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ 3 * ‖WithLp.toLp ∞ v‖ := by
  have hcoord : ∀ i : Fin 3, ‖v i‖ ≤ ‖WithLp.toLp ∞ v‖ := by
    intro i
    exact PiLp.norm_apply_le (WithLp.toLp ∞ v) i
  have hsum : (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ 3 * ‖WithLp.toLp ∞ v‖ ^ 2 := by
    calc
      (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ ∑ i : Fin 3, ‖WithLp.toLp ∞ v‖ ^ 2 :=
        Finset.sum_le_sum fun i hi => by
          exact (sq_le_sq₀ (norm_nonneg (v i))
            (norm_nonneg (WithLp.toLp ∞ v))).2 (hcoord i)
      _ = 3 * ‖WithLp.toLp ∞ v‖ ^ 2 := by simp
  have hnormSq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 3 * ‖WithLp.toLp ∞ v‖ ^ 2 := by
    simpa [PiLp.norm_sq_eq_of_L2] using hsum
  have hnonneg : 0 ≤ ‖WithLp.toLp ∞ v‖ := norm_nonneg _
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

/-- The requested lower bound follows from a lower model-Jacobian bound, with
the explicit constant three for the supremum norm on `V3`. -/
lemma modelJacobian_le_three_norm_wedge {ψ : Sp 2 → Tgt 3} (x : Sp 2) :
    BenBelgacemBennequin.modelJacobian ψ x ≤
      3 * ‖Sec3.wedge (fderiv ℝ ψ x)‖ := by
  let F : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3 := fun y =>
    BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 y))
  have hmodel : BenBelgacemBennequin.toModel F = ψ := by
    funext y
    simp [F, BenBelgacemBennequin.toModel]
  have h0 : fderiv ℝ ψ x (Pi.single 0 1) =
      BenBelgacemBennequin.toTgt3
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 0)) := by
    rw [← hmodel, BenBelgacemBennequin.fderiv_toModel]
    simp [BenBelgacemBennequin.toSp2, BenBelgacemBennequin.basisVector]
  have h1 : fderiv ℝ ψ x (Pi.single 1 1) =
      BenBelgacemBennequin.toTgt3
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 1)) := by
    rw [← hmodel, BenBelgacemBennequin.fderiv_toModel]
    simp [BenBelgacemBennequin.toSp2, BenBelgacemBennequin.basisVector]
  have hcross : WithLp.toLp 2 (Sec3.wedge (fderiv ℝ ψ x)) =
      BenBelgacemBennequin.cross
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 0))
        (fderiv ℝ F (BenBelgacemBennequin.toSp2.symm x)
          (BenBelgacemBennequin.basisVector 1)) := by
    simp [Sec3.wedge, Sec3.col, BenBelgacemBennequin.cross, h0, h1,
      BenBelgacemBennequin.toTgt3, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
  rw [← hmodel, BenBelgacemBennequin.modelJacobian_toModel F x]
  calc
    BenBelgacemBennequin.jacobian2 F (BenBelgacemBennequin.toSp2.symm x) =
        ‖WithLp.toLp 2 (Sec3.wedge (fderiv ℝ ψ x))‖ := by
      rw [hcross]
      simp [BenBelgacemBennequin.jacobian2, BenBelgacemBennequin.jacobian2Linear]
    _ ≤ 3 * ‖Sec3.wedge (fderiv ℝ ψ x)‖ := by
      simpa using euclidean_norm_le_three_sup (Sec3.wedge (fderiv ℝ ψ x))

/-- A positive lower bound for the model Jacobian gives the required exterior
product lower bound, with the explicit factor `1/3`. -/
lemma wedge_lower_of_modelJacobian_lower {ψ : Sp 2 → Tgt 3} {x : Sp 2} {δ : ℝ}
    (hδ : δ ≤ BenBelgacemBennequin.modelJacobian ψ x) :
    δ / 3 ≤ ‖Sec3.wedge (fderiv ℝ ψ x)‖ := by
  have h := modelJacobian_le_three_norm_wedge (ψ := ψ) (x := x)
  nlinarith

/-- The finite set of geometric vertex positions occurring in a triangle-indexed mesh. -/
noncomputable def meshVertices {n : ℕ} (vert : Fin n → Fin 3 → Sp 2) : Finset (Sp 2) :=
  Finset.univ.biUnion (fun i => Finset.univ.image (vert i))

/-- Every local triangle vertex belongs to the global finite vertex set. -/
lemma mem_meshVertices {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i : Fin n) (j : Fin 3) : vert i j ∈ meshVertices vert := by
  simp [meshVertices]

/-- Canonical global labels for the distinct geometric mesh vertices. -/
noncomputable def meshVertexEquiv {n : ℕ} (vert : Fin n → Fin 3 → Sp 2) :
    {x : Sp 2 // x ∈ meshVertices vert} ≃ Fin (meshVertices vert).card :=
  (meshVertices vert).equivFin

/-- The Euclidean position of one global vertex label. -/
noncomputable def meshPosition {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (k : Fin (meshVertices vert).card) : BenBelgacemBennequin.E2 :=
  BenBelgacemBennequin.toSp2.symm ((meshVertexEquiv vert).symm k).val

/-- The global label of a specified vertex in a specified colleague triangle. -/
noncomputable def meshCellVertexLabel {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i : Fin n) (j : Fin 3) : Fin (meshVertices vert).card :=
  meshVertexEquiv vert ⟨vert i j, mem_meshVertices vert i j⟩

/-- The global labels of the three vertices of one colleague triangle. -/
noncomputable def meshCellLabels {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i : Fin n) : Finset (Fin (meshVertices vert).card) :=
  Finset.univ.image (meshCellVertexLabel vert i)

/-- Distinct global labels remain distinct after transport to the article's Euclidean plane. -/
lemma meshPosition_injective {n : ℕ} (vert : Fin n → Fin 3 → Sp 2) :
    Function.Injective (meshPosition vert) := by
  intro a b hab
  change BenBelgacemBennequin.toSp2.symm ((meshVertexEquiv vert).symm a).val =
    BenBelgacemBennequin.toSp2.symm ((meshVertexEquiv vert).symm b).val at hab
  apply (meshVertexEquiv vert).symm.injective
  apply Subtype.ext
  exact BenBelgacemBennequin.toSp2.symm.injective hab

/-- Recovering a local vertex from its global label gives its original position. -/
@[simp] lemma meshPosition_cellVertexLabel {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i : Fin n) (j : Fin 3) :
    meshPosition vert (meshCellVertexLabel vert i j) =
      BenBelgacemBennequin.toSp2.symm (vert i j) := by
  simp [meshPosition, meshCellVertexLabel, meshVertexEquiv]

/-- Two local occurrences receive the same global label exactly when their
geometric vertex coordinates agree. -/
lemma meshCellVertexLabel_eq_iff {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i i' : Fin n) (j j' : Fin 3) :
    meshCellVertexLabel vert i j = meshCellVertexLabel vert i' j' ↔
      vert i j = vert i' j' := by
  constructor
  · intro h
    change meshVertexEquiv vert ⟨vert i j, mem_meshVertices vert i j⟩ =
      meshVertexEquiv vert ⟨vert i' j', mem_meshVertices vert i' j'⟩ at h
    have h' := (meshVertexEquiv vert).injective h
    exact congrArg Subtype.val h'
  · intro h
    change meshVertexEquiv vert ⟨vert i j, mem_meshVertices vert i j⟩ =
      meshVertexEquiv vert ⟨vert i' j', mem_meshVertices vert i' j'⟩
    have hsub : (⟨vert i j, mem_meshVertices vert i j⟩ :
        {x : Sp 2 // x ∈ meshVertices vert}) =
        ⟨vert i' j', mem_meshVertices vert i' j'⟩ := Subtype.ext h
    exact congrArg (meshVertexEquiv vert) hsub

/-- Nondegeneracy makes the three global labels of a cell pairwise distinct. -/
lemma meshCellLabels_card {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) (i : Fin n) : (meshCellLabels vert i).card = 3 := by
  classical
  rw [meshCellLabels, Finset.card_image_iff.mpr]
  · simp
  · intro a ha b hb hab
    have hval := (meshVertexEquiv vert).injective hab
    exact (hM.nondeg i).injective (congrArg Subtype.val hval)

/-- A cell's globally labeled positions are exactly its original three
geometric vertices, now expressed in the colleague's Euclidean coordinates. -/
lemma meshPosition_image_cellLabels {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i : Fin n) :
    meshPosition vert '' (↑(meshCellLabels vert i) : Set _) =
      BenBelgacemBennequin.toSp2.symm '' Set.range (vert i) := by
  classical
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨vert i j, Set.mem_range_self j,
      (meshPosition_cellVertexLabel vert i j).symm⟩
  · rintro ⟨z, ⟨j, rfl⟩, rfl⟩
    refine ⟨meshCellVertexLabel vert i j, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · exact meshPosition_cellVertexLabel vert i j

/-- The triangle hull is preserved when its cell vertices are given global labels. -/
lemma meshCellTriangle_eq {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i : Fin n) :
    convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _)) =
      BenBelgacemBennequin.toSp2.symm '' Sec3.closedTri (vert i) := by
  rw [meshPosition_image_cellLabels]
  change convexHull ℝ (BenBelgacemBennequin.toSp2.symm '' Set.range (vert i)) =
    BenBelgacemBennequin.toSp2.symm ''
      convexHull ℝ (Set.range (vert i))
  exact (AffineMap.image_convexHull (𝕜 := ℝ) (E := Sp 2)
    (F := BenBelgacemBennequin.E2)
    BenBelgacemBennequin.toSp2.symm.toLinearEquiv.toAffineEquiv _).symm

/-- The intersection of two globally labeled cell triangles is the convex hull
of their shared geometric labels. -/
lemma meshCellTriangle_inter_eq_commonHull {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) (i j : Fin n) (hij : i ≠ j) :
    convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _)) ∩
      convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert j) : Set _)) =
    convexHull ℝ (meshPosition vert ''
      ((↑(meshCellLabels vert i) : Set _) ∩ ↑(meshCellLabels vert j))) := by
  have hcommon : meshPosition vert ''
      ((↑(meshCellLabels vert i) : Set _) ∩ ↑(meshCellLabels vert j)) =
      BenBelgacemBennequin.toSp2.symm '' (Set.range (vert i) ∩ Set.range (vert j)) := by
    rw [image_inter (meshPosition_injective vert),
      meshPosition_image_cellLabels, meshPosition_image_cellLabels,
      image_inter BenBelgacemBennequin.toSp2.symm.injective]
  rw [meshCellTriangle_eq vert i, meshCellTriangle_eq vert j,
    ← image_inter BenBelgacemBennequin.toSp2.symm.injective, hM.face i j hij]
  calc
    BenBelgacemBennequin.toSp2.symm ''
        convexHull ℝ (Set.range (vert i) ∩ Set.range (vert j)) =
      convexHull ℝ (BenBelgacemBennequin.toSp2.symm ''
        (Set.range (vert i) ∩ Set.range (vert j))) :=
      (AffineMap.image_convexHull (𝕜 := ℝ) (E := Sp 2)
        (F := BenBelgacemBennequin.E2)
        BenBelgacemBennequin.toSp2.symm.toLinearEquiv.toAffineEquiv _)
    _ = convexHull ℝ (meshPosition vert ''
        ((↑(meshCellLabels vert i) : Set _) ∩ ↑(meshCellLabels vert j))) := by
      rw [hcommon.symm]

/-- A regular mesh cannot have all three vertices of one nondegenerate cell
in common with a distinct cell: that would force intersecting interiors. -/
lemma meshCommonSourceVertices_card_le_two {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) (i j : Fin n) (hij : i ≠ j) :
    (Finset.univ.filter (fun a : Fin 3 => vert i a ∈ Set.range (vert j))).card ≤ 2 := by
  classical
  let A : Finset (Fin 3) := Finset.univ.filter (fun a => vert i a ∈ Set.range (vert j))
  change A.card ≤ 2
  have hcard : A.card ≤ 3 := by simpa [A] using Finset.card_le_univ A
  by_contra h
  have hAcard : A.card = 3 := by omega
  have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hAcard)
  have hsub : Set.range (vert i) ⊆ Set.range (vert j) := by
    rintro x ⟨a, rfl⟩
    have ha : a ∈ A := by rw [hAu]; exact Finset.mem_univ a
    exact (Finset.mem_filter.mp ha).2
  have htri : Sec3.closedTri (vert i) ⊆ Sec3.closedTri (vert j) :=
    convexHull_mono hsub
  have hint : interior (Sec3.closedTri (vert i)) ⊆
      interior (Sec3.closedTri (vert j)) := interior_mono htri
  obtain ⟨z, hz⟩ := Sec3.interior_closedTri_nonempty (hM.nondeg i)
  exact (Set.disjoint_left.mp (hM.disjoint hij)) hz (hint hz)

/-- Shared global labels are in bijection with the vertices of one cell that
occur in the other cell. -/
lemma meshCommonCellLabels_eq_image {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i j : Fin n) :
    meshCellLabels vert i ∩ meshCellLabels vert j =
      Finset.image (meshCellVertexLabel vert i)
        (Finset.univ.filter (fun a : Fin 3 => vert i a ∈ Set.range (vert j))) := by
  classical
  ext k
  constructor
  · intro hk
    rcases Finset.mem_inter.mp hk with ⟨hki, hkj⟩
    obtain ⟨a, hka⟩ : ∃ a, meshCellVertexLabel vert i a = k := by
      simpa [meshCellLabels] using hki
    obtain ⟨b, hkb⟩ : ∃ b, meshCellVertexLabel vert j b = k := by
      simpa [meshCellLabels] using hkj
    have hlabel : meshCellVertexLabel vert i a = meshCellVertexLabel vert j b :=
      hka.trans hkb.symm
    have hcoord := (meshCellVertexLabel_eq_iff vert i j a b).mp hlabel
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hka⟩
    exact ⟨b, hcoord.symm⟩
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨a, ha, hka⟩
    rcases (Finset.mem_filter.mp ha).2 with ⟨b, hcoord⟩
    have hlabel : meshCellVertexLabel vert j b = meshCellVertexLabel vert i a :=
      (meshCellVertexLabel_eq_iff vert j i b a).2 hcoord
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · simpa [meshCellLabels] using Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hka⟩
    · simpa [meshCellLabels] using Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hlabel.trans hka⟩

/-- Distinct-cell intersections have at most two global labels. -/
lemma meshCommonCellLabels_card_le_two {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) (i j : Fin n) (hij : i ≠ j) :
    (meshCellLabels vert i ∩ meshCellLabels vert j).card ≤ 2 := by
  classical
  rw [meshCommonCellLabels_eq_image]
  rw [Finset.card_image_iff.mpr]
  · exact meshCommonSourceVertices_card_le_two vert hM i j hij
  · intro a ha b hb hab
    exact (hM.nondeg i).injective
      ((meshCellVertexLabel_eq_iff vert i i a b).mp hab)

/-- The global-label triangle intersection has precisely the empty, vertex,
or full-edge form required by `ArticleConformingMesh`. -/
lemma meshCellTriangles_conforming {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) (i j : Fin n) (hij : i ≠ j) :
    (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _))) ∩
        (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert j) : Set _))) = ∅ ∨
      (∃ v, v ∈ meshCellLabels vert i ∧ v ∈ meshCellLabels vert j ∧
        (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _))) ∩
          (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert j) : Set _))) =
            {meshPosition vert v}) ∨
      (∃ v w, v ≠ w ∧ v ∈ meshCellLabels vert i ∧ w ∈ meshCellLabels vert i ∧
        v ∈ meshCellLabels vert j ∧ w ∈ meshCellLabels vert j ∧
        (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _))) ∩
          (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert j) : Set _))) =
            segment ℝ (meshPosition vert v) (meshPosition vert w)) := by
  classical
  let C := meshCellLabels vert i ∩ meshCellLabels vert j
  have hcard : C.card ≤ 2 := by
    simpa [C] using meshCommonCellLabels_card_le_two vert hM i j hij
  have hface := meshCellTriangle_inter_eq_commonHull vert hM i j hij
  have hfaceC :
      (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _))) ∩
        convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert j) : Set _)) =
      convexHull ℝ (meshPosition vert '' (↑C : Set _)) := by
    simpa [C] using hface
  change C.card ≤ 2 at hcard
  by_cases h0 : C.card = 0
  · left
    have hC : C = ∅ := Finset.card_eq_zero.mp h0
    simp [hC] at hfaceC
    exact hfaceC
  · by_cases h1 : C.card = 1
    · right; left
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hvC : v ∈ C := by rw [hv]; simp
      have hvi : v ∈ meshCellLabels vert i := (Finset.mem_inter.mp hvC).1
      have hvj : v ∈ meshCellLabels vert j := (Finset.mem_inter.mp hvC).2
      rw [hv] at hfaceC
      simp only [Finset.coe_singleton, image_singleton, convexHull_singleton] at hfaceC
      exact ⟨v, hvi, hvj, hfaceC⟩
    · right; right
      have h2 : C.card = 2 := by omega
      obtain ⟨v, w, hvw, hC⟩ := Finset.card_eq_two.mp h2
      have hvi : v ∈ meshCellLabels vert i := by
        have : v ∈ C := by rw [hC]; simp
        exact (Finset.mem_inter.mp this).1
      have hwi : w ∈ meshCellLabels vert i := by
        have : w ∈ C := by rw [hC]; simp
        exact (Finset.mem_inter.mp this).1
      have hvj : v ∈ meshCellLabels vert j := by
        have : v ∈ C := by rw [hC]; simp
        exact (Finset.mem_inter.mp this).2
      have hwj : w ∈ meshCellLabels vert j := by
        have : w ∈ C := by rw [hC]; simp
        exact (Finset.mem_inter.mp this).2
      rw [hC] at hfaceC
      simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
        image_singleton, convexHull_pair] at hfaceC
      exact ⟨v, w, hvw, hvi, hwi, hvj, hwj, hfaceC⟩

/-- Every nondegenerate globally labeled cell triangle contains an open ball.
The source simplex has nonempty interior by regular-mesh nondegeneracy, and
the coordinate homeomorphism preserves openness. -/
lemma meshCellTriangle_contains_ball {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) (i : Fin n) :
    ∃ z r, 0 < r ∧ Metric.ball z r ⊆
      convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _)) := by
  obtain ⟨x, hx⟩ := Sec3.interior_closedTri_nonempty (hM.nondeg i)
  let V : Set BenBelgacemBennequin.E2 :=
    BenBelgacemBennequin.toSp2.symm '' interior (Sec3.closedTri (vert i))
  have hVo : IsOpen V := by
    dsimp [V]
    exact BenBelgacemBennequin.toSp2.symm.toHomeomorph.isOpenMap _ isOpen_interior
  have hsub : V ⊆
      convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _)) := by
    rw [meshCellTriangle_eq]
    exact image_mono interior_subset
  let z : BenBelgacemBennequin.E2 := BenBelgacemBennequin.toSp2.symm x
  have hzV : z ∈ V := ⟨x, hx, rfl⟩
  have hzn : z ∈ interior
      (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _))) :=
    interior_maximal hsub hVo hzV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzn
  refine ⟨z, r, hr, ?_⟩
  intro y hy
  exact interior_subset (hball hy)

/-- A globally labeled cell triangle is compact, since it is the convex hull
of a finite set of vertex positions. -/
lemma meshCellTriangle_isCompact {n : ℕ} (vert : Fin n → Fin 3 → Sp 2)
    (i : Fin n) : IsCompact
      (convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _))) := by
  have hfin : (meshPosition vert '' (↑(meshCellLabels vert i) : Set _)).Finite :=
    (meshCellLabels vert i).finite_toSet.image (meshPosition vert)
  exact hfin.isCompact_convexHull ℝ

/-- Continuity extends an affine formula from the interior of a nondegenerate
triangle to its closed hull. -/
lemma continuous_eq_affine_on_closedTri {n : ℕ} {vert : Fin n → Fin 3 → Sp 2}
    (hM : Sec3.IsRegularMesh vert) {ψ : Sp 2 → Tgt 3}
    (hψ : Continuous ψ) (i : Fin n) (A : Sp 2 →L[ℝ] Tgt 3) (b : Tgt 3)
    (hA : ∀ x, x ∈ interior (Sec3.closedTri (vert i)) → ψ x = A x + b) :
    ∀ x, x ∈ Sec3.closedTri (vert i) → ψ x = A x + b := by
  have hclosed : IsClosed (Sec3.closedTri (vert i)) :=
    (Set.finite_range (vert i)).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  have hconvex : Convex ℝ (Sec3.closedTri (vert i)) := convex_convexHull ℝ _
  have hinterior : (interior (Sec3.closedTri (vert i))).Nonempty :=
    Sec3.interior_closedTri_nonempty (hM.nondeg i)
  have hEqclosed : IsClosed {x | ψ x = A x + b} := by
    apply isClosed_eq hψ
    exact (A.continuous.add continuous_const)
  have hint : interior (Sec3.closedTri (vert i)) ⊆ {x | ψ x = A x + b} := by
    intro x hx
    exact hA x hx
  intro x hx
  have hxcl : x ∈ closure (interior (Sec3.closedTri (vert i))) := by
    rw [hconvex.closure_interior_eq_closure_of_nonempty_interior hinterior,
      hclosed.closure_eq]
    exact hx
  have := hEqclosed.closure_subset (closure_mono hint hxcl)
  exact this

/-- If a continuous map vanishes off a finite union of closed mesh cells, then
local injectivity on a set forces that set into the interior of the cell union.
Indeed, any point outside the interior has an open complement portion nearby,
on which the map would take the same zero value twice. -/
lemma mesh_union_interior_covers_of_locInj {n : ℕ} {Ω : Set (Sp 2)}
    {vert : Fin n → Fin 3 → Sp 2}
    {ψ : Sp 2 → Tgt 3}
    (hzero : ∀ x, x ∉ ⋃ i, Sec3.closedTri (vert i) → ψ x = 0)
    (hinj : Sec3.LocInjOn ψ (closure Ω)) :
    closure Ω ⊆ interior (⋃ i, Sec3.closedTri (vert i)) := by
  classical
  let U : Set (Sp 2) := ⋃ i, Sec3.closedTri (vert i)
  have hUclosed : IsClosed U := isClosed_iUnion_of_finite fun i =>
    (Set.finite_range (vert i)).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  intro x hx
  by_contra hxint
  obtain ⟨r, hr, hinjBall⟩ := hinj x hx
  have hballNot : ¬ Metric.ball x r ⊆ U := by
    intro hball
    exact hxint (interior_maximal (by simpa [U] using hball) Metric.isOpen_ball
      (Metric.mem_ball_self hr))
  obtain ⟨y, hyball, hyout⟩ := Set.not_subset.mp hballNot
  have hyU : y ∈ Uᶜ := by simpa [U] using hyout
  let V : Set (Sp 2) := Metric.ball x r ∩ Uᶜ
  have hVopen : IsOpen V := Metric.isOpen_ball.inter hUclosed.isOpen_compl
  have hyV : y ∈ V := ⟨hyball, hyU⟩
  have hVnotSub : ¬ V ⊆ ({y} : Set (Sp 2)) := by
    intro hsub
    have hVeq : V = {y} := Set.Subset.antisymm hsub (singleton_subset_iff.mpr hyV)
    exact not_isOpen_singleton y (hVeq ▸ hVopen)
  obtain ⟨z, hzV, hzy⟩ := Set.not_subset.mp hVnotSub
  have hz : z ∈ Metric.ball x r ∧ z ∉ U := by
    simpa [V, U] using hzV
  have hyzero := hzero y hyout
  have hzzero := hzero z hz.2
  have hzeq : ψ y = ψ z := by rw [hyzero, hzzero]
  apply hzy
  simpa only [Set.mem_singleton_iff] using (hinjBall hyball hz.1 hzeq).symm

/-- Extract from an `AffRegC` witness the regular mesh, its vanishing property,
and the closure coverage forced by local injectivity. -/
lemma exists_regular_mesh_coverage_of_affRegC {Ω : Set (Sp 2)}
    {ψ : Sp 2 → Tgt 3} (hAff : Sec3.IsAffRegC ψ)
    (hinj : Sec3.LocInjOn ψ (closure Ω)) :
    ∃ n, ∃ vert : Fin n → Fin 3 → Sp 2, Sec3.IsRegularMesh vert ∧
      closure Ω ⊆ interior (⋃ i, Sec3.closedTri (vert i)) ∧
      ∀ x, x ∉ ⋃ i, Sec3.closedTri (vert i) → ψ x = 0 := by
  obtain ⟨-, n, vert, hM, -, hzero⟩ := hAff
  exact ⟨n, vert, hM,
    mesh_union_interior_covers_of_locInj hzero hinj, hzero⟩

/-- The global coordinate labels turn a regular triangle family into the
colleague's regular-plane-mesh interface. -/
noncomputable def regularPlaneMeshOfRegularMesh {n : ℕ}
    (vert : Fin n → Fin 3 → Sp 2) (hM : Sec3.IsRegularMesh vert) :
    BenBelgacemBennequin.RegularPlaneMesh n (meshVertices vert).card := by
  classical
  refine ⟨meshPosition vert, meshPosition_injective vert, meshCellLabels vert,
    meshCellLabels_card vert hM, ?_, ?_, ?_, ?_⟩
  · exact fun i =>
      convexHull ℝ (meshPosition vert '' (↑(meshCellLabels vert i) : Set _))
  · intro i
    rfl
  · exact fun i => meshCellTriangle_contains_ball vert hM i
  · exact fun i j hij => meshCellTriangles_conforming vert hM i j hij

/-- The triangle in the assembled colleague mesh is the coordinate image of
the corresponding source triangle. -/
lemma regularPlaneMeshOfRegularMesh_triangle {n : ℕ}
    (vert : Fin n → Fin 3 → Sp 2) (hM : Sec3.IsRegularMesh vert) (i : Fin n) :
    (regularPlaneMeshOfRegularMesh vert hM).triangle i =
      BenBelgacemBennequin.toSp2.symm '' Sec3.closedTri (vert i) := by
  exact meshCellTriangle_eq vert i

/-- Local injectivity and vanishing outside the source mesh also give the
closure coverage in the globally labeled article mesh. -/
lemma exists_labeled_mesh_closure_coverage_of_affRegC {Ω : Set (Sp 2)}
    {ψ : Sp 2 → Tgt 3} (hAff : Sec3.IsAffRegC ψ)
    (hinj : Sec3.LocInjOn ψ (closure Ω)) :
    ∃ n, ∃ vert : Fin n → Fin 3 → Sp 2, ∃ hM : Sec3.IsRegularMesh vert,
      BenBelgacemBennequin.toSp2.symm '' closure Ω ⊆
        interior (⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i) := by
  obtain ⟨n, vert, hM, hcover, _⟩ := exists_regular_mesh_coverage_of_affRegC hAff hinj
  refine ⟨n, vert, hM, ?_⟩
  let U : Set (Sp 2) := ⋃ i, Sec3.closedTri (vert i)
  let V : Set BenBelgacemBennequin.E2 :=
    BenBelgacemBennequin.toSp2.symm '' interior U
  have hVopen : IsOpen V := by
    dsimp [V]
    exact BenBelgacemBennequin.toSp2.symm.toHomeomorph.isOpenMap _ isOpen_interior
  have htri : (⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i) =
      BenBelgacemBennequin.toSp2.symm '' U := by
    rw [show (⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i) =
        ⋃ i, BenBelgacemBennequin.toSp2.symm '' Sec3.closedTri (vert i) by
          congr 1; funext i; exact regularPlaneMeshOfRegularMesh_triangle vert hM i]
    ext y
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, x, hx, rfl⟩
      exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, x, hi, rfl⟩
  have hsub : V ⊆ interior (⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i) := by
    intro y hy
    apply interior_maximal ?_ hVopen hy
    rw [htri]
    exact Set.image_mono interior_subset
  intro y hy
  have hyV : y ∈ V := by
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hcover hx, rfl⟩
  exact hsub hyV

/-- Package a locally injective `AffRegC` map as an article conforming mesh.
Global vertex labels give the finite incidence data, local injectivity gives
coverage of the domain closure, and continuity extends the affine formulas to
the closed triangles. -/
theorem exists_articleConformingMesh_of_affRegC_locInj {Ω : Set (Sp 2)}
    {ψ : Sp 2 → Tgt 3} (hAff : Sec3.IsAffRegC ψ)
    (hinj : Sec3.LocInjOn ψ (closure Ω)) :
    ∃ n, ∃ m, ∃ M : BenBelgacemBennequin.ArticleConformingMesh n m Ω,
      M.φ = fun x => BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 x)) := by
  classical
  obtain ⟨hψc, n, vert, hM, hcell, hzero⟩ := hAff
  choose a L hcell using hcell
  have hclosed : ∀ i x, x ∈ Sec3.closedTri (vert i) → ψ x = L i x + a i := by
    intro i
    exact continuous_eq_affine_on_closedTri hM hψc i (L i) (a i) (by
      intro x hx
      rw [hcell i x hx, add_comm])
  have hsourceCover : closure Ω ⊆ interior (⋃ i, Sec3.closedTri (vert i)) :=
    mesh_union_interior_covers_of_locInj hzero hinj
  let T := regularPlaneMeshOfRegularMesh vert hM
  let U : Set (Sp 2) := ⋃ i, Sec3.closedTri (vert i)
  let V : Set BenBelgacemBennequin.E2 := BenBelgacemBennequin.toSp2.symm '' interior U
  have htri : (⋃ i, T.triangle i) = BenBelgacemBennequin.toSp2.symm '' U := by
    calc
      (⋃ i, T.triangle i) = ⋃ i, BenBelgacemBennequin.toSp2.symm ''
          Sec3.closedTri (vert i) := by
        apply iUnion_congr
        intro i
        exact regularPlaneMeshOfRegularMesh_triangle vert hM i
      _ = BenBelgacemBennequin.toSp2.symm '' U := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_image, U]
        constructor
        · rintro ⟨i, y, hy, rfl⟩
          exact ⟨y, ⟨i, hy⟩, rfl⟩
        · rintro ⟨y, ⟨i, hy⟩, rfl⟩
          exact ⟨i, y, hy, rfl⟩
  have hVopen : IsOpen V := by
    dsimp [V]
    exact BenBelgacemBennequin.toSp2.symm.toHomeomorph.isOpenMap _ isOpen_interior
  have hVsub : V ⊆ ⋃ i, T.triangle i := by
    rw [htri]
    exact Set.image_mono interior_subset
  have hclosure : BenBelgacemBennequin.toSp2.symm '' closure Ω ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hsourceCover hy, rfl⟩
  let f : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3 := fun x =>
    BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 x))
  let A : Fin n → BenBelgacemBennequin.E2 →L[ℝ] BenBelgacemBennequin.E3 := fun i =>
    (BenBelgacemBennequin.toTgt3.symm : Tgt 3 →L[ℝ] BenBelgacemBennequin.E3).comp
      ((L i).comp (BenBelgacemBennequin.toSp2 :
        BenBelgacemBennequin.E2 →L[ℝ] Sp 2))
  let b : Fin n → BenBelgacemBennequin.E3 := fun i =>
    BenBelgacemBennequin.toTgt3.symm (a i)
  let M : BenBelgacemBennequin.ArticleConformingMesh n (meshVertices vert).card Ω := {
    position := T.position
    position_injective := T.position_injective
    cells := T.cells
    cells_card := T.cells_card
    triangle := T.triangle
    triangle_eq_hull := T.triangle_eq_hull
    triangle_contains_ball := T.triangle_contains_ball
    conforming := T.conforming
    φ := f
    φ_cont := BenBelgacemBennequin.toTgt3.symm.continuous.comp
      (hψc.comp BenBelgacemBennequin.toSp2.continuous)
    linearPart := A
    offset := b
    affine_on_cell := by
      intro i x hx
      rw [regularPlaneMeshOfRegularMesh_triangle vert hM i] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hform := hclosed i y hy
      simp [f, A, b, hform, map_add]
    neighborhood := V
    neighborhood_open := hVopen
    closure_in_neighborhood := hclosure
    neighborhood_covered := hVsub }
  refine ⟨n, (meshVertices vert).card, M, ?_⟩
  rfl

/-- Local injectivity of the model-coordinate map transfers to the Euclidean
map used by `ArticleConformingMesh`. -/
lemma locallyInjectiveOn_toArticleMap {Ω : Set (Sp 2)}
    {ψ : Sp 2 → Tgt 3} (hinj : Sec3.LocInjOn ψ (closure Ω)) :
    BenBelgacemBennequin.LocallyInjectiveOn
      (fun x : BenBelgacemBennequin.E2 =>
        BenBelgacemBennequin.toTgt3.symm (ψ (BenBelgacemBennequin.toSp2 x)))
      (BenBelgacemBennequin.toSp2.symm '' closure Ω) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨r, hr, hinjBall⟩ := hinj y hy
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp
    BenBelgacemBennequin.toSp2.continuous.continuousAt r hr
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hab
  have ha' : dist (BenBelgacemBennequin.toSp2 a) y < r := by
    exact hmap (by simpa [BenBelgacemBennequin.toSp2, dist_comm] using ha)
  have hb' : dist (BenBelgacemBennequin.toSp2 b) y < r := by
    exact hmap (by simpa [BenBelgacemBennequin.toSp2, dist_comm] using hb)
  have hψeq : ψ (BenBelgacemBennequin.toSp2 a) = ψ (BenBelgacemBennequin.toSp2 b) :=
    BenBelgacemBennequin.toTgt3.symm.injective hab
  exact BenBelgacemBennequin.toSp2.injective (hinjBall ha' hb' hψeq)

/-- Feed the globally labeled mesh and transported local injectivity into the
colleague's final mesh-smoothing theorem. This produces the smooth sequence
and its uniform positive Jacobian bounds directly from `AffRegC`. -/
theorem exists_smooth_immersion_sequence_of_affRegC_locInj
    {Ω : Set (Sp 2)} {ψ : Sp 2 → Tgt 3} (hAff : Sec3.IsAffRegC ψ)
    (hinj : Sec3.LocInjOn ψ (closure Ω)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p < ⊤)
    {u : W1p 2 3 p Ω} (hu : ∀ x ∈ Ω, u.toFun x = ψ x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧ (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < BenBelgacemBennequin.modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ BenBelgacemBennequin.modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨n, m, M, hMφ⟩ := exists_articleConformingMesh_of_affRegC_locInj hAff hinj
  have hloc := locallyInjectiveOn_toArticleMap hinj
  have hinjM : ∀ x ∈ closure Ω, ∃ r : ℝ, 0 < r ∧
      InjOn M.φ (Metric.ball (BenBelgacemBennequin.toSp2.symm x) r) := by
    intro x hx
    obtain ⟨r, hr, hi⟩ := hloc (BenBelgacemBennequin.toSp2.symm x) ⟨x, hx, rfl⟩
    exact ⟨r, hr, by simpa [hMφ] using hi⟩
  have huM : ∀ x ∈ Ω, u.toFun x = BenBelgacemBennequin.toModel M.φ x := by
    intro x hx
    rw [hMφ]
    simpa [BenBelgacemBennequin.toModel] using hu x hx
  exact M.final_of_local_injectivity_and_edge_geometry_of_nonempty
    hΩ hΩb hΩne hp1 hpt hinjM huM

/-- Apply the smooth-sequence construction directly to an element of the
locally injective regular-affine class used in the article. -/
theorem exists_smooth_sequence_of_mem_AffLiReg
    {Ω : Set (Sp 2)} {P : ℝ≥0∞} {u : W1p 2 3 P Ω}
    (hAff : u ∈ Sec3.AffLiReg P Ω) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hP1 : 1 ≤ P) (hPtop : P < ⊤) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧ (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < BenBelgacemBennequin.modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ BenBelgacemBennequin.modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) P (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        P (volume.restrict Ω)) atTop (𝓝 0) := by
  rcases hAff with ⟨ψ, hReg, hInj, hFun, _hGrad⟩
  have hu : ∀ x ∈ Ω, u.toFun x = ψ x := by
    intro x hx
    rw [hFun]
  exact exists_smooth_immersion_sequence_of_affRegC_locInj hReg hInj
    hΩ hΩb hΩne hP1 hPtop hu

/-- Prove the article's regular-affine approximation statement by smoothing on
the finite-element mesh, cutting the smooth maps off globally, and converting
the model-Jacobian bound into the required wedge-norm bound. -/
theorem citedBenBelgacemBennequin_proof {P : ℝ≥0∞} :
    Sec3.CitedBenBelgacemBennequin P := by
  intro hP1 hPtop S hS hSb u hAff
  by_cases hne : ∃ x, x ∈ S
  · have hne' : S.Nonempty := hne
    obtain ⟨ψ, δ, hδ, hψ, _hpos, hmodel, hval, hder⟩ :=
      exists_smooth_sequence_of_mem_AffLiReg hAff hS hSb hne' hP1 hPtop
    have hmodel_closure : ∀ n x, x ∈ closure S →
        δ ≤ BenBelgacemBennequin.modelJacobian (ψ n) x := by
      intro n x hx
      exact modelJacobian_lower_bound_on_closure (hψ n) (hmodel n) x hx
    have hcut : ∀ n, ∃ g : Sp 2 → Tgt 3, ∃ v : W1p 2 3 P S, ∃ K : ℝ≥0,
        ContDiff ℝ 1 g ∧ LipschitzWith K g ∧ v.toFun = g ∧
        v.grad = fderiv ℝ g ∧
        (∀ x ∈ closure S, g x = ψ n x) ∧
        (∀ x ∈ closure S, fderiv ℝ g x = fderiv ℝ (ψ n) x) := fun n =>
      exists_W1p_lipschitz_cutoff hS hSb (hψ n)
    choose g s K hg hK hsfun hsgrad hval' hder' using hcut
    have huGrad : u.grad =ᵐ[volume.restrict S] fderiv ℝ u.toFun := by
      rcases hAff with ⟨ψ₀, _, _, hfun, hgrad⟩
      have heq : fderiv ℝ ψ₀ = fderiv ℝ u.toFun :=
        congrArg (fderiv ℝ) hfun.symm
      exact hgrad.trans (ae_of_all _ fun x => congrFun heq x)
    have hvalEq : ∀ n, eLpNorm ((s n).toFun - u.toFun) P
        (volume.restrict S) = eLpNorm (ψ n - u.toFun) P (volume.restrict S) := by
      intro n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      rw [hsfun n]
      change g n x - u.toFun x = ψ n x - u.toFun x
      rw [hval' n x (subset_closure hx)]
    have hderEq : ∀ n, eLpNorm ((s n).grad - u.grad) P
        (volume.restrict S) = eLpNorm
          (fun x => fderiv ℝ (ψ n) x - fderiv ℝ u.toFun x) P
            (volume.restrict S) := by
      intro n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hS.measurableSet, huGrad] with x hx hu'
      rw [hsgrad n]
      change fderiv ℝ (g n) x - u.grad x =
        fderiv ℝ (ψ n) x - fderiv ℝ u.toFun x
      rw [hder' n x (subset_closure hx), hu']
    have hstrong : Sec3.W1pStrongTendsto s u := by
      constructor
      · have heq : (fun n => eLpNorm ((s n).toFun - u.toFun) P
            (volume.restrict S)) =
          (fun n => eLpNorm (ψ n - u.toFun) P (volume.restrict S)) := by
            funext n; exact hvalEq n
        simpa [heq] using hval
      · have heq : (fun n => eLpNorm ((s n).grad - u.grad) P
            (volume.restrict S)) =
          (fun n => eLpNorm
            (fun x => fderiv ℝ (ψ n) x - fderiv ℝ u.toFun x) P
              (volume.restrict S)) := by
            funext n; exact hderEq n
        simpa [heq] using hder
    refine ⟨s, g, δ / 3, by linarith, ?_, hstrong⟩
    intro n
    refine ⟨hg n, ⟨K n, hK n⟩, hsfun n, hsgrad n, ?_⟩
    intro x hx
    have hJ : BenBelgacemBennequin.modelJacobian (g n) x =
        BenBelgacemBennequin.modelJacobian (ψ n) x :=
      modelJacobian_eq_of_fderiv_eq (hder' n x hx)
    have hδg : δ ≤ BenBelgacemBennequin.modelJacobian (g n) x := by
      rw [hJ]
      exact hmodel_closure n x hx
    exact wedge_lower_of_modelJacobian_lower hδg
  · have hSempty : S = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false]
      constructor
      · intro hx
        exact (hne ⟨x, hx⟩).elim
      · intro hx
        exact hx.elim
    let z : Sp 2 → Tgt 3 := fun _ => 0
    have hz : LipschitzWith 0 z := LipschitzWith.of_dist_le_mul fun x y => by simp [z]
    let sz : W1p 2 3 P S := Sec3.W1p.ofLipschitz hS.measurableSet hSb hz
    refine ⟨fun _ => sz, fun _ => z, 1, by norm_num, ?_, ?_⟩
    · intro n
      refine ⟨by fun_prop, ⟨0, hz⟩, ?_, ?_, ?_⟩
      · simp [sz, z, Sec3.W1p.ofLipschitz_toFun]
      · simp [sz, z, Sec3.W1p.ofLipschitz_grad]
      · simp [hSempty]
    · constructor <;> simp [Sec3.W1pStrongTendsto, hSempty, sz]

/-- An open neighborhood covered by the labeled mesh triangles supplies the
closure-interior coverage condition needed to package the mesh as an article
conforming mesh. -/
lemma regularPlaneMesh_closure_interior_of_open_cover {n : ℕ}
    {Ω : Set (Sp 2)} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) (U : Set BenBelgacemBennequin.E2)
    (hU : IsOpen U)
    (hclosure : BenBelgacemBennequin.toSp2.symm '' closure Ω ⊆ U)
    (hcover : U ⊆ ⋃ i,
      (regularPlaneMeshOfRegularMesh vert hM).triangle i) :
    BenBelgacemBennequin.toSp2.symm '' closure Ω ⊆
      interior (⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i) := by
  intro x hx
  exact interior_maximal hcover hU (hclosure hx)

/-- Package an affine map on a regular source mesh as an article mesh. The
remaining neighborhood-coverage condition is stated explicitly. -/
theorem exists_articleConformingMesh_of_regularMesh {n : ℕ}
    {Ω : Set (Sp 2)} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) {ψ : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3}
    (hcont : Continuous ψ)
    (A : Fin n → BenBelgacemBennequin.E2 →L[ℝ] BenBelgacemBennequin.E3)
    (b : Fin n → BenBelgacemBennequin.E3)
    (haff : ∀ i x, x ∈ (regularPlaneMeshOfRegularMesh vert hM).triangle i →
      ψ x = A i x + b i)
    (hzero : ∀ x, x ∉ ⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i → ψ x = 0)
    (hclosure : BenBelgacemBennequin.toSp2.symm '' closure Ω ⊆
      interior (⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i)) :
    ∃ M : BenBelgacemBennequin.ArticleConformingMesh n
      (meshVertices vert).card Ω,
      M.φ = ψ ∧ (∀ x, x ∉ ⋃ i, M.triangle i → ψ x = 0) := by
  exact BenBelgacemBennequin.exists_articleConformingMesh_of_affine_mesh hcont
    (regularPlaneMeshOfRegularMesh vert hM) A b haff hzero hclosure

/-- Open-neighborhood form of the regular-mesh bridge: the coverage is proved
from an explicit open set instead of being supplied as a separate interior
inclusion. -/
theorem exists_articleConformingMesh_of_regularMesh_of_open_cover {n : ℕ}
    {Ω : Set (Sp 2)} (vert : Fin n → Fin 3 → Sp 2)
    (hM : Sec3.IsRegularMesh vert) {ψ : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3}
    (hcont : Continuous ψ)
    (A : Fin n → BenBelgacemBennequin.E2 →L[ℝ] BenBelgacemBennequin.E3)
    (b : Fin n → BenBelgacemBennequin.E3)
    (haff : ∀ i x, x ∈ (regularPlaneMeshOfRegularMesh vert hM).triangle i →
      ψ x = A i x + b i)
    (hzero : ∀ x, x ∉ ⋃ i, (regularPlaneMeshOfRegularMesh vert hM).triangle i → ψ x = 0)
    (U : Set BenBelgacemBennequin.E2) (hU : IsOpen U)
    (hclosure : BenBelgacemBennequin.toSp2.symm '' closure Ω ⊆ U)
    (hcover : U ⊆ ⋃ i,
      (regularPlaneMeshOfRegularMesh vert hM).triangle i) :
    ∃ M : BenBelgacemBennequin.ArticleConformingMesh n
      (meshVertices vert).card Ω,
      M.φ = ψ ∧ (∀ x, x ∉ ⋃ i, M.triangle i → ψ x = 0) := by
  apply exists_articleConformingMesh_of_regularMesh vert hM hcont A b haff hzero
  exact regularPlaneMesh_closure_interior_of_open_cover vert hM U hU hclosure hcover

end Det3D2D.Bridge
