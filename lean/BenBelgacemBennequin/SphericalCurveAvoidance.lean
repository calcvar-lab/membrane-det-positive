import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDimension
import BenBelgacemBennequin.HopfUmlaufsatz
import BenBelgacemBennequin.RotationPaths

/-!
# Hausdorff-measure obstruction for C¹ curves

A Lipschitz image of a compact real interval has zero two-dimensional
Hausdorff measure. Consequently it cannot contain any set of positive
two-dimensional Hausdorff measure. These are the measure-theoretic ingredients
for finding a point of the sphere omitted by a C¹ curve.
-/

open Set
open scoped MeasureTheory

namespace BenBelgacemBennequin

/-- A bounded interval in the real line has zero two-dimensional Hausdorff
measure. The proof uses the dichotomy between dimensions one and two and the
finite length of the interval. -/
theorem hausdorffMeasure_two_Icc_eq_zero (a b : ℝ) :
    (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) (Icc a b : Set ℝ) = 0 := by
  rcases MeasureTheory.Measure.hausdorffMeasure_zero_or_top
      (by norm_num : (1 : ℝ) < 2) (Icc a b : Set ℝ) with h | h
  · exact h
  · have hfinite :
        (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ)) (Icc a b : Set ℝ) ≠ ⊤ := by
      rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
      finiteness
    exact False.elim (hfinite h)

/-- A Lipschitz image of a compact interval has zero two-dimensional
Hausdorff measure, in any Borel metric target. -/
theorem hausdorffMeasure_two_image_Icc_eq_zero
    {F : Type*} [EMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {K : NNReal} {f : ℝ → F} {a b : ℝ}
    (hf : LipschitzOnWith K f (Icc a b)) :
    (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) (f '' Icc a b) = 0 := by
  apply le_antisymm
  · calc
      (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) (f '' Icc a b) ≤
          ENNReal.ofNNReal K ^ (2 : ℝ) *
            (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) (Icc a b : Set ℝ) :=
        hf.hausdorffMeasure_image_le (by norm_num)
      _ = 0 := by rw [hausdorffMeasure_two_Icc_eq_zero]; simp
  · exact bot_le

/-- Any set of positive two-dimensional Hausdorff measure contains a point
outside the image of a Lipschitz curve on a compact interval. -/
theorem exists_point_off_lipschitz_curve_of_hausdorffMeasure_pos
    {F : Type*} [EMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {K : NNReal} {f : ℝ → F} {a b : ℝ} {s : Set F}
    (hf : LipschitzOnWith K f (Icc a b))
    (hs : 0 < (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) s) :
    ∃ x ∈ s, x ∉ f '' Icc a b := by
  have hnull := hausdorffMeasure_two_image_Icc_eq_zero hf
  by_contra! h
  have hsub : s ⊆ f '' Icc a b := by
    intro x hx
    exact h x hx
  have hmono :
      (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) s ≤
        (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) (f '' Icc a b) :=
    MeasureTheory.measure_mono hsub
  rw [hnull] at hmono
  exact (not_lt_of_ge hmono) hs

/-- A C¹ map from the real line is Lipschitz on every compact interval. -/
theorem exists_lipschitzOnWith_Icc_of_contDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K f (Icc a b) := by
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc a b) (isCompact_Icc)
  exact ⟨K, hK⟩

/-- A C¹ curve omits a point from every set of positive two-dimensional
Hausdorff measure. This form applies in particular once a positive-area patch
of the sphere is exhibited. -/
theorem exists_point_off_contDiff_curve_of_hausdorffMeasure_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : ℝ → F} {a b : ℝ} {s : Set F}
    (hf : ContDiff ℝ 1 f)
    (hs : 0 < (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)) s) :
    ∃ x ∈ s, x ∉ f '' Icc a b := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_Icc_of_contDiff hf a b
  exact exists_point_off_lipschitz_curve_of_hausdorffMeasure_pos hK hs

/-- The Hausdorff dimension of the image of a C¹ curve on a compact interval
is at most one. -/
theorem dimH_image_Icc_le_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ℝ → F}
    (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    dimH (f '' Icc a b) ≤ 1 := by
  calc
    dimH (f '' Icc a b) ≤ dimH (Icc a b : Set ℝ) :=
      hf.contDiffOn.dimH_image_le convex_univ (subset_univ _)
    _ ≤ dimH (Set.univ : Set ℝ) := dimH_mono (subset_univ _)
    _ = 1 := Real.dimH_univ

/-- A C¹ curve omits a point of every set of Hausdorff dimension two. -/
theorem exists_point_off_contDiff_curve_of_dimH_eq_two
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ℝ → F} {a b : ℝ} {s : Set F}
    (hf : ContDiff ℝ 1 f) (hs : dimH s = 2) :
    ∃ x ∈ s, x ∉ f '' Icc a b := by
  by_contra! h
  have hsub : s ⊆ f '' Icc a b := by
    intro x hx
    exact h x hx
  have hdim := (dimH_mono hsub).trans (dimH_image_Icc_le_one hf a b)
  rw [hs] at hdim
  norm_num at hdim

/-- Periodicity reduces the full range of a C¹ curve to one compact period,
so its Hausdorff dimension is at most one. -/
theorem dimH_range_le_one_of_periodic
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {q : ℝ → F} {P : ℝ}
    (hq : ContDiff ℝ 1 q) (hP : 0 < P) (hper : Function.Periodic q P) :
    dimH (Set.range q) ≤ 1 := by
  have hsub : Set.range q ⊆ q '' Icc 0 P := by
    rintro y ⟨t, rfl⟩
    have ht := toIcoMod_mem_Ico hP 0 t
    refine ⟨toIcoMod hP 0 t, ⟨ht.1, by simpa using ht.2.le⟩, ?_⟩
    exact (periodic_eq_toIcoMod hP hper t).symm
  exact (dimH_mono hsub).trans (dimH_image_Icc_le_one hq 0 P)

/-- A periodic C¹ curve misses every set of Hausdorff dimension two. -/
theorem exists_point_off_periodic_curve_of_dimH_eq_two
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {q : ℝ → F} {P : ℝ} {s : Set F}
    (hq : ContDiff ℝ 1 q) (hP : 0 < P) (hper : Function.Periodic q P)
    (hs : dimH s = 2) : ∃ x ∈ s, x ∉ Set.range q := by
  by_contra! h
  have hsub : s ⊆ Set.range q := fun x hx => h x hx
  have hdim := (dimH_mono hsub).trans (dimH_range_le_one_of_periodic hq hP hper)
  rw [hs] at hdim
  norm_num at hdim

/-- The plane orthogonal to the north pole. -/
noncomputable def northPolarPlane : Submodule ℝ E3 := (ℝ ∙ northPole)ᗮ

/-- Projection of the unit sphere onto the north-polar plane contains its
open unit ball. -/
theorem unitSphere_projection_contains_ball :
    Metric.ball (0 : northPolarPlane) 1 ⊆
      northPolarPlane.orthogonalProjectionOnto '' Metric.sphere (0 : E3) 1 := by
  intro u hu
  have huNorm : ‖u‖ < 1 := by simpa using hu
  have huInner : inner ℝ (u : E3) northPole = 0 := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
    simpa only [real_inner_comm] using h
  have hnInner : inner ℝ (northPole : E3) (u : E3) = 0 := by
    simpa only [real_inner_comm] using huInner
  have hnNorm : ‖northPole‖ = 1 := by
    have hsquare : ‖northPole‖ ^ 2 = 1 := by
      rw [norm_sq_E3]
      simp [northPole]
    nlinarith [norm_nonneg northPole]
  let a : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)
  have ha : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have haSq : a ^ 2 = 1 - ‖u‖ ^ 2 := by
    simpa [a] using Real.sq_sqrt ha
  let x : E3 := (u : E3) + a • northPole
  have horth : inner ℝ (u : E3) (a • northPole) = 0 := by
    simp [inner_smul_right, huInner]
  have hsmul : ‖a • northPole‖ ^ 2 = a ^ 2 := by
    simp [norm_smul, Real.norm_eq_abs, hnNorm, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hxnorm : ‖x‖ = 1 := by
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (u : E3) (a • northPole) horth
    have hu_sq : ‖(u : E3)‖ ^ 2 = ‖u‖ ^ 2 := rfl
    have hx_sq : ‖x‖ ^ 2 = 1 := by
      dsimp [x]
      nlinarith [hsq, hsmul, haSq, hu_sq]
    nlinarith [norm_nonneg x]
  have hxSphere : x ∈ Metric.sphere (0 : E3) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, hxnorm]
  have hnOrth : northPole ∈ northPolarPlaneᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hy' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
    simpa only [real_inner_comm] using hy'
  refine ⟨x, hxSphere, ?_⟩
  change northPolarPlane.orthogonalProjectionOnto
      ((u : E3) + a • northPole) = u
  simp [map_add, map_smul,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hnOrth]

/-- The unit sphere in `E3` has Hausdorff dimension at least two. -/
theorem two_le_dimH_unitSphere : 2 ≤ dimH (Metric.sphere (0 : E3) 1) := by
  let K : Submodule ℝ E3 := northPolarPlane
  letI : Fact (Module.finrank ℝ E3 = 3) := ⟨by simp [E3]⟩
  have hn : northPole ≠ (0 : E3) := by
    intro h
    have hcoord := congrArg (fun x : E3 => x 2) h
    simp [northPole] at hcoord
  have hKdim : Module.finrank ℝ K = 2 := by
    change Module.finrank ℝ ((ℝ ∙ northPole)ᗮ) = 2
    exact Submodule.finrank_orthogonal_span_singleton (n := 2) hn
  have hball : Metric.ball (0 : K) 1 ⊆
      K.orthogonalProjectionOnto '' Metric.sphere (0 : E3) 1 := by
    simpa [K] using unitSphere_projection_contains_ball
  have hpatch : dimH (K.orthogonalProjectionOnto '' Metric.sphere (0 : E3) 1) =
      (Module.finrank ℝ K : ENNReal) := by
    apply Real.dimH_of_nonempty_interior
    refine ⟨0, ?_⟩
    apply (mem_interior_iff_mem_nhds).2
    filter_upwards [Metric.ball_mem_nhds (0 : K) (by norm_num : (0 : ℝ) < 1)] with y hy
    exact hball hy
  have hproj := K.lipschitzWith_orthogonalProjectionOnto.dimH_image_le
    (Metric.sphere (0 : E3) 1)
  rw [hpatch, hKdim] at hproj
  exact hproj

/-- Every C¹ periodic curve in the unit sphere omits a point of the sphere. -/
theorem exists_unitSphere_point_not_mem_range_periodic_C1
    {q : ℝ → E3} {P : ℝ}
    (hq : ContDiff ℝ 1 q) (hP : 0 < P) (hper : Function.Periodic q P)
    (_hqSphere : ∀ t, ‖q t‖ = 1) :
    ∃ p ∈ Metric.sphere (0 : E3) 1, p ∉ Set.range q := by
  have hdimSphere : 2 ≤ dimH (Metric.sphere (0 : E3) 1) := two_le_dimH_unitSphere
  have hdimRange : dimH (Set.range q) ≤ 1 := dimH_range_le_one_of_periodic hq hP hper
  by_contra! h
  have hsub : Metric.sphere (0 : E3) 1 ⊆ Set.range q := by
    intro p hp
    exact h p hp
  have hdim := (dimH_mono hsub).trans hdimRange
  have htwo : (2 : ENNReal) ≤ 1 := hdimSphere.trans hdim
  norm_num at htwo

end BenBelgacemBennequin
