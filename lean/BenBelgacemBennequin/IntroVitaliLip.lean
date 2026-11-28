import BenBelgacemBennequin.IntroDacorogna
import Homogenization.DensityZaff

/-! A uniform-Lipschitz version of the Vitali cell competitor. -/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {N m : ℕ}

/-- A rescaled Vitali-cell competitor retains the Lipschitz constant of its cell profile.
The amplitude can therefore be sent to zero while the gradients stay distributionally
well controlled. -/
theorem exists_vitali_competitor_uniform_lip
    (L : Mat m N → ℝ≥0∞) {A : Set (Sp N)} (hA : IsOpen A)
    {φ : Sp N → Tgt m} (hφ : φ ∈ (Aff0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)))
    {K : ℝ≥0} (hK : LipschitzWith K φ) {M : ℝ} (hM : ∀ y, ‖φ y‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (ξ : Mat m N) :
    ∃ Φ ∈ (Aff0 A : Set (Sp N → Tgt m)), LipschitzWith K Φ ∧
      (∀ x, ‖Φ x‖ ≤ 2 * δ * M) ∧
      ∫⁻ x in A, L (ξ + fderiv ℝ Φ x) =
        volume A * ∫⁻ y in cube 1 0, L (ξ + fderiv ℝ φ y) := by
  classical
  obtain ⟨-, n, V, ζ, -, h0, hVo, hVU, hVd, hVf, hVc, hφV⟩ := Aff0.data hφ
  obtain ⟨u, huc, hu, hud, hcov⟩ := exists_vitali_cells hA hδ
  have : Countable u := huc.to_subtype
  set ρ : u → ℝ := fun a => 2 * a.1.2
  set cen : u → Sp N := fun a => a.1.1
  have hρ : ∀ a, 0 < ρ a := fun a => by
    have := (hu a.1 a.2).1
    simp only [ρ]
    positivity
  set O : u → Set (Sp N) := fun a => cube (ρ a) (cen a)
  have hOo : ∀ a, IsOpen (O a) := fun a => isOpen_cube _ _
  have hOA : ∀ a, O a ⊆ A := fun a => (hu a.1 a.2).2.2
  have hOd : Pairwise fun a b => Disjoint (O a) (O b) := fun a b hab =>
    hud a.2 b.2 fun e => hab (Subtype.ext e)
  have hcovO : volume (A \ ⋃ a, O a) = 0 := by
    rw [← hcov]
    congr 1
    rw [biUnion_eq_iUnion]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set f : u → Sp N → Tgt m := fun a => zcopy φ (ρ a) (cen a)
  have hf : ∀ a, LipschitzWith K (f a) := fun a => zcopy_lipschitz (hρ a) _ hK
  have hf0 : ∀ a, ∀ y ∉ O a, f a y = 0 := fun a y hy => zcopy_eq_zero (hρ a) _ h0 hy
  set Φ : Sp N → Tgt m := fun x => ∑' a, f a x
  have hΦLip : LipschitzWith K Φ := lipschitzWith_tsum_cells hOo hOd hf hf0
  have hΦloc : ∀ a, ∀ x ∈ O a, Φ =ᶠ[𝓝 x] f a := fun a x hx => by
    filter_upwards [(hOo a).mem_nhds hx] with z hz using tsum_cells_of_mem hOd hf0 hz
  set P : u → Fin n → Set (Sp N) := fun a l => affMap (ρ a) (cen a) ⁻¹' V l
  have hPO : ∀ a l, P a l ⊆ O a := fun a l => by
    change affMap (ρ a) (cen a) ⁻¹' V l ⊆ cube (ρ a) (cen a)
    rw [← preimage_affMap_cube (hρ a) (cen a)]
    exact preimage_mono (hVU l)
  set W : Fin n → Set (Sp N) := fun l => ⋃ a, P a l
  have hOW : ∀ a l, O a ∩ W l ⊆ P a l := by
    rintro a l z ⟨hzO, hzW⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hzW
    by_cases hab : a = b
    · exact hab ▸ hb
    · exact absurd (hPO b l hb) (Set.disjoint_left.1 (hOd hab) hzO)
  have hnull : ∀ a (S : Set (Sp N)), volume S = 0 →
      volume (affMap (ρ a) (cen a) ⁻¹' S) = 0 := fun a S hS => by
    rw [volume_preimage_affMap (hρ a), hS, mul_zero]
  refine ⟨Φ, ⟨⟨K, hΦLip⟩, fun y hy => tsum_cells_of_notMem hf0 fun a h => hy (hOA a h),
    ⟨K, hΦLip.lipschitzOnWith⟩, n, W, ζ, fun l => isOpen_iUnion fun a =>
      (hVo l).preimage (continuous_affMap (hρ a) _), fun l => iUnion_subset fun a =>
        (hPO a l).trans (hOA a), ?_, fun l => ?_, ?_, fun l y hy => ?_⟩,
      hΦLip, fun x => ?_, ?_⟩
  · intro l l' hll'
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz'
    by_cases hab : a = b
    · subst hab
      exact (hVd hll').le_bot ⟨ha, hb⟩
    · exact (hOd hab).le_bot ⟨hPO a l ha, hPO b l' hb⟩
  · refine measure_mono_null (t := (A \ ⋃ a, O a) ∪
      ⋃ a, affMap (ρ a) (cen a) ⁻¹' (cube 1 0 ∩ frontier (V l))) ?_
      (measure_union_null hcovO (measure_iUnion_null fun a => hnull a _ (hVf l)))
    rintro y ⟨hyA, hyf⟩
    by_cases hy : ∃ a, y ∈ O a
    · obtain ⟨a, ha⟩ := hy
      refine Or.inr (mem_iUnion.2 ⟨a, ?_, ?_⟩)
      · have : y ∈ affMap (ρ a) (cen a) ⁻¹' cube 1 0 := by
          rw [preimage_affMap_cube (hρ a)]
          exact ha
        exact this
      · change y ∈ affMap (ρ a) (cen a) ⁻¹' frontier (V l)
        rw [← frontier_preimage_affMap (hρ a)]
        refine ⟨closure_mono (hOW a l) ((hOo a).inter_closure ⟨ha, frontier_subset_closure hyf⟩), ?_⟩
        intro hint
        exact hyf.2 (interior_mono (subset_iUnion (fun b => P b l) a) hint)
    · exact Or.inl ⟨hyA, fun h => hy (mem_iUnion.1 h)⟩
  · refine measure_mono_null (t := (A \ ⋃ a, O a) ∪
      ⋃ a, affMap (ρ a) (cen a) ⁻¹' (cube 1 0 \ ⋃ l, V l)) ?_
      (measure_union_null hcovO (measure_iUnion_null fun a => hnull a _ hVc))
    rintro y ⟨hyA, hyW⟩
    by_cases hy : ∃ a, y ∈ O a
    · obtain ⟨a, ha⟩ := hy
      refine Or.inr (mem_iUnion.2 ⟨a, ?_, fun h => hyW ?_⟩)
      · have : y ∈ affMap (ρ a) (cen a) ⁻¹' cube 1 0 := by
          rw [preimage_affMap_cube (hρ a)]
          exact ha
        exact this
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨a, hl⟩⟩
    · exact Or.inl ⟨hyA, fun h => hy (mem_iUnion.1 h)⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    exact (zcopy_hasFDerivAt (hρ a) (cen a) (hφV l _ ha)).congr_of_eventuallyEq
      (hΦloc a y (hPO a l ha))
  · by_cases hx : ∃ a, x ∈ O a
    · obtain ⟨a, ha⟩ := hx
      rw [show Φ x = f a x from tsum_cells_of_mem hOd hf0 ha]
      simp only [f, zcopy, inv_inv, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ a)]
      have hρδ : ρ a ≤ 2 * δ := by
        have := (hu a.1 a.2).2.1
        simp only [ρ]
        linarith
      calc
        ρ a * ‖φ (affMap (ρ a) (cen a) x)‖ ≤ ρ a * M :=
          mul_le_mul_of_nonneg_left (hM _) (hρ a).le
        _ ≤ 2 * δ * M := mul_le_mul_of_nonneg_right hρδ hM0
    · push Not at hx
      rw [show Φ x = 0 from tsum_cells_of_notMem hf0 hx, norm_zero]
      positivity
  · have hAO : A =ᵐ[volume] ⋃ a, O a :=
      ae_eq_set.2 ⟨hcovO, by rw [sdiff_eq_empty.2 (iUnion_subset hOA), measure_empty]⟩
    rw [setLIntegral_congr hAO, lintegral_iUnion (fun a => (hOo a).measurableSet) hOd,
      measure_congr hAO, measure_iUnion hOd fun a => (hOo a).measurableSet,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [setLIntegral_congr_fun (hOo a).measurableSet
      (g := fun x => L (ξ + fderiv ℝ (f a) x)) fun x hx => by rw [(hΦloc a x hx).fderiv_eq],
      lintegral_zcopy (hρ a), volume_cube, ENNReal.ofReal_pow (hρ a).le]

end

end BenBelgacemBennequin
