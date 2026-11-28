import BenBelgacemBennequin.GECapacity

/-!
# Localized modifications (tools for Lemma `champ de vecteurs`)

* `exists_localized`: a smooth function vanishing on a compact null set `Z` can be
  replaced by a `W^{1,p}`-small one with the same derivative on `Z`
  (Lemma `capacite` applied to `α`, as in Lemma `consequencecvc`);
* `exists_prescribed_derivatives`: at finitely many points, any derivatives can
  be prescribed by a `W^{1,p}`-small smooth function vanishing there
  (Lemma `champ de vecteurs` (a));
* `exists_smooth_near`: smooth functions are uniformly dense on compacts
  (Stone–Weierstrass), used for Lemma `champ de vecteurs` (b).
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- **Localized modification.** -/
theorem exists_localized {Z : Set E2} (hZ : IsCompact Z) (hZ0 : volume Z = 0)
    {α : E2 → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hαZ : ∀ z ∈ Z, α z = 0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧ eLpNorm β p volume ≤ η ∧
      eLpNorm (fun x => fderiv ℝ β x) p volume ≤ η ∧
      (∀ z ∈ Z, fderiv ℝ β z = fderiv ℝ α z) ∧
      ∀ x, x ∉ cthickening ρ Z → fderiv ℝ β x = 0 := by
  obtain ⟨ω, hωs, -, ⟨s, hs, hω1⟩, hωsupp, hval, hgrad⟩ :=
    exists_capacity_cutoff hZ hZ0 (hα.of_le (by exact_mod_cast le_top)) hαZ hp0 hp hη hρ
  refine ⟨fun x => ω x * α x, hωs.mul hα, hval, hgrad, ?_, ?_⟩
  · intro z hz
    apply EventuallyEq.fderiv_eq
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hs Z hz)] with y hy
    rw [hω1 y hy, one_mul]
  · intro x hx
    have hev : (fun y => ω y * α y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hx] with y hy
      have : ω y = 0 := by by_contra h; exact hy (hωsupp y h)
      rw [this, zero_mul]
    rw [hev.fderiv_eq, fderiv_const_apply]

/-- Distinct points of a finite set are uniformly separated. -/
theorem exists_separation {C : Set E2} (hC : C.Finite) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ρ < dist a b := by
  classical
  set T := hC.toFinset
  set P := (T ×ˢ T).filter fun q : E2 × E2 => q.1 ≠ q.2
  by_cases hP : P.Nonempty
  · obtain ⟨q, hq, hmin⟩ := P.exists_min_image (fun q => dist q.1 q.2) hP
    have hq' := (Finset.mem_filter.mp hq).2
    refine ⟨dist q.1 q.2 / 2, by have := dist_pos.mpr hq'; positivity, fun a ha b hb hab => ?_⟩
    have hmem : (a, b) ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hC.mem_toFinset.mpr ha, hC.mem_toFinset.mpr hb⟩, hab⟩
    have := hmin _ hmem
    have hpos := dist_pos.mpr hq'
    simp only at this
    linarith
  · refine ⟨1, one_pos, fun a ha b hb hab => absurd ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hC.mem_toFinset.mpr ha, hC.mem_toFinset.mpr hb⟩, hab⟩⟩ hP⟩

set_option maxHeartbeats 1000000 in
/-- **Prescribed derivatives at finitely many points.** -/
theorem exists_prescribed_derivatives {C : Set E2} (hC : C.Finite) (d : E2 → E2 →L[ℝ] ℝ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ β : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧ eLpNorm β p volume ≤ η ∧
      eLpNorm (fun x => fderiv ℝ β x) p volume ≤ η ∧ ∀ a ∈ C, fderiv ℝ β a = d a := by
  classical
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  obtain ⟨ρ, hρ, hsep⟩ := exists_separation hC
  set T := hC.toFinset
  set N : ℝ≥0∞ := (T.card : ℝ≥0∞)
  set η' : ℝ≥0∞ := η / (N + 1)
  have hη' : 0 < η' := ENNReal.div_pos hη.ne' (by simp [N])
  have hloc : ∀ a : E2, ∃ β : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧ eLpNorm β p volume ≤ η' ∧
      eLpNorm (fun x => fderiv ℝ β x) p volume ≤ η' ∧
      (∀ z ∈ ({a} : Set E2), fderiv ℝ β z = fderiv ℝ (fun x => d a (x - a)) z) ∧
      ∀ x, x ∉ cthickening ρ {a} → fderiv ℝ β x = 0 := fun a =>
    exists_localized isCompact_singleton (measure_singleton a)
      ((d a).contDiff.comp (contDiff_id.sub contDiff_const)) (by simp) hp0 hp hη' hρ
  choose β hβs hβv hβg hβa hβz using hloc
  have hderα : ∀ a, fderiv ℝ (fun x => d a (x - a)) a = d a := by
    intro a
    have h1 : (fun x => d a (x - a)) = fun x => d a x - d a a := by
      funext x; simp [map_sub]
    rw [h1]
    exact ((d a).hasFDerivAt.sub_const _).fderiv
  have hdiff : ∀ a x, DifferentiableAt ℝ (β a) x := fun a x =>
    (hβs a).differentiable (by simp) x
  have hsumle : (∑ a ∈ T, η') ≤ η := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (T.card : ℝ≥0∞) * η' ≤ (N + 1) * (η / (N + 1)) := by
          gcongr; exact le_self_add
      _ ≤ η := ENNReal.mul_div_le
  have hmeas : ∀ a, AEStronglyMeasurable (β a) volume := fun a =>
    (hβs a).continuous.aestronglyMeasurable
  have hmeasg : ∀ a, AEStronglyMeasurable (fun x => fderiv ℝ (β a) x) volume := fun a =>
    ((hβs a).continuous_fderiv (by simp)).aestronglyMeasurable
  have hfd : ∀ x, fderiv ℝ (fun y => ∑ a ∈ T, β a y) x = ∑ a ∈ T, fderiv ℝ (β a) x := by
    intro x
    have : (fun y => ∑ a ∈ T, β a y) = ∑ a ∈ T, β a := by funext y; simp
    rw [this, fderiv_sum fun a _ => hdiff a x]
  refine ⟨fun y => ∑ a ∈ T, β a y, ContDiff.sum fun a _ => hβs a, ?_, ?_, ?_⟩
  · have : (fun y => ∑ a ∈ T, β a y) = ∑ a ∈ T, β a := by funext y; simp
    rw [this]
    calc eLpNorm (∑ a ∈ T, β a) p volume ≤ ∑ a ∈ T, eLpNorm (β a) p volume :=
          eLpNorm_sum_le (fun a _ => hmeas a) hp1
      _ ≤ ∑ a ∈ T, η' := Finset.sum_le_sum fun a _ => hβv a
      _ ≤ η := hsumle
  · have : (fun x => fderiv ℝ (fun y => ∑ a ∈ T, β a y) x) =
        ∑ a ∈ T, fun x => fderiv ℝ (β a) x := by
      funext x; rw [hfd x]; simp
    rw [this]
    calc eLpNorm (∑ a ∈ T, fun x => fderiv ℝ (β a) x) p volume
        ≤ ∑ a ∈ T, eLpNorm (fun x => fderiv ℝ (β a) x) p volume :=
          eLpNorm_sum_le (ε' := E2 →L[ℝ] ℝ) (fun a _ => hmeasg a) hp1
      _ ≤ ∑ a ∈ T, η' := Finset.sum_le_sum fun a _ => hβg a
      _ ≤ η := hsumle
  · intro b hb
    rw [hfd b, Finset.sum_eq_single b]
    · rw [hβa b b rfl, hderα]
    · intro a ha hab
      apply hβz a b
      rw [cthickening_singleton a hρ.le, mem_closedBall, not_le]
      rw [dist_comm]; exact hsep a (hC.mem_toFinset.mp ha) b hb hab
    · intro hbT; exact absurd (hC.mem_toFinset.mpr hb) hbT

/-- **Stone–Weierstrass**: smooth functions approximate continuous ones
uniformly on compacts. -/
theorem exists_smooth_near {Q : Set E2} (hQ : IsCompact Q) {u : E2 → ℝ}
    (hu : ContinuousOn u Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ x ∈ Q, |G x - u x| < δ := by
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  set f : C(Q, ℝ) := ⟨Q.domRestrict u, hu.domRestrict⟩
  let A : Subalgebra ℝ C(Q, ℝ) :=
    { carrier := {φ | ∃ F : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ x : Q, φ x = F x}
      mul_mem' := by
        rintro a b ⟨F, hF, haF⟩ ⟨H, hH, hbH⟩
        exact ⟨fun x => F x * H x, hF.mul hH, fun x => by simp [haF, hbH]⟩
      add_mem' := by
        rintro a b ⟨F, hF, haF⟩ ⟨H, hH, hbH⟩
        exact ⟨fun x => F x + H x, hF.add hH, fun x => by simp [haF, hbH]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    set w : E2 := (x : E2) - y
    have hw : w ≠ 0 := sub_ne_zero.mpr (fun h => hxy (Subtype.ext h))
    refine ⟨fun q : Q => inner ℝ w (q : E2), ⟨⟨fun q : Q => inner ℝ w (q : E2), by fun_prop⟩,
      ⟨fun z => inner ℝ w z, (innerSL ℝ w).contDiff, fun q => rfl⟩, rfl⟩, ?_⟩
    intro h
    have : inner ℝ w w = 0 := by
      simp only [w, inner_sub_right] at h ⊢
      simp only [w, inner_sub_left, inner_sub_right] at h ⊢
      linarith
    exact hw (inner_self_eq_zero.mp this)
  obtain ⟨g, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep f δ hδ
  obtain ⟨F, hF, hgF⟩ := g.2
  refine ⟨F, hF, fun x hx => ?_⟩
  have h1 := ((g : C(Q, ℝ)) - f).norm_coe_le_norm ⟨x, hx⟩
  rw [ContinuousMap.sub_apply, hgF, Real.norm_eq_abs] at h1
  exact h1.trans_lt hg

end

end BenBelgacemBennequin
