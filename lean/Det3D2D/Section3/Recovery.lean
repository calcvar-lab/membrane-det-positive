/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.2.2 / §3.3.2 — Cœur de la preuve des Propositions `det>0Prop2` et `det>0Prop3` :
convergence des énergies le long de la suite de recouvrement `φ̂_ε(x, x₃) = ψ(x) + ε x₃ φ(x)`.

Après changement d'échelle (`ThinDomain.lean`), `∇_ε φ̂_ε(x, x₃) = (∇ψ(x) + ε x₃ ∇φ(x) | φ(x))`, et
l'article établit (équations `CoNdItioN(c3)` et `finalequality`) :
`lim_{ε→0} ∫_{Σ₁} W(∇ψ(x) + ε x₃ ∇φ(x) | φ(x)) = ∫_Σ W(∇ψ(x) | φ(x))`
dès que `det(∇ψ | φ) ≥ a > 0` sur `Σ̄`. C'est l'énoncé `tendsto_recovery_energy` ci-dessous, pour
des champs continus quelconques `A = ∇ψ`, `B = ∇φ` et `φ`.
-/
import Det3D2D.Section3.ThinDomain

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal

namespace Det3D2D

namespace Sec3

lemma volume_thin_lt_top {S : Set (Sp 2)} (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    volume (thin S) < ∞ := by
  rw [thin_eq_preimage, measurePreserving_splitE.measure_preimage
    (measurableSet_Ioo.prod hSm).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    volume_Ioo_half, one_mul]
  exact hSb.measure_lt_top

/-- **Convergence des énergies de recouvrement** (`CoNdItioN(c3)` et `finalequality`).
Soient `Σ` borné mesurable, `A, B : Σ̄ → 𝕄^{3×2}` et `φ : Σ̄ → ℝ³` continues, avec
`det(A(x) | φ(x)) ≥ a > 0` sur `Σ̄`, et `W` continue vérifiant `Hyp3Example:m=N`. Alors
`∫_{Σ₁} W(A(x) + ε x₃ B(x) | φ(x)) → ∫_Σ W(A(x) | φ(x))` quand `ε → 0⁺`. -/
theorem tendsto_recovery_energy {p : ℝ} (hp : 0 ≤ p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSm : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {A B : Sp 2 → M32} {φ : Sp 2 → V3}
    (hA : Continuous A) (hB : Continuous B) (hφ : Continuous φ) {a : ℝ} (ha : 0 < a)
    (hdet : ∀ x ∈ closure S, a ≤ wedge (A x) ⬝ᵥ φ x) :
    Tendsto (fun ε : ℝ => ∫⁻ y in thin S, W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))))
      (𝓝[>] 0) (𝓝 (∫⁻ x in S, W (aug (A x) (φ x)))) := by
  -- Continuité de l'intégrande en `(ε, x, t)`.
  set g : ℝ → Sp 2 × ℝ → M33 := fun ε z => aug (A z.1 + (ε * z.2) • B z.1) (φ z.1) with hg
  have hgc : Continuous fun q : ℝ × (Sp 2 × ℝ) => g q.1 q.2 := by
    refine continuous_aug.comp (Continuous.prodMk ?_ ?_)
    · exact (hA.comp (continuous_fst.comp continuous_snd)).add
        ((continuous_fst.mul (continuous_snd.comp continuous_snd)).smul
          (hB.comp (continuous_fst.comp continuous_snd)))
    · exact hφ.comp (continuous_fst.comp continuous_snd)
  have hdetc : Continuous fun q : ℝ × (Sp 2 × ℝ) => det33 (g q.1 q.2) :=
    Sec3.continuous_det_aug.comp ((by
      refine Continuous.prodMk ?_ ?_
      · exact (hA.comp (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.mul (continuous_snd.comp continuous_snd)).smul
            (hB.comp (continuous_fst.comp continuous_snd)))
      · exact hφ.comp (continuous_fst.comp continuous_snd)) :
        Continuous fun q : ℝ × (Sp 2 × ℝ) =>
          (A q.2.1 + (q.1 * q.2.2) • B q.2.1, φ q.2.1))
  -- Le compact `K = Σ̄ × [-1/2, 1/2]`.
  set K : Set (Sp 2 × ℝ) := closure S ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hK : IsCompact K := hSb.isCompact_closure.prod isCompact_Icc
  -- Minoration uniforme du déterminant pour `ε` petit (`CoNdItioN(c3)`).
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, a / 2 < det33 (g ε z) := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have h0 : a / 2 < det33 (g 0 z) := by
      simp only [hg, zero_mul, zero_smul, add_zero, det33_aug]
      linarith [hdet z.1 hz.1]
    exact (hdetc.continuousAt (x := ((0 : ℝ), z))).eventually (lt_mem_nhds h0)
  -- Bornes uniformes sur `K`.
  obtain ⟨MA, hMA⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨MB, hMB⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨Mφ, hMφ⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  set M : ℝ := |MA| + |MB| + |Mφ|
  obtain ⟨c, hc, hcW⟩ := hgrowth (a / 2) (half_pos ha)
  set bound : ℝ≥0∞ := ENNReal.ofReal (c * (1 + M ^ p))
  have hnorm : ∀ ε : ℝ, |ε| ≤ 1 → ∀ z ∈ K, ‖g ε z‖ ≤ M := by
    intro ε hε z hz
    have hx := hz.1
    have ht : |z.2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hz.2.1], hz.2.2⟩
    have hεt : |ε * z.2| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg z.2]
    calc ‖g ε z‖ ≤ ‖A z.1 + (ε * z.2) • B z.1‖ + ‖φ z.1‖ := norm_aug_le _ _
      _ ≤ ‖A z.1‖ + |ε * z.2| * ‖B z.1‖ + ‖φ z.1‖ := by
          gcongr
          calc ‖A z.1 + (ε * z.2) • B z.1‖ ≤ ‖A z.1‖ + ‖(ε * z.2) • B z.1‖ := norm_add_le _ _
            _ = ‖A z.1‖ + |ε * z.2| * ‖B z.1‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |MA| + 1 * |MB| + |Mφ| := by
          gcongr
          · exact (hMA z.1 hx).trans (le_abs_self _)
          · exact (hMB z.1 hx).trans (le_abs_self _)
          · exact (hMφ z.1 hx).trans (le_abs_self _)
      _ = M := by ring
  have hbound_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂(volume.restrict (thin S)),
      W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))) ≤ bound := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ 1 := by
      have : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 one_pos
      filter_upwards [this] with ε hε
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hε
    filter_upwards [nhdsWithin_le_nhds (hdet_ev.and h1)] with ε ⟨hε, hε1⟩
    refine (ae_restrict_iff' (measurableSet_thin hSm)).2 (Eventually.of_forall fun y hy => ?_)
    have hz : (hor y, y 2) ∈ K := ⟨subset_closure hy.1, Ioo_subset_Icc_self hy.2⟩
    refine (hcW _ (hε _ hz).le).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc.le
    exact Real.rpow_le_rpow (norm_nonneg _) (hnorm ε hε1 _ hz) hp
  -- Mesurabilité et limite ponctuelle.
  have hmeas : ∀ ε : ℝ, Measurable fun y : Sp 3 =>
      W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y))) := fun ε =>
    (hW.comp (hgc.comp ((continuous_const.prodMk
      (continuous_hor.prodMk (continuous_apply 2)))))).measurable
  have hlim : ∀ y : Sp 3, Tendsto (fun ε : ℝ =>
      W (aug (A (hor y) + (ε * y 2) • B (hor y)) (φ (hor y)))) (𝓝[>] 0)
      (𝓝 (W (aug (A (hor y)) (φ (hor y))))) := by
    intro y
    have hcont : Continuous fun ε : ℝ => W (g ε (hor y, y 2)) :=
      hW.comp (hgc.comp (continuous_id.prodMk continuous_const))
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [hg] using this
  have hfin : ∫⁻ _ in thin S, bound ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_thin_lt_top hSm hSb).ne
  have hT := tendsto_lintegral_filter_of_dominated_convergence (fun _ => bound)
    (Eventually.of_forall hmeas) hbound_ev hfin (Eventually.of_forall hlim)
  have hlimval : ∫⁻ y in thin S, W (aug (A (hor y)) (φ (hor y))) =
      ∫⁻ x in S, W (aug (A x) (φ x)) :=
    lintegral_thin_hor hSm (fun x => W (aug (A x) (φ x)))
      (hW.comp (continuous_aug.comp (hA.prodMk hφ))).measurable
  rwa [hlimval] at hT

end Sec3

end Det3D2D
