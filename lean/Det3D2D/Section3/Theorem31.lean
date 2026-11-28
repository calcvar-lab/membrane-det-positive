/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.2.2 et Théorème `ThMemb1` (Théorème 3.1) : contrainte déterminant non nul.

* `Ibar_eq_IAff` : `Ī = Ī_aff`. L'article l'obtient par le Théorème 2.1-bis ; on le déduit ici de
  `Aff^reg_li ⊆ Aff` (`AffLiReg_subset_AffW`), du Lemme 3.12 et du Théorème 4.3 (admis) ;
* `IAff_eq_relaxOn_AffStar` : Remarque `Aff=Aff_*LoRsQuEW_0veRifieAdj` ;
* `limsup_energyRed_le_I0_aff` et `gammaLimsup_le_IAff` : **Proposition `det>0Prop2`** ;
* `gammaConverges_Ibar_ne` : **Proposition `det>0Prop4`(a)** ;
* `theorem31` : **Théorème `ThMemb1`**.
-/
import Det3D2D.Section3.DetNonzero
import Det3D2D.Section3.Theorem32
import Det3D2D.Section3.LamStep

open Set Filter Topology MeasureTheory Homogenization Det3D2D.Sec2
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {S : Set (Sp 2)}

/-! ### `Aff^reg_li ⊆ Aff` et `Ī = Ī_aff` -/

/-- Les éléments de `Aff^reg_li(Σ;ℝ³)` sont dans `Aff(Σ;ℝ³)`. -/
lemma AffLiReg_subset_AffW {P : ℝ≥0∞} (hSo' : IsOpen S) : AffLiReg P S ⊆ AffW P S := by
  rintro u ⟨ψ, ⟨hψc, n, vert, hM, haff, hψ0⟩, hinj, hu, hgrad⟩
  choose a L hL using haff
  have hcov : closure S ⊆ ⋃ j, closedTri (vert j) := subset_iUnion_of_locInjOn hinj hψ0
  have hderiv : ∀ j, ∀ y ∈ S ∩ interior (closedTri (vert j)), HasFDerivAt ψ (L j) y := by
    intro j y hy
    have hev : ψ =ᶠ[𝓝 y] fun x => a j + L j x :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hy.2) fun x hx => hL j x hx
    have := ((hasFDerivAt_const (a j) y).add (L j).hasFDerivAt).congr_of_eventuallyEq hev
    rwa [zero_add] at this
  refine ⟨{
    n := n
    V := fun j => S ∩ interior (closedTri (vert j))
    ξ := L
    isOpen := fun j => ?_
    subset := fun j => inter_subset_left
    disj := fun j l hjl => Disjoint.mono inter_subset_right inter_subset_right (hM.disjoint hjl)
    frontier_null := fun j => ?_
    cover := ?_
    cont := by rw [hu]; exact hψc.continuousOn
    hasFDeriv := fun j y hy => by rw [hu]; exact hderiv j y hy
    grad_eq := fun j => ?_ }⟩
  · exact hSo'.inter isOpen_interior
  · refine measure_mono_null (fun x hx => ?_)
      ((convex_convexHull ℝ _).addHaar_frontier volume : volume (frontier (closedTri (vert j))) = 0)
    obtain ⟨hxS, hxf⟩ := hx
    refine ⟨closure_mono (inter_subset_right.trans interior_subset) hxf.1, fun hint => hxf.2 ?_⟩
    rw [(hSo'.inter isOpen_interior).interior_eq]
    exact ⟨hxS, hint⟩
  · refine measure_mono_null (t := ⋃ j, frontier (closedTri (vert j))) (fun x hx => ?_)
      (measure_iUnion_null fun j => (convex_convexHull ℝ _).addHaar_frontier _)
    obtain ⟨hxS, hxn⟩ := hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (subset_closure hxS))
    refine mem_iUnion.2 ⟨j, subset_closure hj, fun hint => hxn ?_⟩
    exact mem_iUnion.2 ⟨j, hxS, hint⟩
  · have hm : MeasurableSet (S ∩ interior (closedTri (vert j))) :=
      (hSo'.inter isOpen_interior).measurableSet
    have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := interior
      (closedTri (vert j)))) hgrad
    filter_upwards [h1, ae_restrict_mem hm] with y hy hyV
    rw [hy, (hderiv j y hyV).fderiv]

/-- **`Ī = Ī_aff`** (voir l'en-tête : l'article utilise le Théorème 2.1-bis). -/
theorem Ibar_eq_IAff {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hTh43 : CitedTh43 (ENNReal.ofReal p)) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hgrowth : GrowthDetPos p W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) (u : W1p 2 3 (ENNReal.ofReal p) S) :
    Ibar W u = IAff W u := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  refine le_antisymm (relaxOn_mono_set (subset_univ _) _ _) ?_
  calc IAff W u ≤ IAffLi W u := relaxOn_mono_set (AffLiReg_subset_AffW hSo) _ _
    _ ≤ RIAffLi W u := IAffLi_le_RIAffLi hp0 hW hgrowth hSo hSb u
    _ ≤ RI W u := RIAffLi_le_RI hp hTh43 hgrowth hSo hSb hSL u
    _ ≤ Ibar W u := relaxOn_mono_fun _ (fun v => lintegral_mono fun x => Renv_le _ _) u

/-! ### (`Adj-Infty1`) et Remarque `Aff = Aff_*` -/

/-- (`Adj-Infty1`) : sous `Cst1prime`, `W₀(ξ) = +∞ ⇔ ξ₁ ∧ ξ₂ = 0`. -/
lemma W0_eq_top_iff_ne {W : M33 → ℝ≥0∞} (hdet0 : DetNe W) (ξ : M32) :
    W0 W ξ = ⊤ ↔ wedge ξ = 0 := by
  constructor
  · intro h
    have h1 : W (aug ξ (wedge ξ)) = ⊤ := (iInf_eq_top.1 h) _
    have h2 := (hdet0 _).1 h1
    rw [det33_aug] at h2
    exact dotProduct_self_eq_zero.1 h2
  · intro h
    exact iInf_eq_top.2 fun ζ => (hdet0 _).2 (by rw [det33_aug, h, zero_dotProduct])

/-- **Remarque `Aff=Aff_*LoRsQuEW_0veRifieAdj`** : sous `Cst1prime`, `Ī_aff` se calcule sur
`Aff_*(Σ;ℝ³)`. -/
theorem IAff_eq_relaxOn_AffStar {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : IsCoercive3 p W) (hdet0 : DetNe W)
    (u : W1p 2 3 (ENNReal.ofReal p) S) :
    IAff W u = relaxOn (AffStar (ENNReal.ofReal p) S) (I0 W) u := by
  refine le_antisymm (relaxOn_mono_set (fun v hv => hv.1) _ _) ?_
  refine le_iInf₂ fun s hs => le_iInf fun hsu => ?_
  set L := liminf (fun n => I0 W (s n)) atTop
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hL => ?_
  have hδ' : (0 : ℝ≥0∞) < δ := by exact_mod_cast hδ
  have hfreq : ∃ᶠ n in atTop, I0 W (s n) < L + δ :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL.ne hδ'.ne')
  obtain ⟨φ, hφm, hφ⟩ := extraction_of_frequently_atTop hfreq
  have hW0m : Measurable (W0 W) := (continuous_W0 hp0 hW hcoer).measurable
  have hstar : ∀ k, s (φ k) ∈ AffStar (ENNReal.ofReal p) S := fun k => by
    refine ⟨hs _, ?_⟩
    have hfin : I0 W (s (φ k)) ≠ ⊤ := ne_top_of_lt (hφ k)
    have hae := ae_lt_top' (hW0m.comp_aemeasurable
      (s (φ k)).memLp_grad.aestronglyMeasurable.aemeasurable) hfin
    filter_upwards [hae] with x hx
    exact fun h0 => hx.ne ((W0_eq_top_iff_ne hdet0 _).2 h0)
  have hT : Tendsto (fun k => s (φ k)) atTop (𝓝 u) := hsu.comp hφm.tendsto_atTop
  calc relaxOn (AffStar (ENNReal.ofReal p) S) (I0 W) u
      ≤ liminf (fun k => I0 W (s (φ k))) atTop := relaxOn_le hstar hT
    _ ≤ L + δ := liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hφ k).le)

/-! ### Gradient affine par morceaux -/

section Fpw

variable {P : ℝ≥0∞} {u : W1p 2 3 P S}

/-- Le gradient `∇ψ = ξᵢ` sur `Vᵢ` (et `0` ailleurs). -/
noncomputable def AffData.F (d : AffData u) (x : Sp 2) : M32 :=
  ∑ i, (d.V i).indicator (fun _ => d.ξ i) x

lemma AffData.F_of_mem (d : AffData u) {k : Fin d.n} {x : Sp 2} (hx : x ∈ d.V k) :
    d.F x = d.ξ k := by
  rw [AffData.F, Finset.sum_eq_single k]
  · exact indicator_of_mem hx _
  · intro i _ hik; exact indicator_of_notMem (fun h => hik ((d.mem_iff hx i).1 h)) _
  · simp

lemma AffData.measurable_F (d : AffData u) : Measurable d.F :=
  Finset.measurable_sum _ fun i _ => measurable_const.indicator (d.isOpen i).measurableSet

lemma AffData.norm_F_le (d : AffData u) (x : Sp 2) : ‖d.F x‖ ≤ ∑ i, ‖d.ξ i‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_indicator_le_norm_self _ _)

lemma AffData.ae_mem (d : AffData u) : ∀ᵐ x ∂(volume.restrict S), x ∈ ⋃ i, d.V i := by
  rw [ae_iff, Measure.restrict_apply (show MeasurableSet {a | a ∉ ⋃ i, d.V i} from
    (MeasurableSet.iUnion fun i => (d.isOpen i).measurableSet).compl)]
  exact measure_mono_null (t := S \ ⋃ i, d.V i) (fun x hx => ⟨hx.2, hx.1⟩) d.cover

lemma AffData.ae_grad_eq_F (d : AffData u) : ∀ᵐ x ∂(volume.restrict S), u.grad x = d.F x := by
  have h : ∀ k, ∀ᵐ x ∂(volume.restrict S), x ∈ d.V k → u.grad x = d.F x := fun k => by
    have := (ae_restrict_iff' (d.isOpen k).measurableSet).1 (d.grad_eq k)
    exact ae_restrict_of_ae (this.mono fun x hx hxk => by rw [hx hxk, d.F_of_mem hxk])
  filter_upwards [d.ae_mem, ae_all_iff.2 h] with x hx hk
  obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
  exact hk k hxk

open scoped Classical in
/-- On remplace `ξᵢ` par `ξ₀` sur les morceaux vides. -/
noncomputable def AffData.fix (d : AffData u) (ξ₀ : M32) : AffData u where
  n := d.n
  V := d.V
  ξ := fun i => if (d.V i).Nonempty then d.ξ i else ξ₀
  isOpen := d.isOpen
  subset := d.subset
  disj := d.disj
  frontier_null := d.frontier_null
  cover := d.cover
  cont := d.cont
  hasFDeriv := fun i y hy => by rw [if_pos ⟨y, hy⟩]; exact d.hasFDeriv i y hy
  grad_eq := fun i => by
    by_cases h : (d.V i).Nonempty
    · rw [if_pos h]; exact d.grad_eq i
    · rw [not_nonempty_iff_eq_empty.1 h, Measure.restrict_empty]; simp

end Fpw

lemma wedge_incl12_ne : wedge (incl12 : M32) ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [wedge, col, incl12, crossProduct] at this

/-! ### Proposition `det>0Prop2` -/

/-- **Cœur de la Proposition `det>0Prop2`** : pour `ψ ∈ Aff(Σ;ℝ³)`,
`limsup_{ε→0} 𝓘_ε(ψ) ≤ 𝓘(ψ)` (`limsupequality`). -/
theorem limsup_energyRed_le_I0_aff {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hdet0 : DetNe W) (hgrowth : GrowthDetNe p W)
    (hsym : SymmW W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {v : W1p 2 3 (ENNReal.ofReal p) S} (hv : v ∈ AffW (ENNReal.ofReal p) S) :
    limsup (fun ε => energyRed W ε v) (𝓝[>] 0) ≤ I0 W v := by
  have hp0 : 0 < p := by linarith
  by_cases hI : I0 W v = ⊤
  · rw [hI]; exact le_top
  obtain ⟨d0⟩ := hv
  have hI' : I0 W v = ∑ i, W0 W (d0.ξ i) * volume (d0.V i) := by
    rw [I0, d0.lintegral_eq_sum (fun F _ => W0 W F)]
    exact Finset.sum_congr rfl fun i _ => setLIntegral_const _ _
  have hwed : ∀ i, (d0.V i).Nonempty → wedge (d0.ξ i) ≠ 0 := fun i hne h0 => hI (by
    rw [hI']
    exact ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, by
      rw [(W0_eq_top_iff_ne hdet0 _).2 h0,
        ENNReal.top_mul ((d0.isOpen i).measure_pos volume hne).ne']⟩)
  set d := d0.fix incl12
  have hwd : ∀ i, wedge (d.ξ i) ≠ 0 := fun i => by
    by_cases hne : (d0.V i).Nonempty
    · simp only [d, AffData.fix, if_pos hne]; exact hwed i hne
    · simp only [d, AffData.fix, if_neg hne]; exact wedge_incl12_ne
  obtain ⟨σ, hσ, jψ, ζ₀, hζ₀⟩ := exists_sign_index d.ξ hwd
  have hrep := I0_eq_iInf_GamHat hp0.le hW hdet0 hgrowth hsym hSb d hσ hζ₀
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hlt : I0 W v < I0 W v + η := ENNReal.lt_add_right hI (by exact_mod_cast hη.ne')
  have hlt' := hrep.symm.trans_lt hlt
  obtain ⟨j, hj'⟩ := iInf_lt_iff.1 hlt'
  obtain ⟨_, hj''⟩ := iInf_lt_iff.1 hj'
  obtain ⟨φ, hφ'⟩ := iInf_lt_iff.1 hj''
  obtain ⟨hφ, hφlt⟩ := iInf_lt_iff.1 hφ'
  set a : ℝ := 1 / ((j : ℝ) + 1)
  have ha : 0 < a := by positivity
  -- `(CoNdItioN(c1))` : `|det(ξₖ | φ)| ≥ 1/j` sur chaque `Vₖ`
  have hdetφ : ∀ k, ∀ x ∈ d.V k, a ≤ |det33 (aug (d.ξ k) (φ x))| := by
    intro k x hx
    by_contra hcon
    set O := d.V k ∩ {x | |det33 (aug (d.ξ k) (φ x))| < a}
    have hO : IsOpen O := (d.isOpen k).inter (isOpen_lt (continuous_abs.comp
      (continuous_det_aug.comp (continuous_const.prodMk hφ.1))) continuous_const)
    have hpos : 0 < volume O := hO.measure_pos volume ⟨x, hx, not_le.1 hcon⟩
    have h1 := ae_restrict_of_ae_restrict_of_subset ((d.subset k).trans subset_closure) hφ.2
    have h2 := (ae_restrict_iff' (d.isOpen k).measurableSet).1 h1
    rw [ae_iff] at h2
    refine hpos.ne' (measure_mono_null (fun y hy => ?_) h2)
    intro himp
    have hmem := himp hy.1
    rw [GamHat_of_mem d σ j hy.1] at hmem
    rcases hmem with h | h
    · exact not_le.2 hy.2 (abs_det_of_mem_Usg (Or.inl rfl) h)
    · exact not_le.2 hy.2 (abs_det_of_mem_Usg (Or.inr rfl) h)
  -- approximations régulières `φₘ → φ` uniformément sur `Σ̄`
  have hK : IsCompact (closure S) := hSb.isCompact_closure
  have happ := fun m : ℕ => exists_contDiff_hasCompactSupport_approx hK hφ.1
    (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  choose g hg hgc hgd using happ
  set Mw : ℝ := ∑ k, ‖wedge (d.ξ k)‖
  have hMw : ∀ k, ‖wedge (d.ξ k)‖ ≤ Mw := fun k =>
    Finset.single_le_sum (fun i _ => norm_nonneg (wedge (d.ξ i))) (Finset.mem_univ k)
  have hev1 : ∀ᶠ m : ℕ in atTop, 3 * Mw * (1 / ((m : ℝ) + 1)) ≤ a / 2 := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 * Mw))
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (half_pos ha))
  have hdetg : ∀ᶠ m : ℕ in atTop, ∀ k, ∀ x ∈ d.V k, a / 2 ≤ |det33 (aug (d.ξ k) (g m x))| := by
    filter_upwards [hev1] with m hm k x hx
    have hxK : x ∈ closure S := subset_closure (d.subset k hx)
    have hdiff : |det33 (aug (d.ξ k) (g m x)) - det33 (aug (d.ξ k) (φ x))| ≤ a / 2 := by
      rw [det33_aug, det33_aug, ← dotProduct_sub]
      refine (abs_dotProduct_le _ _).trans ?_
      calc 3 * (‖wedge (d.ξ k)‖ * ‖g m x - φ x‖) ≤ 3 * (Mw * (1 / ((m : ℝ) + 1))) := by
            gcongr
            · exact hMw k
            · rw [← dist_eq_norm]; exact (hgd m x hxK).le
        _ ≤ a / 2 := by linarith
    have := hdetφ k x hx
    have := abs_sub_abs_le_abs_sub (det33 (aug (d.ξ k) (φ x))) (det33 (aug (d.ξ k) (g m x)))
    rw [abs_sub_comm] at hdiff
    linarith
  -- (CoNdItioN(c2)) : `∫ W(∇ψ | φₘ) → ∫ W(∇ψ | φ)`
  obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn hφ.1.continuousOn
  obtain ⟨c, hc, hcW⟩ := hgrowth (a / 2) (half_pos ha)
  have hconv : Tendsto (fun m => ∫⁻ x in S, W (aug (v.grad x) (g m x))) atTop
      (𝓝 (∫⁻ x in S, W (aug (v.grad x) (φ x)))) := by
    have e1 : (fun m => ∫⁻ x in S, W (aug (v.grad x) (g m x))) =
        fun m => ∑ k, ∫⁻ x in d.V k, W (aug (d.ξ k) (g m x)) :=
      funext fun m => d.lintegral_eq_sum (fun F x => W (aug F (g m x)))
    rw [e1, d.lintegral_eq_sum (fun F x => W (aug F (φ x)))]
    refine tendsto_finsetSum _ fun k _ => ?_
    set B : ℝ≥0∞ := ENNReal.ofReal (c * (1 + (‖d.ξ k‖ + (|Mφ| + 1)) ^ p))
    have hBfin : ∫⁻ _ in d.V k, B ≠ ⊤ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (d.volume_lt_top hSb k).ne
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun m => (hW.comp (continuous_aug.comp
        (continuous_const.prodMk (hg m).continuous))).measurable) ?_ hBfin ?_
    · filter_upwards [hdetg] with m hm
      filter_upwards [ae_restrict_mem (d.isOpen k).measurableSet] with x hx
      have hxK : x ∈ closure S := subset_closure (d.subset k hx)
      refine (hcW _ (hm k x hx)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc.le
      refine Real.rpow_le_rpow (norm_nonneg _) ((norm_aug_le _ _).trans ?_) hp0.le
      gcongr
      calc ‖g m x‖ ≤ ‖φ x‖ + ‖g m x - φ x‖ := norm_le_norm_add_norm_sub' _ _
        _ ≤ |Mφ| + 1 := by
            gcongr
            · exact (hMφ x hxK).trans (le_abs_self _)
            · rw [← dist_eq_norm]
              exact (hgd m x hxK).le.trans (by
                rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    · filter_upwards [ae_restrict_mem (d.isOpen k).measurableSet] with x hx
      have hxK : x ∈ closure S := subset_closure (d.subset k hx)
      have hgx : Tendsto (fun m => g m x) atTop (𝓝 (φ x)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hgd m x hxK).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact ((hW.comp (continuous_aug.comp (continuous_const.prodMk continuous_id))).tendsto
        (φ x)).comp hgx
  -- borne de recouvrement pour `m` grand
  have hrec : ∀ᶠ m : ℕ in atTop, limsup (fun ε => energyRed W ε v) (𝓝[>] 0) ≤
      ∫⁻ x in S, W (aug (v.grad x) (g m x)) := by
    filter_upwards [hdetg] with m hm
    have hdetF : ∀ᵐ x ∂(volume.restrict S), a / 2 ≤ |det33 (aug (d.F x) (g m x))| := by
      filter_upwards [d.ae_mem] with x hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      rw [d.F_of_mem hk]; exact hm k x hk
    refine (limsup_energyRed_le_of_ne hp hW hgrowth hSo hSb v d.measurable_F d.ae_grad_eq_F
      d.norm_F_le ((hg m).of_le (by simp)) (hgc m) (half_pos ha) hdetF).trans (le_of_eq ?_)
    refine lintegral_congr_ae ?_
    filter_upwards [d.ae_grad_eq_F] with x hx
    rw [hx]
  exact (ge_of_tendsto hconv hrec).trans hφlt.le

/-- **Proposition `det>0Prop2`** : si `W` est continue et vérifie `Cst1prime`,
`Hyp1Example:m=N` et `AdditionalCond`, alors `Γ-limsup_{ε→0} 𝓘_ε ≤ Ī_aff`. -/
theorem gammaLimsup_le_IAff {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hdet0 : DetNe W) (hgrowth : GrowthDetNe p W)
    (hsym : SymmW W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) :
    GammaLimsup (fun ε => energyRed (P := ENNReal.ofReal p) (S := S) W ε) u ≤ IAff W u := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hlim => ?_
  refine (GammaLimsup_le_liminf _ hlim).trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  exact (GammaLimsup_le (F := fun ε => energyRed (P := ENNReal.ofReal p) (S := S) W ε)
    (tendsto_const_nhds (x := s n))).trans
    (limsup_energyRed_le_I0_aff hp hW hdet0 hgrowth hsym hSo hSb (hs n))

/-- **Proposition `det>0Prop4`(a)** : si `W` est continue, coercive, vérifie `Cst1prime`,
`Hyp1Example:m=N`, `AdditionalCond` et si `Ī = Ī_aff`, alors `Γ-lim_{ε→0} 𝓘_ε = Ī`. -/
theorem gammaConverges_Ibar_ne {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : IsCoercive3 p W) (hdet0 : DetNe W)
    (hgrowth : GrowthDetNe p W) (hsym : SymmW W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (haff : ∀ u : W1p 2 3 (ENNReal.ofReal p) S, Ibar W u = IAff W u) :
    GammaConverges (fun ε => energyRed (P := ENNReal.ofReal p) (S := S) W ε) (Ibar W) :=
  fun u => ⟨Ibar_le_GammaLiminf hp hW hcoer hSo hSb u,
    (gammaLimsup_le_IAff hp hW hdet0 hgrowth hsym hSo hSb u).trans_eq (haff u).symm⟩

/-- **Théorème `ThMemb1`** (Théorème 3.1) : si `W` est continue, coercive, vérifie `Cst1prime`,
`Hyp1Example:m=N` et `AdditionalCond`, alors `I_mem = Γ(π)-lim_{ε→0} I_ε` avec
`W_mem = 𝒵W₀`. Les entrées encore attendues sont Th. 2.1 et Th. 4.3; la croissance de
`𝒵W₀` du Th. `ThExample:m=N+1` est fournie par le cas membrane du chapitre 2. -/
theorem theorem31 {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hTh43 : CitedTh43 (ENNReal.ofReal p)) (hTh21 : CitedGeneralThRelax 2 3 p)
    {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive3 p W) (hdet0 : DetNe W) (hgrowth : GrowthDetNe p W) (hsym : SymmW W)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (hGood : BenBelgacemBennequin.GoodDomain S) :
    Theorem32Statement (ENNReal.ofReal p) S W := by
  intro u
  rw [memEnergy_eq_Ibar hp hTh21 hW hcoer hgrowth.growthDetPos hSo hSb hSL
    (growthP_ZW_W0_of_growthDetNe hp hgrowth) hGood]
  exact gammaConverges_Ibar_ne hp.le hW hcoer hdet0 hgrowth hsym hSo hSb
    (Ibar_eq_IAff hp.le hTh43 hW hgrowth.growthDetPos hSo hSb hSL) u

end Sec3

end Det3D2D
