/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.3.3 — Preuve de l'égalité (37) `Ī = Ī_diff*`, première inégalité (`GEBBeQuAliTY1`) :
`Ī_diff* ≤ Ī_{Aff^reg_li}`, à partir du théorème de Ben Belgacem–Bennequin (admis).

Outils analytiques :
* `limsup_lintegral_le_of_le_of_tendsto` : convergence dominée généralisée (borne supérieure),
  qui remplace le théorème de Vitali de l'article ;
* `tendsto_lintegral_enorm_rpow` : convergence des `∫ |gₙ|ᵖ` quand `gₙ → g` dans `Lᵖ`.
-/
import Det3D2D.Section3.Approximation

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Convergence dominée généralisée -/

/-- Lemme numérique : si `aₙ = cₙ + bₙ`, `aₙ → C + B < ∞` et `B ≤ liminf bₙ`, alors
`limsup cₙ ≤ C`. -/
lemma limsup_le_of_add {a b c : ℕ → ℝ≥0∞} {B C : ℝ≥0∞} (habc : ∀ n, a n = c n + b n)
    (ha : Tendsto a atTop (𝓝 (C + B))) (hfin : C + B ≠ ∞) (hb : B ≤ liminf b atTop) :
    limsup c atTop ≤ C := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  have h1 : ∀ᶠ n in atTop, a n ≤ C + B + (ε : ℝ≥0∞) / 2 :=
    ha.eventually (ge_mem_nhds (ENNReal.lt_add_right hfin hε2.ne'))
  have h2 : ∀ᶠ n in atTop, B ≤ b n + (ε : ℝ≥0∞) / 2 := by
    by_cases hB : B = 0
    · exact Eventually.of_forall fun n => by rw [hB]; exact zero_le
    · have hBfin : B ≠ ∞ := ne_top_of_le_ne_top hfin le_add_self
      have hlt : B - (ε : ℝ≥0∞) / 2 < liminf b atTop :=
        lt_of_lt_of_le (ENNReal.sub_lt_self hBfin hB hε2.ne') hb
      filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
      exact tsub_le_iff_right.1 hn.le
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2] with n hn1 hn2
  have hbfin : b n ≠ ∞ := by
    refine ne_top_of_le_ne_top (ne_top_of_le_ne_top ?_ hn1) (le_add_self.trans (habc n).ge)
    exact ENNReal.add_ne_top.2 ⟨hfin, (ENNReal.div_lt_top ENNReal.coe_ne_top two_ne_zero).ne⟩
  have : c n + b n ≤ (C + ε) + b n := by
    rw [← habc n]
    calc a n ≤ C + B + (ε : ℝ≥0∞) / 2 := hn1
      _ ≤ C + (b n + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 := by gcongr
      _ = (C + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2)) + b n := by ring
      _ = (C + ε) + b n := by rw [ENNReal.add_halves]
  exact (ENNReal.add_le_add_iff_right hbfin).1 this

/-- **Convergence dominée généralisée** (borne supérieure) : si `fₙ ≤ gₙ`, `fₙ → f` et
`gₙ → g` p.p., et `∫ gₙ → ∫ g < ∞`, alors `limsup ∫ fₙ ≤ ∫ f`. -/
theorem limsup_lintegral_le_of_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ≥0∞} {F G : α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hg : ∀ n, AEMeasurable (g n) μ) (hF : AEMeasurable F μ) (hG : AEMeasurable G μ)
    (hfg : ∀ n, f n ≤ᵐ[μ] g n) (hfl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hgl : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    (hint : Tendsto (fun n => ∫⁻ x, g n x ∂μ) atTop (𝓝 (∫⁻ x, G x ∂μ)))
    (hGfin : ∫⁻ x, G x ∂μ ≠ ∞) :
    limsup (fun n => ∫⁻ x, f n x ∂μ) atTop ≤ ∫⁻ x, F x ∂μ := by
  have hFG : F ≤ᵐ[μ] G := by
    filter_upwards [hfl, hgl, ae_all_iff.2 hfg] with x h1 h2 h3
    exact le_of_tendsto_of_tendsto' h1 h2 h3
  have hsplit : ∀ n, ∫⁻ x, g n x ∂μ = ∫⁻ x, f n x ∂μ + ∫⁻ x, (g n x - f n x) ∂μ := by
    intro n
    rw [← lintegral_add_left' (hf n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hfg n] with x hx
    exact (add_tsub_cancel_of_le hx).symm
  have hsplitG : ∫⁻ x, G x ∂μ = ∫⁻ x, F x ∂μ + ∫⁻ x, (G x - F x) ∂μ := by
    rw [← lintegral_add_left' hF]
    refine lintegral_congr_ae ?_
    filter_upwards [hFG] with x hx
    exact (add_tsub_cancel_of_le hx).symm
  have hfatou : ∫⁻ x, (G x - F x) ∂μ ≤ liminf (fun n => ∫⁻ x, (g n x - f n x) ∂μ) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le' fun n =>
      (hg n).sub (hf n))
    filter_upwards [hfl, hgl, ae_lt_top' hG hGfin] with x h1 h2 h3
    exact ((ENNReal.Tendsto.sub h2 h1 (Or.inl h3.ne)).liminf_eq).symm
  rw [hsplitG] at hint hGfin
  exact limsup_le_of_add hsplit hint hGfin hfatou

/-- Si `gₙ → g` dans `Lᵖ` (`1 ≤ p < ∞`), alors `∫ |gₙ|ᵖ → ∫ |g|ᵖ`. -/
theorem tendsto_lintegral_enorm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {P : ℝ≥0∞} (hP1 : 1 ≤ P) (hPtop : P ≠ ∞) {g : ℕ → α → E} {G : α → E}
    (hg : ∀ n, AEStronglyMeasurable (g n) μ) (hG : MemLp G P μ)
    (h : Tendsto (fun n => eLpNorm (g n - G) P μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ‖g n x‖ₑ ^ P.toReal ∂μ) atTop (𝓝 (∫⁻ x, ‖G x‖ₑ ^ P.toReal ∂μ)) := by
  have hP0 : P ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  have hq : 0 < P.toReal := ENNReal.toReal_pos hP0 hPtop
  have hn : Tendsto (fun n => eLpNorm (g n) P μ) atTop (𝓝 (eLpNorm G P μ)) := by
    have hup : ∀ n, eLpNorm (g n) P μ ≤ eLpNorm G P μ + eLpNorm (g n - G) P μ := fun n => by
      have := eLpNorm_add_le hG.1 ((hg n).sub hG.1) hP1
      simpa using this
    have hlow : ∀ n, eLpNorm G P μ - eLpNorm (g n - G) P μ ≤ eLpNorm (g n) P μ := fun n => by
      refine tsub_le_iff_right.2 ?_
      have := eLpNorm_add_le (hg n) (hG.1.sub (hg n)) hP1
      rw [eLpNorm_sub_comm] at this
      simpa [add_comm] using this
    have hfin : eLpNorm G P μ ≠ ∞ := hG.2.ne
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlow hup
    · simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl hfin)
    · simpa using (tendsto_const_nhds (x := eLpNorm G P μ)).add h
  have hc := ((ENNReal.continuous_rpow_const (y := P.toReal)).tendsto _).comp hn
  simp only [Function.comp_def] at hc
  simp_rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hq, ← eLpNorm_eq_eLpNorm' hP0 hPtop]
  exact hc

/-! ### `Ī_{Aff^reg_li}` et l'inégalité `Ī_diff* ≤ Ī_{Aff^reg_li}` -/

variable {S : Set (Sp 2)}

/-- `Ī_{Aff^reg_li}(ψ) = inf { liminf 𝓘(ψ_n) : Aff^reg_li ∋ ψ_n → ψ }`. -/
noncomputable def IAffLi {P : ℝ≥0∞} [Fact (1 ≤ P)] (W : M33 → ℝ≥0∞) (u : W1p 2 3 P S) :
    ℝ≥0∞ :=
  ⨅ (s : ℕ → W1p 2 3 P S) (_ : ∀ n, s n ∈ AffLiReg P S) (_ : Tendsto s atTop (𝓝 u)),
    liminf (fun n => I0 W (s n)) atTop

/-- `ofReal (c (1 + ‖ξ‖ᵖ)) = ofReal c · (1 + ‖ξ‖ₑᵖ)`. -/
lemma ofReal_growth_eq {E : Type*} [NormedAddCommGroup E] {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (ξ : E) : ENNReal.ofReal (c * (1 + ‖ξ‖ ^ p)) = ENNReal.ofReal c * (1 + ‖ξ‖ₑ ^ p) := by
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

/-- Approximation d'un élément de `Aff^reg_li` par un élément de `C¹_*` proche et d'énergie
`𝓘` presque inférieure (Ben Belgacem–Bennequin et convergence dominée généralisée). -/
theorem exists_Cstar_near_of_AffLi {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hBBB : CitedBenBelgacemBennequin (ENNReal.ofReal p)) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive3 p W) (hgrowth : GrowthDetPos p W) (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) {v : W1p 2 3 (ENNReal.ofReal p) S}
    (hv : v ∈ AffLiReg (ENNReal.ofReal p) S) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ t ∈ Cstar (ENNReal.ofReal p) S, edist t v < η ∧ I0 W t ≤ I0 W v + η := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hP1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hPtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hP0 : ENNReal.ofReal p ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
  obtain ⟨s, ψs, δ, hδ, hs, hconv⟩ := hBBB.apply_ofReal hp hSo hSb v hv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hP0
    (fun n => (s n).memLp_grad.1) v.memLp_grad.1 hconv.2).exists_seq_tendsto_ae
  obtain ⟨c, hc, hcW⟩ := W0_growth hp0 hgrowth δ hδ
  have hW0 : Continuous (W0 W) := continuous_W0 hp0 hW hcoer
  set f : ℕ → Sp 2 → ℝ≥0∞ := fun k x => W0 W ((s (ns k)).grad x)
  set g : ℕ → Sp 2 → ℝ≥0∞ := fun k x => ENNReal.ofReal c * (1 + ‖(s (ns k)).grad x‖ₑ ^ p)
  set G : Sp 2 → ℝ≥0∞ := fun x => ENNReal.ofReal c * (1 + ‖v.grad x‖ₑ ^ p)
  have hgm : ∀ k, AEMeasurable (g k) (volume.restrict S) := fun k =>
    ((((s (ns k)).memLp_grad.1.enorm.pow_const p).const_add 1).const_mul _)
  have hGm : AEMeasurable G (volume.restrict S) :=
    (((v.memLp_grad.1.enorm.pow_const p).const_add 1).const_mul _)
  have hint : ∀ (h : Sp 2 → Mat 3 2), AEMeasurable (fun x => ‖h x‖ₑ ^ p) (volume.restrict S) →
      ∫⁻ x in S, ENNReal.ofReal c * (1 + ‖h x‖ₑ ^ p) =
        ENNReal.ofReal c * (volume S + ∫⁻ x in S, ‖h x‖ₑ ^ p) := fun h hh => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
    simp
  have hlp := (tendsto_lintegral_enorm_rpow hP1 hPtop (fun n => (s n).memLp_grad.1)
    v.memLp_grad hconv.2).comp hns.tendsto_atTop
  simp only [hPr, Function.comp_def] at hlp
  have hvfin : ∫⁻ x in S, ‖v.grad x‖ₑ ^ p ≠ ∞ := by
    have h1 := lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := v.grad) (μ := volume.restrict S) hp0
    have h2 : eLpNorm' v.grad p (volume.restrict S) =
        eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict S) := by
      rw [eLpNorm_eq_eLpNorm' hP0 hPtop, hPr]
    rw [h1, h2]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le v.memLp_grad.2.ne
  have hlim : limsup (fun k => I0 W (s (ns k))) atTop ≤ I0 W v := by
    refine limsup_lintegral_le_of_le_of_tendsto (f := f) (g := g) (G := G)
      (fun k => (hW0.measurable.comp_aemeasurable (s (ns k)).memLp_grad.1.aemeasurable))
      hgm (hW0.measurable.comp_aemeasurable v.memLp_grad.1.aemeasurable) hGm
      (fun k => ?_) ?_ ?_ ?_ ?_
    · refine ae_restrict_of_forall_mem hSo.measurableSet fun x hx => ?_
      obtain ⟨-, -, -, hgr, hwd⟩ := hs (ns k)
      simp only [f, g, hgr]
      rw [← ofReal_growth_eq hc.le hp0.le]
      exact hcW _ (hwd x (subset_closure hx))
    · filter_upwards [hae] with x hx
      exact (hW0.tendsto _).comp hx
    · filter_upwards [hae] with x hx
      have : Tendsto (fun k => ‖(s (ns k)).grad x‖ₑ ^ p) atTop (𝓝 (‖v.grad x‖ₑ ^ p)) :=
        ((ENNReal.continuous_rpow_const.tendsto _).comp
          ((continuous_enorm.tendsto _).comp hx))
      exact ENNReal.Tendsto.const_mul (tendsto_const_nhds.add this) (Or.inr ENNReal.ofReal_ne_top)
    · simp only [g, G]
      rw [hint _ (v.memLp_grad.1.enorm.pow_const p)]
      simp_rw [hint _ ((s _).memLp_grad.1.enorm.pow_const p)]
      exact ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hlp) (Or.inr ENNReal.ofReal_ne_top)
    · simp only [G]
      rw [hint _ (v.memLp_grad.1.enorm.pow_const p)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hSb.measure_lt_top.ne, hvfin⟩)
  have hd : Tendsto (fun k => s (ns k)) atTop (𝓝 v) := hconv.tendsto.comp hns.tendsto_atTop
  have hev1 : ∀ᶠ k in atTop, edist (s (ns k)) v < η :=
    (tendsto_iff_edist_tendsto_0.1 hd).eventually (gt_mem_nhds hη)
  have hev2 : ∀ᶠ k in atTop, I0 W (s (ns k)) ≤ I0 W v + η := by
    by_cases htop : I0 W v = ⊤
    · exact Eventually.of_forall fun k => by rw [htop, top_add]; exact le_top
    · exact (eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim
        (ENNReal.lt_add_right htop hη.ne'))).mono fun k hk => hk.le
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  exact ⟨s (ns k), CitedBenBelgacemBennequin.mem_Cstar hδ hs (ns k), hk1, hk2⟩

/-- **Inégalité (`GEBBeQuAliTY1`)** : `Ī_diff* ≤ Ī_{Aff^reg_li}` (avec Ben Belgacem–Bennequin). -/
theorem IdiffStar_le_IAffLi {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hBBB : CitedBenBelgacemBennequin (ENNReal.ofReal p)) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive3 p W) (hgrowth : GrowthDetPos p W) (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (u : W1p 2 3 (ENNReal.ofReal p) S) :
    IdiffStar W u ≤ IAffLi W u := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hlim => ?_
  have hηpos : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    ENNReal.inv_pos.2 (by simp)
  choose t ht hd hI using fun n =>
    exists_Cstar_near_of_AffLi hp hBBB hW hcoer hgrowth hSo hSb (hs n) (hηpos n)
  have hη0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have htl : Tendsto t atTop (𝓝 u) := by
    rw [tendsto_iff_edist_tendsto_0] at hlim ⊢
    have hsum : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹ + edist (s n) u) atTop (𝓝 0) := by
      simpa using hη0.add hlim
    have hle : ∀ n : ℕ, edist (t n) u ≤ ((n : ℝ≥0∞) + 1)⁻¹ + edist (s n) u := by
      intro n
      have h1 : edist (t n) u ≤ edist (t n) (s n) + edist (s n) u := edist_triangle _ _ _
      have h2 : edist (t n) (s n) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := (hd n).le
      calc edist (t n) u ≤ edist (t n) (s n) + edist (s n) u := h1
        _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ + edist (s n) u := by gcongr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
      hle
  refine (iInf₂_le_of_le t ht (iInf_le_of_le htl le_rfl)).trans ?_
  calc liminf (fun n => I0 W (t n)) atTop
      ≤ liminf (fun n : ℕ => I0 W (s n) + ((n : ℝ≥0∞) + 1)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall hI)
    _ = liminf (fun n => I0 W (s n)) atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero hη0 (fun n => I0 W (s n))

end Sec3

end Det3D2D
