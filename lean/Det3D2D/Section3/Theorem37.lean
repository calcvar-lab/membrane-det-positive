/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Théorème `TheoEgalite(37)`** : `Ī = Ī_diff*`.

* `relaxOn A F` : relaxée séquentielle `u ↦ inf { liminf F(uₙ) : A ∋ uₙ → u }` ;
  `relaxOn_le_liminf` : elle est séquentiellement s.c.i. (argument diagonal) ;
* `RIAffLi_le_IR` : `Ī^𝓡_{Aff_li}(ψ) ≤ ∫ 𝓡W₀(∇ψ)` (Théorème 4.3, admis, et Lemme 3.13) ;
* `RIAffLi_le_RI` : inégalité (`GEBBeQuAliTY2`) ;
* `IAffLi_le_RIAffLi` : `Ī_{Aff_li} ≤ Ī^𝓡_{Aff_li}` (Lemme 3.12) ;
* `Ibar_eq_IdiffStar` : l'égalité (37).
-/
import Det3D2D.Section3.Lemma312

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-! ### Relaxée séquentielle -/

section Relax

variable {X : Type*} [PseudoEMetricSpace X]

/-- `relaxOn A F u = inf { liminf F(uₙ) : A ∋ uₙ → u }`. -/
noncomputable def relaxOn (A : Set X) (F : X → ℝ≥0∞) (u : X) : ℝ≥0∞ :=
  ⨅ (s : ℕ → X) (_ : ∀ n, s n ∈ A) (_ : Tendsto s atTop (𝓝 u)), liminf (fun n => F (s n)) atTop

lemma relaxOn_le {A : Set X} {F : X → ℝ≥0∞} {u : X} {s : ℕ → X} (hs : ∀ n, s n ∈ A)
    (hlim : Tendsto s atTop (𝓝 u)) : relaxOn A F u ≤ liminf (fun n => F (s n)) atTop :=
  iInf₂_le_of_le s hs (iInf_le_of_le hlim le_rfl)

lemma relaxOn_mono_set {A B : Set X} (hAB : A ⊆ B) (F : X → ℝ≥0∞) (u : X) :
    relaxOn B F u ≤ relaxOn A F u :=
  le_iInf fun _ => le_iInf fun hs => le_iInf fun hlim => relaxOn_le (fun n => hAB (hs n)) hlim

lemma relaxOn_mono_fun (A : Set X) {F G : X → ℝ≥0∞} (hFG : F ≤ G) (u : X) :
    relaxOn A F u ≤ relaxOn A G u :=
  le_iInf fun s => le_iInf fun hs => le_iInf fun hlim =>
    (relaxOn_le hs hlim).trans (liminf_le_liminf (Eventually.of_forall fun n => hFG _))

/-- **Semi-continuité inférieure séquentielle de la relaxée** (argument diagonal). -/
theorem relaxOn_le_liminf (A : Set X) (F : X → ℝ≥0∞) {u : ℕ → X} {v : X}
    (hu : Tendsto u atTop (𝓝 v)) :
    relaxOn A F v ≤ liminf (fun n => relaxOn A F (u n)) atTop := by
  set L := liminf (fun n => relaxOn A F (u n)) atTop
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hL => ?_
  have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  have hfreq : ∃ᶠ n in atTop, relaxOn A F (u n) < L + ε :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL.ne hε'.ne')
  obtain ⟨φ, hφ, hφL⟩ := extraction_of_frequently_atTop hfreq
  have hstep : ∀ k, ∃ t ∈ A, edist t (u (φ k)) < ((k : ℝ≥0∞) + 1)⁻¹ ∧ F t < L + ε := by
    intro k
    have h := hφL k
    simp only [relaxOn, iInf_lt_iff] at h
    obtain ⟨s, hs, hlim, hlt⟩ := h
    have h1 : ∀ᶠ m in atTop, edist (s m) (u (φ k)) < ((k : ℝ≥0∞) + 1)⁻¹ :=
      (tendsto_iff_edist_tendsto_0.1 hlim).eventually (gt_mem_nhds (ENNReal.inv_pos.2 (by simp)))
    have h2 : ∃ᶠ m in atTop, F (s m) < L + ε :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    obtain ⟨m, hm1, hm2⟩ := (h2.and_eventually h1).exists
    exact ⟨s m, hs m, hm2, hm1⟩
  choose t ht hdt hFt using hstep
  have hη0 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have htv : Tendsto t atTop (𝓝 v) := by
    rw [tendsto_iff_edist_tendsto_0]
    have huv := tendsto_iff_edist_tendsto_0.1 (hu.comp hφ.tendsto_atTop)
    have hsum : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹ + edist (u (φ k)) v) atTop (𝓝 0) := by
      simpa using hη0.add huv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun k => zero_le)
      fun k => ?_
    calc edist (t k) v ≤ edist (t k) (u (φ k)) + edist (u (φ k)) v := edist_triangle _ _ _
      _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ + edist (u (φ k)) v := by gcongr; exact (hdt k).le
  refine (relaxOn_le ht htv).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hFt k).le)

/-- Si `relaxOn A F ≤ G` sur `B`, alors `relaxOn A F ≤ relaxOn B G`. -/
lemma relaxOn_le_relaxOn {A B : Set X} {F G : X → ℝ≥0∞} (h : ∀ u ∈ B, relaxOn A F u ≤ G u)
    (v : X) : relaxOn A F v ≤ relaxOn B G v :=
  le_iInf fun s => le_iInf fun hs => le_iInf fun hlim =>
    (relaxOn_le_liminf A F hlim).trans (liminf_le_liminf (Eventually.of_forall fun n => h _ (hs n)))

end Relax

/-! ### Les fonctionnelles -/

variable {P : ℝ≥0∞} [Fact (1 ≤ P)] {S : Set (Sp 2)}

/-- `∫_Σ 𝓡W₀(∇ψ)`. -/
noncomputable def IR (W : M33 → ℝ≥0∞) (u : W1p 2 3 P S) : ℝ≥0∞ :=
  ∫⁻ x in S, Renv (W0 W) (u.grad x)

/-- `Ī = inf { liminf 𝓘(ψₙ) : W^{1,p} ∋ ψₙ → ψ }`. -/
noncomputable def Ibar (W : M33 → ℝ≥0∞) : W1p 2 3 P S → ℝ≥0∞ := relaxOn univ (I0 W)

/-- `Ī^𝓡 = inf { liminf ∫ 𝓡W₀(∇ψₙ) : W^{1,p} ∋ ψₙ → ψ }`. -/
noncomputable def RI (W : M33 → ℝ≥0∞) : W1p 2 3 P S → ℝ≥0∞ := relaxOn univ (IR W)

/-- `Ī^𝓡_{Aff_li} = inf { liminf ∫ 𝓡W₀(∇ψₙ) : Aff^reg_li ∋ ψₙ → ψ }`. -/
noncomputable def RIAffLi (W : M33 → ℝ≥0∞) : W1p 2 3 P S → ℝ≥0∞ :=
  relaxOn (AffLiReg P S) (IR W)

lemma IAffLi_eq_relaxOn (W : M33 → ℝ≥0∞) (u : W1p 2 3 P S) :
    IAffLi W u = relaxOn (AffLiReg P S) (I0 W) u := rfl

lemma IdiffStar_eq_relaxOn (W : M33 → ℝ≥0∞) (u : W1p 2 3 P S) :
    IdiffStar W u = relaxOn (Cstar P S) (I0 W) u := rfl

/-! ### `Ī^𝓡_{Aff_li}(ψ) ≤ ∫ 𝓡W₀(∇ψ)` -/

/-- Par le Théorème 4.3 (admis), le Lemme 3.13 et la convergence dominée généralisée. -/
theorem RIAffLi_le_IR {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hTh43 : CitedTh43 (ENNReal.ofReal p)) {W : M33 → ℝ≥0∞} (hgrowth : GrowthDetPos p W)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) : RIAffLi W u ≤ IR W u := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hP1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hPtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hP0 : ENNReal.ofReal p ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  obtain ⟨s, hs, hconv⟩ := hTh43.apply_ofReal hp hSo hSb hSL u
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hP0
    (fun n => (s n).memLp_grad.1) u.memLp_grad.1 hconv.2).exists_seq_tendsto_ae
  obtain ⟨⟨c, hc, hcR⟩, hRc⟩ := Renv_W0_growth_continuous hp0 hgrowth
  set f : ℕ → Sp 2 → ℝ≥0∞ := fun k x => Renv (W0 W) ((s (ns k)).grad x)
  set g : ℕ → Sp 2 → ℝ≥0∞ := fun k x => ENNReal.ofReal c * (1 + ‖(s (ns k)).grad x‖ₑ ^ p)
  set G : Sp 2 → ℝ≥0∞ := fun x => ENNReal.ofReal c * (1 + ‖u.grad x‖ₑ ^ p)
  have hgm : ∀ k, AEMeasurable (g k) (volume.restrict S) := fun k =>
    ((((s (ns k)).memLp_grad.1.enorm.pow_const p).const_add 1).const_mul _)
  have hGm : AEMeasurable G (volume.restrict S) :=
    (((u.memLp_grad.1.enorm.pow_const p).const_add 1).const_mul _)
  have hint : ∀ (h : Sp 2 → Mat 3 2), AEMeasurable (fun x => ‖h x‖ₑ ^ p) (volume.restrict S) →
      ∫⁻ x in S, ENNReal.ofReal c * (1 + ‖h x‖ₑ ^ p) =
        ENNReal.ofReal c * (volume S + ∫⁻ x in S, ‖h x‖ₑ ^ p) := fun h hh => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
    simp
  have hlp := (tendsto_lintegral_enorm_rpow hP1 hPtop (fun n => (s n).memLp_grad.1)
    u.memLp_grad hconv.2).comp hns.tendsto_atTop
  simp only [hPr, Function.comp_def] at hlp
  have hufin : ∫⁻ x in S, ‖u.grad x‖ₑ ^ p ≠ ∞ := by
    have h1 := lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := u.grad) (μ := volume.restrict S) hp0
    have h2 : eLpNorm' u.grad p (volume.restrict S) =
        eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict S) := by
      rw [eLpNorm_eq_eLpNorm' hP0 hPtop, hPr]
    rw [h1, h2]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le u.memLp_grad.2.ne
  have hlim : limsup (fun k => IR W (s (ns k))) atTop ≤ IR W u := by
    refine limsup_lintegral_le_of_le_of_tendsto (f := f) (g := g) (G := G)
      (fun k => (hRc.measurable.comp_aemeasurable (s (ns k)).memLp_grad.1.aemeasurable))
      hgm (hRc.measurable.comp_aemeasurable u.memLp_grad.1.aemeasurable) hGm
      (fun k => ?_) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      simp only [f, g]
      rw [← ofReal_growth_eq hc.le hp0.le]
      exact hcR _
    · filter_upwards [hae] with x hx
      exact (hRc.tendsto _).comp hx
    · filter_upwards [hae] with x hx
      have : Tendsto (fun k => ‖(s (ns k)).grad x‖ₑ ^ p) atTop (𝓝 (‖u.grad x‖ₑ ^ p)) :=
        ((ENNReal.continuous_rpow_const.tendsto _).comp
          ((continuous_enorm.tendsto _).comp hx))
      exact ENNReal.Tendsto.const_mul (tendsto_const_nhds.add this) (Or.inr ENNReal.ofReal_ne_top)
    · simp only [g, G]
      rw [hint _ (u.memLp_grad.1.enorm.pow_const p)]
      simp_rw [hint _ ((s _).memLp_grad.1.enorm.pow_const p)]
      exact ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hlp) (Or.inr ENNReal.ofReal_ne_top)
    · simp only [G]
      rw [hint _ (u.memLp_grad.1.enorm.pow_const p)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hSb.measure_lt_top.ne, hufin⟩)
  have hd : Tendsto (fun k => s (ns k)) atTop (𝓝 u) := hconv.tendsto.comp hns.tendsto_atTop
  calc RIAffLi W u ≤ liminf (fun k => IR W (s (ns k))) atTop := relaxOn_le (fun k => hs _) hd
    _ ≤ limsup (fun k => IR W (s (ns k))) atTop := liminf_le_limsup
    _ ≤ IR W u := hlim

/-- **Inégalité (`GEBBeQuAliTY2`)** : `Ī^𝓡_{Aff_li} ≤ Ī^𝓡`. -/
theorem RIAffLi_le_RI {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hTh43 : CitedTh43 (ENNReal.ofReal p)) {W : M33 → ℝ≥0∞} (hgrowth : GrowthDetPos p W)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) : RIAffLi W u ≤ RI W u :=
  relaxOn_le_relaxOn (fun v _ => RIAffLi_le_IR hp hTh43 hgrowth hSo hSb hSL v) u

/-- `Ī_{Aff_li} ≤ Ī^𝓡_{Aff_li}` (Lemme 3.12). -/
theorem IAffLi_le_RIAffLi {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hgrowth : GrowthDetPos p W) (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (u : W1p 2 3 P S) : IAffLi W u ≤ RIAffLi W u :=
  relaxOn_le_relaxOn (fun _ hv => IAffLi_le_Renv hp0 hW hgrowth hSo hSb hv) u

/-- **Théorème `TheoEgalite(37)`** : `Ī = Ī_diff*`, sous Ben Belgacem–Bennequin (Th. 4.4) et
le Théorème 4.3, admis. -/
theorem Ibar_eq_IdiffStar {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hBBB : CitedBenBelgacemBennequin (ENNReal.ofReal p))
    (hTh43 : CitedTh43 (ENNReal.ofReal p)) {W : M33 → ℝ≥0∞} (hW : Continuous W)
    (hcoer : IsCoercive3 p W) (hgrowth : GrowthDetPos p W) (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (hSL : HasLipschitzBoundary S)
    (u : W1p 2 3 (ENNReal.ofReal p) S) : Ibar W u = IdiffStar W u := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  refine le_antisymm ?_ ?_
  · rw [Ibar, IdiffStar_eq_relaxOn]
    exact relaxOn_mono_set (subset_univ _) _ _
  · calc IdiffStar W u ≤ IAffLi W u := IdiffStar_le_IAffLi hp hBBB hW hcoer hgrowth hSo hSb u
      _ ≤ RIAffLi W u := IAffLi_le_RIAffLi hp0 hW hgrowth hSo hSb u
      _ ≤ RI W u := RIAffLi_le_RI hp hTh43 hgrowth hSo hSb hSL u
      _ ≤ Ibar W u := relaxOn_mono_fun _ (fun v => lintegral_mono fun x => Renv_le _ _) u

end Sec3

end Det3D2D
