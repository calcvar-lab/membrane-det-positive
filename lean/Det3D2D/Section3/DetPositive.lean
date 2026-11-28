/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

§3.3.1 — Contrainte déterminant positif : préliminaires.

Pour un champ continu `F : Σ̄ → 𝕄^{3×2}` de rang 2 partout (dans l'article `F = ∇ψ` avec
`ψ ∈ C¹_*(Σ̄; ℝ³)`), on pose `Λ^j(x) = {ζ | det(F(x) | ζ) ≥ 1/j}` (ici indexé par `j : ℕ` avec
le seuil `1/(j+1)`, ce qui correspond à `j + 1 ≥ 1` dans l'article).

* `Det>0Prop1`–`Det>0Prop1BIs` : `Λ^j` croissante, de réunion `{det > 0}`, s.c.i. à valeurs convexes fermées non
  vides ;
* Lemme « LemmeDeT>0 » : `inf_{φ ∈ C(Σ̄;Λ^j)} ∫ W(F | φ) = ∫ inf_{Λ^j(x)} W(F(x) | ·)` — conséquence
  directe du Théorème 5.8 ;
* Théorème « IntermediateTheorDet> » : `∫ W₀(F) = inf_j inf_{φ ∈ C(Σ̄;Λ^j)} ∫ W(F | φ)`.
-/
import Det3D2D.Section3.Basic

open Set Filter Topology Matrix MeasureTheory Homogenization
open scoped ENNReal

namespace Det3D2D

namespace Sec3

variable {X : Type*}

/-- `Λ^j(x) = {ζ ∈ ℝ³ | det(F(x) | ζ) ≥ 1/(j+1)}`. -/
def Lam (F : X → M32) (j : ℕ) (x : X) : Set V3 :=
  {ζ | 1 / ((j : ℝ) + 1) ≤ det33 (aug (F x) ζ)}

lemma mem_Lam {F : X → M32} {j : ℕ} {x : X} {ζ : V3} :
    ζ ∈ Lam F j x ↔ 1 / ((j : ℝ) + 1) ≤ wedge (F x) ⬝ᵥ ζ := by
  rw [Lam, mem_ofPred_eq, det33_aug]

lemma continuous_det_aug : Continuous fun q : M32 × V3 => det33 (aug q.1 q.2) := by
  have : (fun q : M32 × V3 => det33 (aug q.1 q.2)) = fun q => wedge q.1 ⬝ᵥ q.2 :=
    funext fun q => det33_aug _ _
  rw [this]; exact continuous_dot_wedge

lemma one_div_succ_pos (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity

/-- `Λ^j(x)` est non vide si `F(x)` est de rang 2. -/
lemma Lam_nonempty {F : X → M32} (hF : ∀ x, wedge (F x) ≠ 0) (j : ℕ) (x : X) :
    (Lam F j x).Nonempty := by
  set n := wedge (F x)
  have hdd : 0 < n ⬝ᵥ n := dotProduct_self_pos (hF x)
  refine ⟨((1 / ((j : ℝ) + 1)) / (n ⬝ᵥ n)) • n, mem_Lam.2 ?_⟩
  show 1 / ((j : ℝ) + 1) ≤ n ⬝ᵥ (((1 / ((j : ℝ) + 1)) / (n ⬝ᵥ n)) • n)
  rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hdd.ne']

lemma Lam_isClosed (F : X → M32) (j : ℕ) (x : X) : IsClosed (Lam F j x) :=
  isClosed_le continuous_const (continuous_det_aug.comp (continuous_const.prodMk continuous_id))

lemma Lam_convex (F : X → M32) (j : ℕ) (x : X) : Convex ℝ (Lam F j x) := by
  have : Lam F j x = {ζ | 1 / ((j : ℝ) + 1) ≤ wedge (F x) ⬝ᵥ ζ} := by
    ext ζ; exact mem_Lam
  rw [this]
  exact convex_halfSpace_ge ⟨fun a b => dotProduct_add _ a b, fun c a => dotProduct_smul c _ a⟩ _

/-- `Det>0Prop1` : `Λ^j ⊆ Λ^{j+1}`. -/
lemma Lam_mono (F : X → M32) (j : ℕ) (x : X) : Lam F j x ⊆ Lam F (j + 1) x := by
  intro ζ hζ
  have hζ' : 1 / ((j : ℝ) + 1) ≤ det33 (aug (F x) ζ) := hζ
  show 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤ det33 (aug (F x) ζ)
  refine le_trans ?_ hζ'
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `Det>0Prop1` : `⋃_j Λ^j(x) = {ζ | det(F(x) | ζ) > 0}`. -/
lemma iUnion_Lam (F : X → M32) (x : X) :
    (⋃ j, Lam F j x) = {ζ | 0 < det33 (aug (F x) ζ)} := by
  ext ζ
  simp only [mem_iUnion, Lam, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    exact (one_div_succ_pos j).trans_le hj
  · intro h
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt h
    exact ⟨j, hj.le⟩

/-- `Det>0Prop1BIs` : `Λ^j` est s.c.i. (preuve de l'article : si `ζ ∈ Λ^j(x) ∩ V`, alors
`(1 + η) ζ ∈ V` pour `η > 0` petit et `det(F(x) | (1+η)ζ) > 1/(j+1)`, inégalité stricte qui
persiste au voisinage de `x`). -/
lemma Lam_isLowerHemicontinuous [TopologicalSpace X] {F : X → M32} (hF : Continuous F)
    (j : ℕ) : IsLowerHemicontinuous (Lam F j) := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨ζ, hζΛ, hζV⟩
  set a : ℝ := 1 / ((j : ℝ) + 1)
  have ha : 0 < a := one_div_succ_pos j
  have hζΛ' : a ≤ det33 (aug (F x) ζ) := hζΛ
  -- Un `t > 1` avec `t • ζ ∈ V`.
  have hcont : Continuous fun t : ℝ => t • ζ := continuous_id.smul continuous_const
  have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), t • ζ ∈ V :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hζV)
  have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ), t • ζ ∈ V ∧ 1 < t :=
    (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, htV, ht⟩ := hev.exists
  have hstrict : a < det33 (aug (F x) (t • ζ)) := by
    have : det33 (aug (F x) (t • ζ)) = t * det33 (aug (F x) ζ) := by
      rw [det33_aug, det33_aug, dotProduct_smul, smul_eq_mul]
    rw [this]
    nlinarith
  have hopen : IsOpen {x' | a < det33 (aug (F x') (t • ζ))} :=
    isOpen_lt continuous_const (continuous_det_aug.comp (hF.prodMk continuous_const))
  filter_upwards [hopen.mem_nhds hstrict] with x' hx'
  exact ⟨t • ζ, le_of_lt hx', htV⟩

section Integral

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ} {W : M33 → ℝ≥0∞} {F : X → M32}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma Lam_isLscMultifunction (hF : Continuous F) (j : ℕ) : IsLscMultifunction (Lam F j) :=
  (isLscMultifunction_iff_isLowerHemicontinuous _).2 (Lam_isLowerHemicontinuous hF j)

omit [CompactSpace X] in
/-- `f(x, ζ) = W(F(x) | ζ)` est un intégrande de Carathéodory. -/
lemma isCaratheodory_W (hW : Continuous W) (hF : Continuous F) :
    IsCaratheodory fun x ζ => W (aug (F x) ζ) where
  measurable _ := (hW.comp (continuous_aug.comp (hF.prodMk continuous_const))).measurable
  continuous _ := hW.comp (continuous_aug.comp (continuous_const.prodMk continuous_id))

omit [BorelSpace X] in
/-- Hypothèse `ContInterHyp3` du Théorème 5.8 pour `f = W(F | ·)` et `Γ = Λ^j` : conséquence de `Hyp3Example:m=N` et
de la compacité de `Σ̄`. -/
lemma integrable_sup_segment (μ : Measure X) [IsFiniteMeasure μ] (hp : 0 ≤ p)
    (hgrowth : GrowthDetPos p W) (hF : Continuous F) (j : ℕ) :
    ∀ φ ∈ contSelAE μ (Lam F j), ∀ ψ ∈ contSelAE μ (Lam F j),
      ∫⁻ x, ⨆ α ∈ Icc (0 : ℝ) 1, W (aug (F x) (α • φ x + (1 - α) • ψ x)) ∂μ < ∞ := by
  intro φ hφ ψ hψ
  obtain ⟨c, hc, hcW⟩ := hgrowth _ (one_div_succ_pos j)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hF.norm.add (hφ.1.norm.add hψ.1.norm)).continuousOn)
  set K : ℝ≥0∞ := ENNReal.ofReal (c * (1 + |B| ^ p))
  have hbound : ∀ᵐ x ∂μ, (⨆ α ∈ Icc (0 : ℝ) 1, W (aug (F x) (α • φ x + (1 - α) • ψ x))) ≤ K := by
    filter_upwards [hφ.2, hψ.2] with x hx hy
    refine iSup₂_le fun α hα => ?_
    have hmem : α • φ x + (1 - α) • ψ x ∈ Lam F j x :=
      Lam_convex F j x hx hy hα.1 (sub_nonneg.2 hα.2) (by ring)
    refine (hcW _ hmem).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc.le
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp
    have hBx : ‖F x‖ + (‖φ x‖ + ‖ψ x‖) ≤ B := by
      have := hB x (mem_univ x)
      simp only [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hcomb : ‖α • φ x + (1 - α) • ψ x‖ ≤ ‖φ x‖ + ‖ψ x‖ := by
      calc ‖α • φ x + (1 - α) • ψ x‖ ≤ ‖α • φ x‖ + ‖(1 - α) • ψ x‖ := norm_add_le _ _
        _ = |α| * ‖φ x‖ + |1 - α| * ‖ψ x‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs]
        _ ≤ 1 * ‖φ x‖ + 1 * ‖ψ x‖ := by
            gcongr
            · rw [abs_of_nonneg hα.1]; exact hα.2
            · rw [abs_of_nonneg (sub_nonneg.2 hα.2)]; linarith [hα.1]
        _ = ‖φ x‖ + ‖ψ x‖ := by ring
    have hpair : ‖aug (F x) (α • φ x + (1 - α) • ψ x)‖ ≤ ‖F x‖ + (‖φ x‖ + ‖ψ x‖) :=
      (norm_aug_le _ _).trans (by linarith)
    exact hpair.trans (hBx.trans (le_abs_self B))
  calc ∫⁻ x, ⨆ α ∈ Icc (0 : ℝ) 1, W (aug (F x) (α • φ x + (1 - α) • ψ x)) ∂μ ≤ ∫⁻ _, K ∂μ :=
        lintegral_mono_ae hbound
    _ = K * μ univ := lintegral_const K
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

/-- **Lemme « LemmeDeT>0 »** (§3.3.1) : si `W` est continue et vérifie `Hyp3Example:m=N`, alors pour tout `j`,
`inf_{φ ∈ C(Σ̄;Λ^j)} ∫ W(F(x) | φ(x)) dx = ∫ inf_{ζ ∈ Λ^j(x)} W(F(x) | ζ) dx`.
C'est le Théorème 5.8 appliqué à `f(x, ζ) = W(F(x) | ζ)` et `Γ = Λ^j`. -/
theorem iInf_lintegral_Lam_eq (μ : Measure X) [IsFiniteMeasure μ] (hp : 0 ≤ p)
    (hW : Continuous W) (hgrowth : GrowthDetPos p W) (hF : Continuous F)
    (hrank : ∀ x, wedge (F x) ≠ 0) (j : ℕ) :
    ⨅ φ ∈ contSelAE μ (Lam F j), ∫⁻ x, W (aug (F x) (φ x)) ∂μ =
      ∫⁻ x, ⨅ ζ ∈ Lam F j x, W (aug (F x) ζ) ∂μ :=
  iInf_lintegral_contSelAE_eq μ (fun x ζ => W (aug (F x) ζ)) (isCaratheodory_W hW hF)
    (Lam_isLscMultifunction hF j) (Lam_nonempty hrank j) (Lam_isClosed F j) (Lam_convex F j)
    (integrable_sup_segment μ hp hgrowth hF j)

/-- **Théorème « IntermediateTheorDet> »** (§3.3.1, [oah-jpm08b, Theorem 3.4]) : représentation
« non intégrale » de `𝓘(ψ) = ∫ W₀(∇ψ)` pour `ψ ∈ C¹_*`. Si `W` est continue et vérifie `Cst1` et
`Hyp3Example:m=N`, alors
`∫ W₀(F(x)) dx = inf_j inf_{φ ∈ C(Σ̄;Λ^j)} ∫ W(F(x) | φ(x)) dx`. -/
theorem lintegral_W0_eq_iInf (μ : Measure X) [IsFiniteMeasure μ] (hp : 0 ≤ p)
    (hW : Continuous W) (hdet : DetPos W) (hgrowth : GrowthDetPos p W) (hF : Continuous F)
    (hrank : ∀ x, wedge (F x) ≠ 0) :
    ∫⁻ x, W0 W (F x) ∂μ = ⨅ j, ⨅ φ ∈ contSelAE μ (Lam F j), ∫⁻ x, W (aug (F x) (φ x)) ∂μ := by
  set g : ℕ → X → ℝ≥0∞ := fun j x => ⨅ ζ ∈ Lam F j x, W (aug (F x) ζ) with hg
  -- Ponctuellement, `W₀(F(x)) = inf_j inf_{Λ^j(x)} W(F(x) | ·)` grâce à `Cst1`.
  have hpt : ∀ x, W0 W (F x) = ⨅ j, g j x := by
    intro x
    apply le_antisymm
    · exact le_iInf fun j => le_iInf₂ fun ζ _ => iInf_le (fun ζ => W (aug (F x) ζ)) ζ
    · refine le_iInf fun ζ => ?_
      by_cases h : det33 (aug (F x) ζ) ≤ 0
      · rw [(hdet _).2 h]; exact le_top
      · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (not_le.1 h)
        exact iInf_le_of_le j (iInf₂_le (f := fun ζ (_ : ζ ∈ Lam F j x) => W (aug (F x) ζ)) ζ hj.le)
  have hanti : Antitone g := antitone_nat_of_succ_le fun j x =>
    iInf₂_mono' fun ζ hζ => ⟨ζ, Lam_mono F j x hζ, le_rfl⟩
  have hmeas : ∀ j, Measurable (g j) := fun j =>
    measurable_iInf_mem (fun x ζ => W (aug (F x) ζ)) (isCaratheodory_W hW hF)
      (Lam_isLscMultifunction hF j) (Lam_nonempty hrank j) (Lam_isClosed F j) (Lam_convex F j)
  have hfin : ∫⁻ x, g 0 x ∂μ ≠ ∞ := by
    rw [← iInf_lintegral_Lam_eq μ hp hW hgrowth hF hrank 0]
    obtain ⟨φ₀, hφ₀⟩ := contSel_nonempty (Lam_isLscMultifunction hF 0) (Lam_nonempty hrank 0)
      (Lam_isClosed F 0) (Lam_convex F 0)
    have hφ₀' := contSel_subset_contSelAE μ _ hφ₀
    refine ne_top_of_le_ne_top (integrable_sup_segment μ hp hgrowth hF 0 φ₀ hφ₀' φ₀ hφ₀').ne ?_
    refine iInf₂_le_of_le φ₀ hφ₀' (lintegral_mono fun x => ?_)
    exact le_iSup₂_of_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩ (by rw [smul_add_one_sub_smul_self])
  calc ∫⁻ x, W0 W (F x) ∂μ = ∫⁻ x, ⨅ j, g j x ∂μ := by simp_rw [hpt]
    _ = ⨅ j, ∫⁻ x, g j x ∂μ := lintegral_iInf hmeas hanti hfin
    _ = ⨅ j, ⨅ φ ∈ contSelAE μ (Lam F j), ∫⁻ x, W (aug (F x) (φ x)) ∂μ := by
        congr 1; funext j
        exact (iInf_lintegral_Lam_eq μ hp hW hgrowth hF hrank j).symm

end Integral

end Sec3

end Det3D2D
