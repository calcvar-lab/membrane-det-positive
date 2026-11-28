/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

**Lemme 3.12** : `Ī_{Aff_li}(ψ) ≤ ∫_Σ 𝓡W₀(∇ψ)` pour `ψ ∈ Aff^reg_li`.

* `exists_lam_step` : étape de lamination. Pour `v ∈ Aff^reg_li` et `η > 0`, il existe
  `w ∈ Aff^reg_li` avec `d(w, v) < η` et `∫ R_i W₀(∇w) ≤ ∫ R_{i+1} W₀(∇v) + η`.
-/
import Det3D2D.Section3.LamStep
import Homogenization.Step3
import Det3D2D.Section3.Equality37

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

/-- **Étape de lamination.** -/
theorem exists_lam_step {P : ℝ≥0∞} [Fact (1 ≤ P)] {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (i : ℕ) {v : W1p 2 3 P S} (hv : v ∈ AffLiReg P S)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ w ∈ AffLiReg P S, edist w v < η ∧
      ∫⁻ x in S, Rseq (W0 W) i (w.grad x) ≤ (∫⁻ x in S, Rseq (W0 W) (i + 1) (v.grad x)) + η := by
  by_cases hinf : ∫⁻ x in S, Rseq (W0 W) (i + 1) (v.grad x) = ∞
  · refine ⟨v, hv, by rw [edist_self]; exact hη, ?_⟩
    rw [hinf, top_add]; exact le_top
  obtain ⟨ψ, ⟨hψc, N, vert, hM, hψaff, hψ0⟩, hinj, hfun, hgrad⟩ := hv
  choose c ξ hcξ using hψaff
  have hcov : S ⊆ ⋃ j, closedTri (vert j) :=
    subset_closure.trans (subset_iUnion_of_locInjOn hinj hψ0)
  set E : Fin N → Set (Sp 2) := fun j => S ∩ interior (closedTri (vert j))
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    hSo.measurableSet.inter isOpen_interior.measurableSet
  have hEV : ∀ j, E j ⊆ closedTri (vert j) := fun j => inter_subset_right.trans interior_subset
  have hgradE : ∀ j, ∀ᵐ x ∂(volume.restrict (E j)), v.grad x = ξ j := by
    intro j
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hgrad,
      ae_restrict_mem (hEm j)] with x hx hxE
    rw [hx]
    exact (hasFDerivAt_of_eq_affine isOpen_interior (hcξ j) hxE.2).fderiv
  have hRHS : ∫⁻ x in S, Rseq (W0 W) (i + 1) (v.grad x) = ∑ j, Rseq (W0 W) (i + 1) (ξ j) * volume (E j) := by
    rw [lintegral_eq_sum_interior hM hSo.measurableSet hcov]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_congr_ae ((hgradE j).mono fun x hx => by rw [hx]), setLIntegral_const]
  have hact : ∀ j, (E j).Nonempty → wedge (ξ j) ≠ 0 ∧ Rseq (W0 W) (i + 1) (ξ j) ≠ ∞ := by
    rintro j ⟨x, hxS, hxV⟩
    refine ⟨?_, fun htop => hinf ?_⟩
    · obtain ⟨ρ, hρ, hρinj⟩ := hinj x (subset_closure hxS)
      exact wedge_ne_zero_of_injective
        (injective_of_injOn_affine isOpen_interior (hcξ j) hxV hρ hρinj)
    · have hpos : volume (E j) ≠ 0 :=
        ((hSo.inter isOpen_interior).measure_pos volume ⟨x, hxS, hxV⟩).ne'
      rw [hRHS, ENNReal.sum_eq_top]
      exact ⟨j, Finset.mem_univ _, by rw [htop, ENNReal.top_mul hpos]⟩
  -- erreurs
  set ε₀ : ℝ≥0∞ := η / 2 / N
  have hε₀ : 0 < ε₀ := ENNReal.div_pos (ENNReal.half_pos hη.ne').ne' (ENNReal.natCast_ne_top N)
  choose a b t ht0 ht1 hdata hev using fun j =>
    exists_data_triangle hp0 hW hgrowth i (hM.nondeg j) (hEm j) (hEV j) (ξ j) (hact j) hε₀
  -- distance
  have hSf : volume S ≠ ∞ := hSb.measure_lt_top.ne
  set Bsum : ℝ := ∑ j, ‖b j‖
  have hVf : (volume.restrict S) univ ^ P.toReal⁻¹ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hSf
  obtain ⟨ε'', hε''0, hε''⟩ := ENNReal.exists_pos_mul_lt hVf hη.ne'
  have hnev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Bsum / n) < ε'' := by
    have h := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) Bsum)
    rw [ENNReal.ofReal_zero] at h
    exact h.eventually (gt_mem_nhds hε''0)
  -- choix des paramètres
  have hall : ∀ᶠ d₀ in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ j,
      ∫⁻ x in E j, Rseq (W0 W) i (ξ j + fderiv ℝ (lamPhi (hM.nondeg j) (a j) (b j) (t j) n k d₀) x) ≤
        Rseq (W0 W) (i + 1) (ξ j) * volume (E j) + ε₀ := by
    filter_upwards [eventually_all.2 hev] with d₀ hd₀
    filter_upwards [eventually_all.2 hd₀] with n hn
    exact eventually_all.2 hn
  obtain ⟨d₀, hd₀, hd₀pos⟩ := (hall.and self_mem_nhdsWithin).exists
  have hd₀pos' : (0 : ℝ) < d₀ := hd₀pos
  obtain ⟨n, hn, hn1, hnε⟩ := (hd₀.and ((eventually_ge_atTop 1).and hnev)).exists
  obtain ⟨k, hk, hk1, hkd⟩ := (hn.and ((eventually_ge_atTop 1).and
    (eventually_const_mul_one_div_lt 4 hd₀pos'))).exists
  have hP : LamParams t n k d₀ :=
    ⟨ht0, ht1, by omega, by omega, hd₀pos', by
      have : 4 / (k : ℝ) = 4 * (1 / (k : ℝ)) := by ring
      linarith⟩
  set Φ := lamSum hM a b t n k d₀
  have hΦL := lipschitzWith_lamSum hM a b hP
  set w : W1p 2 3 P S := W1p.addLip hSo hSb v Φ hΦL
  have hΦint : ∀ j, ∀ x ∈ interior (closedTri (vert j)),
      Φ =ᶠ[𝓝 x] lamPhi (hM.nondeg j) (a j) (b j) (t j) n k d₀ := by
    intro j x hx
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact lamSum_eq_on_interior hM a b hP hy
  have hwgrad : ∀ j, ∀ᵐ x ∂(volume.restrict (E j)),
      w.grad x = ξ j + fderiv ℝ (lamPhi (hM.nondeg j) (a j) (b j) (t j) n k d₀) x := by
    intro j
    filter_upwards [hgradE j, ae_restrict_mem (hEm j)] with x hx hxE
    rw [show (W1p.addLip hSo hSb v Φ hΦL).grad = v.grad + fderiv ℝ Φ from rfl, Pi.add_apply, hx, (hΦint j x hxE.2).fderiv_eq]
  refine ⟨w, ⟨ψ + Φ, isAffRegC_add_lamSum hM a b hP hψc (fun j => ⟨c j, ξ j, hcξ j⟩) hψ0,
    locInjOn_add_lamSum hM a b hP c ξ hcξ hdata hinj, by rw [show (W1p.addLip hSo hSb v Φ hΦL).toFun = v.toFun + Φ from rfl, hfun], ?_⟩, ?_, ?_⟩
  · -- gradient
    have hae : ∀ᵐ x ∂(volume.restrict S), ∃ j, ∃ q : RefIdx k,
        x ∈ interior (closedTri (refVert (vert j) k q)) := by
      refine ae_restrict_of_ae_restrict_of_subset hcov ?_
      rw [ae_restrict_iUnion_iff]
      intro j
      filter_upwards [ae_mem_interior_refVert (vert j) hP.hk] with x ⟨q, hq⟩
      exact ⟨j, q, hq⟩
    filter_upwards [hgrad, hae] with x hx ⟨j, q, hq⟩
    have hxV : x ∈ interior (closedTri (vert j)) :=
      interior_mono (closedTri_refVert_subset _ hP.hk q) hq
    have hψd := hasFDerivAt_of_eq_affine isOpen_interior (hcξ j) hxV
    have hΦd : DifferentiableAt ℝ Φ x :=
      (differentiableAt_lamPhi (hM.nondeg j) (a j) (b j) (t j) n hP.hk d₀ q hq).congr_of_eventuallyEq
        (hΦint j x hxV)
    rw [show (W1p.addLip hSo hSb v Φ hΦL).grad = v.grad + fderiv ℝ Φ from rfl, Pi.add_apply,
      fderiv_add hψd.differentiableAt hΦd, hx]
  · -- distance
    rw [W1p.edist_def]
    have he : w.toFun - v.toFun = Φ := by
      rw [show (W1p.addLip hSo hSb v Φ hΦL).toFun = v.toFun + Φ from rfl, add_sub_cancel_left]
    rw [he]
    refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound (C := Bsum / n)
      (ae_of_all _ fun x => norm_lamSum_le hM a b hP x)) ?_
    calc (volume.restrict S) univ ^ P.toReal⁻¹ * ENNReal.ofReal (Bsum / n)
        ≤ (volume.restrict S) univ ^ P.toReal⁻¹ * ε'' := by gcongr
      _ = ε'' * (volume.restrict S) univ ^ P.toReal⁻¹ := mul_comm _ _
      _ < η := hε''
  · -- énergie
    rw [lintegral_eq_sum_interior hM hSo.measurableSet hcov, hRHS]
    calc ∑ j, ∫⁻ x in E j, Rseq (W0 W) i (w.grad x)
        = ∑ j, ∫⁻ x in E j,
            Rseq (W0 W) i (ξ j + fderiv ℝ (lamPhi (hM.nondeg j) (a j) (b j) (t j) n k d₀) x) :=
          Finset.sum_congr rfl fun j _ =>
            lintegral_congr_ae ((hwgrad j).mono fun x hx => by dsimp only; rw [hx])
      _ ≤ ∑ j, (Rseq (W0 W) (i + 1) (ξ j) * volume (E j) + ε₀) := Finset.sum_le_sum fun j _ => hk j
      _ = ∑ j, Rseq (W0 W) (i + 1) (ξ j) * volume (E j) + N * ε₀ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ j, Rseq (W0 W) (i + 1) (ξ j) * volume (E j) + η := by
          gcongr
          exact ENNReal.mul_div_le.trans ENNReal.half_le_self

/-- L'énergie `∫ W₀(∇v)` d'un élément de `Aff^reg_li` est finie. -/
theorem lintegral_W0_ne_top_of_AffLi {P : ℝ≥0∞} {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞}
    (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) {v : W1p 2 3 P S} (hv : v ∈ AffLiReg P S) :
    ∫⁻ x in S, W0 W (v.grad x) ≠ ∞ := by
  obtain ⟨ψ, ⟨-, N, vert, hM, hψaff, hψ0⟩, hinj, -, hgrad⟩ := hv
  choose c ξ hcξ using hψaff
  have hcov : S ⊆ ⋃ j, closedTri (vert j) :=
    subset_closure.trans (subset_iUnion_of_locInjOn hinj hψ0)
  have hEm : ∀ j, MeasurableSet (S ∩ interior (closedTri (vert j))) := fun j =>
    hSo.measurableSet.inter isOpen_interior.measurableSet
  rw [lintegral_eq_sum_interior hM hSo.measurableSet hcov]
  refine ENNReal.sum_ne_top.2 fun j _ => ?_
  have hgE : ∀ᵐ x ∂(volume.restrict (S ∩ interior (closedTri (vert j)))), v.grad x = ξ j := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hgrad,
      ae_restrict_mem (hEm j)] with x hx hxE
    rw [hx]
    exact (hasFDerivAt_of_eq_affine isOpen_interior (hcξ j) hxE.2).fderiv
  rw [lintegral_congr_ae (g := fun _ => W0 W (ξ j)) (hgE.mono fun x hx => by simp only [hx]),
    setLIntegral_const]
  rcases (S ∩ interior (closedTri (vert j))).eq_empty_or_nonempty with h0 | ⟨x, hxS, hxV⟩
  · simp [h0]
  · obtain ⟨ρ, hρ, hρinj⟩ := hinj x (subset_closure hxS)
    have hw := wedge_ne_zero_of_injective
      (injective_of_injOn_affine isOpen_interior (hcξ j) hxV hρ hρinj)
    obtain ⟨C, -, hC⟩ := W0_growth hp0 hgrowth _ (norm_pos_iff.2 hw)
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC _ le_rfl)) ?_
    exact ne_top_of_le_ne_top hSb.measure_lt_top.ne (measure_mono inter_subset_left)

/-- **Récurrence** : `(P_i)` pour tout `i`. -/
theorem exists_near_Rseq {P : ℝ≥0∞} [Fact (1 ≤ P)] {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (i : ℕ) :
    ∀ v ∈ AffLiReg P S, ∀ η : ℝ≥0∞, 0 < η → ∃ w ∈ AffLiReg P S, edist w v < η ∧
      I0 W w ≤ (∫⁻ x in S, Rseq (W0 W) i (v.grad x)) + η := by
  induction i with
  | zero =>
    intro v hv η hη
    exact ⟨v, hv, by rw [edist_self]; exact hη, le_self_add⟩
  | succ i ih =>
    intro v hv η hη
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨u, hu, hdu, hEu⟩ := exists_lam_step hp0 hW hgrowth hSo hSb i hv hη2
    obtain ⟨w, hw, hdw, hEw⟩ := ih u hu (η / 2) hη2
    refine ⟨w, hw, ?_, ?_⟩
    · calc edist w v ≤ edist w u + edist u v := edist_triangle _ _ _
        _ < η / 2 + η / 2 := ENNReal.add_lt_add hdw hdu
        _ = η := ENNReal.add_halves η
    · calc I0 W w ≤ (∫⁻ x in S, Rseq (W0 W) i (u.grad x)) + η / 2 := hEw
        _ ≤ ((∫⁻ x in S, Rseq (W0 W) (i + 1) (v.grad x)) + η / 2) + η / 2 := by gcongr
        _ = (∫⁻ x in S, Rseq (W0 W) (i + 1) (v.grad x)) + η := by
          rw [add_assoc, ENNReal.add_halves]

/-- **Lemme 3.12** : pour `ψ ∈ Aff^reg_li(Σ;ℝ³)`, `Ī_{Aff_li}(ψ) ≤ ∫_Σ 𝓡W₀(∇ψ)`. -/
theorem IAffLi_le_Renv {P : ℝ≥0∞} [Fact (1 ≤ P)] {p : ℝ} (hp0 : 0 < p) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hgrowth : GrowthDetPos p W) {S : Set (Sp 2)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) {v : W1p 2 3 P S} (hv : v ∈ AffLiReg P S) :
    IAffLi W v ≤ ∫⁻ x in S, Renv (W0 W) (v.grad x) := by
  have hηpos : ∀ m : ℕ, (0 : ℝ≥0∞) < ((m : ℝ≥0∞) + 1)⁻¹ := fun m =>
    ENNReal.inv_pos.2 (by simp)
  choose w hw hd hI using fun m : ℕ =>
    exists_near_Rseq hp0 hW hgrowth hSo hSb m v hv _ (hηpos m)
  have hη0 : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hlim : Tendsto w atTop (𝓝 v) := by
    rw [tendsto_iff_edist_tendsto_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη0 (fun m => zero_le)
      fun m => (hd m).le
  -- convergence monotone décroissante
  have hmeas : ∀ m, AEMeasurable (fun x => Rseq (W0 W) m (v.grad x)) (volume.restrict S) :=
    fun m => (upperSemicontinuous_Rseq hW m).measurable.comp_aemeasurable
      v.memLp_grad.1.aemeasurable
  have hfin : ∫⁻ x in S, Rseq (W0 W) 0 (v.grad x) ≠ ∞ :=
    lintegral_W0_ne_top_of_AffLi hp0 hgrowth hSo hSb hv
  have hinf : ∫⁻ x in S, Renv (W0 W) (v.grad x) =
      ⨅ m, ∫⁻ x in S, Rseq (W0 W) m (v.grad x) := by
    rw [Renv_eq_iInf_Rseq]
    exact lintegral_iInf' hmeas (Eventually.of_forall fun x m m' hmm =>
      Rseq_antitone (W0 W) hmm _) hfin
  have hanti : Antitone fun m => ∫⁻ x in S, Rseq (W0 W) m (v.grad x) := fun m m' hmm =>
    lintegral_mono fun x => Rseq_antitone (W0 W) hmm _
  have hT : Tendsto (fun m => ∫⁻ x in S, Rseq (W0 W) m (v.grad x)) atTop
      (𝓝 (∫⁻ x in S, Renv (W0 W) (v.grad x))) := by
    rw [hinf]; exact tendsto_atTop_iInf hanti
  refine (iInf₂_le_of_le w hw (iInf_le_of_le hlim le_rfl)).trans ?_
  calc liminf (fun m => I0 W (w m)) atTop
      ≤ liminf (fun m : ℕ => (∫⁻ x in S, Rseq (W0 W) m (v.grad x)) + ((m : ℝ≥0∞) + 1)⁻¹)
          atTop := liminf_le_liminf (Eventually.of_forall hI)
    _ = ∫⁻ x in S, Renv (W0 W) (v.grad x) := by
        have := hT.add hη0
        rw [add_zero] at this
        exact this.liminf_eq

end Sec3

end Det3D2D
