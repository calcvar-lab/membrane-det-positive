import BenBelgacemBennequin.LayoutSupport
import BenBelgacemBennequin.CutoffExtension
import BenBelgacemBennequin.VertexPlacementTheorem

/-!
# Approximation on a smoothing layout

From a smoothing layout we build C¹ maps on the whole plane with a uniform
Jacobian lower bound on the closure of the domain, converging to `φ` together
with their derivatives in `Lᵖ` of the domain.
-/

namespace BenBelgacemBennequin

open Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

namespace SmoothingLayout

variable {ε κ : Type*} [Fintype ε] [Fintype κ] (L : SmoothingLayout ε κ)

theorem norm_sub_le_of_fderiv_bound {G : E2 → E3} {C : ℝ} (hG : ContDiff ℝ 1 G)
    (hC : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (x y : E2) : ‖G x - G y‖ ≤ C * ‖x - y‖ := by
  have := (convex_univ : Convex ℝ (univ : Set E2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hG.differentiable one_ne_zero) z) (fun z _ => hC z) (mem_univ y) (mem_univ x)
  exact this

/-- **Approximation on a layout.** -/
theorem exists_approximation
    (hballs : ∀ k k', k ≠ k' → Disjoint (ball (L.v k) (2 * L.ρ₀)) (ball (L.v k') (2 * L.ρ₀)))
    (hφs : ∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) → ContDiffAt ℝ 1 L.φ x)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hφj : ∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) → δ₁ ≤ jacobian2 L.φ x)
    {Cφ : ℝ} (hCφ : 0 ≤ Cφ)
    (hφg : ∀ x ∈ L.W, ‖fderiv ℝ L.φ x‖ ≤ Cφ)
    (hnp : ∀ e, cross (L.ξ e) (L.a e) ≠ 0) (hnm : ∀ e, cross (L.ξ e) (L.b e) ≠ 0)
    (hnf : ∀ e (κ' : ℝ), 0 < κ' → cross (L.ξ e) (L.b e) ≠ -(κ' • cross (L.ξ e) (L.a e)))
    {Ω' : Set E2} (hΩo : IsOpen Ω') (hK : IsCompact (closure Ω')) (hKW : closure Ω' ⊆ L.W)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hp0 : 0 < p.toReal) :
    ∃ ψ : ℕ → E2 → E3, ∃ δ > 0, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, ∀ y ∈ closure Ω', δ ≤ jacobian2 (ψ n) y) ∧
      Tendsto (fun n => eLpNorm (ψ n - L.φ) p (volume.restrict Ω')) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun y => fderiv ℝ (ψ n) y - fderiv ℝ L.φ y) p
        (volume.restrict Ω')) atTop (𝓝 0) := by
  classical
  -- edge constants
  set A : ε → ℝ := fun e => ‖L.a e‖ + ‖L.b e‖ with hAdef
  have hA0 : ∀ e, 0 ≤ A e := fun e => by positivity
  set ν : ε → E3 := fun e => unitDirection (cross (L.ξ e) (L.a e)) +
    unitDirection (cross (L.ξ e) (L.b e))
  set μ : ε → ℝ := fun e => min ⟪cross (L.ξ e) (L.a e), ν e⟫ ⟪cross (L.ξ e) (L.b e), ν e⟫
  have hμ : ∀ e, 0 < μ e := fun e => by
    obtain ⟨-, h1, h2⟩ := foldNormal_pos (hnp e) (hnm e) (hnf e)
    exact lt_min h1 h2
  have hν2 : ∀ e, ‖ν e‖ ≤ 2 := fun e => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_unitDirection (hnp e), norm_unitDirection (hnm e)]; norm_num
  set Ke : ε → ℝ := fun e => A e / 4 * A e * ‖ν e‖
  have hKe : ∀ e, 0 ≤ Ke e := fun e => by have := hA0 e; positivity
  -- vertex thresholds
  have hthr := fun k => (L.V k).exists_placed_vertex_smoothing
  choose c0 hc0pos hc0 using hthr
  -- the width constant
  obtain ⟨c1, hc1, hc1le⟩ := exists_pos_le_all (fun e => μ e / (2 * Ke e + 1))
    (fun e => div_pos (hμ e) (by linarith [hKe e]))
  obtain ⟨c2, hc2, hc2le⟩ := exists_pos_le_all c0 hc0pos
  set c := min (min (L.slope / 2) c1) c2
  have hc : 0 < c := lt_min (lt_min (by linarith [L.slope_pos]) hc1) hc2
  have hcs : c < L.slope := (((min_le_left _ _).trans (min_le_left _ _)).trans_lt
    (by linarith [L.slope_pos]))
  have hcK : ∀ e, c * Ke e ≤ μ e / 2 := by
    intro e
    have h := ((min_le_left (min (L.slope / 2) c1) c2).trans
      (min_le_right (L.slope / 2) c1)).trans (hc1le e)
    rw [le_div_iff₀ (by linarith [hKe e])] at h
    nlinarith [hKe e, hμ e]
  have hcv : ∀ k, c ≤ c0 k := fun k => (min_le_right _ _).trans (hc2le k)
  have hvert : ∀ k, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : E2, ∀ q : E3, ∀ ρ : ℝ,
      0 < ρ → ∃ G : E2 → E3, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ContDiff ℝ 1 G ∧
        (∀ x, ‖x - s‖ < ρ * r₀ → G x = q + equatorInclusion (x - s)) ∧
        (∀ x, ρ * R ≤ ‖x - s‖ → G x = q + (L.V k).smoothed c (x - s)) ∧
        (∀ x, δ ≤ jacobian2 G x) ∧ (∀ x, ‖fderiv ℝ G x‖ ≤ C) :=
    fun k => (hc0 k c hc (hcv k)).2
  choose δv Cv hδv hCv hplace using hvert
  -- the widths
  obtain ⟨ηℓ, hηℓ, hηℓle⟩ := exists_pos_le_all (fun e => L.ℓ e / 8)
    (fun e => by linarith [L.ℓ_pos e])
  set η₁ := min ηℓ L.ρ₀
  have hη₁ : 0 < η₁ := lt_min hηℓ L.ρ₀_pos
  set η : ℕ → ℝ := fun n => η₁ / (n + 1)
  have hηpos : ∀ n, 0 < η n := fun n => div_pos hη₁ (by positivity)
  have hηle : ∀ n, η n ≤ η₁ := fun n => div_le_self hη₁.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hηℓ' : ∀ n e, 4 * η n < L.ℓ e := fun n e => by
    have := (hηle n).trans ((min_le_left _ _).trans (hηℓle e)); linarith [L.ℓ_pos e]
  have hηρ : ∀ n, η n ≤ L.ρ₀ := fun n => (hηle n).trans (min_le_right _ _)
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul η₁
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [η]; ring
  -- vertex patches
  have hG : ∀ (n : ℕ) (k : κ), ∃ G : E2 → E3, ContDiff ℝ 1 G ∧
      (∀ x, η n / 4 ≤ ‖x - L.v k‖ → G x = L.φ (L.v k) + (L.V k).smoothed c (x - L.v k)) ∧
      G (L.v k) = L.φ (L.v k) ∧ (∀ x, δv k ≤ jacobian2 G x) ∧ (∀ x, ‖fderiv ℝ G x‖ ≤ Cv k) := by
    intro n k
    obtain ⟨G, r₀, hr₀, -, hGc, hcore, hout, hJ, hD⟩ :=
      hplace k 1 one_pos (L.v k) (L.φ (L.v k)) (η n / 4) (by linarith [hηpos n])
    refine ⟨G, hGc, fun x hx => hout x (by rwa [mul_one]), ?_, hJ, hD⟩
    rw [hcore (L.v k) (by rw [sub_self, norm_zero]; have := hηpos n; positivity), sub_self,
      map_zero, add_zero]
  choose G hGc hGout hGv hGJ hGD using hG
  have hA : ∀ n, AssemblyHyp L.φ L.rhombus (L.band c (η n)) L.v (η n / 4) (G n) L.W :=
    fun n => L.assemblyHyp hc hcs (hηpos n) (hηℓ' n) (hηρ n) hballs hφs (G n) (hGc n)
      (hGout n)
  -- the Jacobian constant
  obtain ⟨δe, hδe, hδele⟩ := exists_pos_le_all (fun e => μ e / 4) (fun e => by
    linarith [hμ e])
  obtain ⟨δk, hδk, hδkle⟩ := exists_pos_le_all δv hδv
  set δ := min δ₁ (min δe δk)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδe hδk)
  have hJA : ∀ n, ∀ x ∈ L.W, δ ≤ jacobian2
      (fullAssembly L.φ L.rhombus (L.band c (η n)) L.v (η n / 4) (G n)) x := by
    intro n x hx
    apply (hA n).jacobian2_ge _ _ _ hx
    · exact fun k y => ((min_le_right _ _).trans (min_le_right _ _)).trans
        ((hδkle k).trans (hGJ n k y))
    · intro e y hy
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans ((hδele e).trans
        (L.band_jacobian hc (hηpos n) (hηℓ' n) e (hν2 e) (hμ e) (min_le_left _ _)
          (min_le_right _ _) (hcK e) hy))
    · exact fun y hy h1 h2 => (min_le_left _ _).trans (hφj y hy h1 h2)
  -- cutoff
  have hcut : ∀ n, ∃ ψ : E2 → E3, ContDiff ℝ 1 ψ ∧ ∃ U : Set E2, IsOpen U ∧
      closure Ω' ⊆ U ∧ EqOn ψ
        (fullAssembly L.φ L.rhombus (L.band c (η n)) L.v (η n / 4) (G n)) U :=
    fun n => exists_cutoff_extension L.W_open hK hKW (fun x hx => (hA n).contDiffAt hx)
  choose ψ hψc U hUo hKU hψA using hcut
  have hψeq : ∀ n, ∀ y ∈ closure Ω', ψ n =ᶠ[𝓝 y]
      fullAssembly L.φ L.rhombus (L.band c (η n)) L.v (η n / 4) (G n) := fun n y hy => by
    filter_upwards [(hUo n).mem_nhds (hKU n hy)] with z hz
    exact hψA n hz
  refine ⟨ψ, δ, hδ, hψc, fun n y hy => ?_, ?_, ?_⟩
  · unfold jacobian2
    rw [(hψeq n y hy).fderiv_eq]
    exact hJA n y (hKW hy)
  · -- convergence of the values
    have hM : ∀ k, ∃ M : ℝ, ∀ y ∈ closedBall (L.v k) L.ρ₀, ‖L.φ y - L.φ (L.v k)‖ ≤ M :=
      fun k => (isCompact_closedBall _ _).exists_bound_of_continuousOn
        ((L.φ_cont.sub continuous_const).continuousOn)
    choose M hMb using hM
    set C₀ := (∑ k, (Cv k * L.ρ₀ + |M k|)) + ∑ e, 3 / 2 * c * η₁ * (A e / 4)
    have hT1 : ∀ k, 0 ≤ Cv k * L.ρ₀ + |M k| := fun k => by
      have := hCv k; have := L.ρ₀_pos; positivity
    have hT2 : ∀ e, 0 ≤ 3 / 2 * c * η₁ * (A e / 4) := fun e => by
      have := hA0 e; positivity
    have hS1 : 0 ≤ ∑ k, (Cv k * L.ρ₀ + |M k|) := Finset.sum_nonneg fun k _ => hT1 k
    have hS2 : 0 ≤ ∑ e, 3 / 2 * c * η₁ * (A e / 4) := Finset.sum_nonneg fun e _ => hT2 e
    have hC₀ : 0 ≤ C₀ := add_nonneg hS1 hS2
    have hbound : ∀ n, ∀ x ∈ Ω', ‖ψ n x - L.φ x‖ ≤ C₀ := by
      intro n x hx
      rw [hψA n (hKU n (subset_closure hx))]
      by_cases hk : ∃ k, x ∈ ball (L.v k) (η n / 4)
      · obtain ⟨k, hk⟩ := hk
        rw [(hA n).fullAssembly_eq_of_mem hk]
        have hxv : ‖x - L.v k‖ < η n / 4 := by simpa [dist_eq_norm] using hk
        have h1 : ‖G n k x - G n k (L.v k)‖ ≤ Cv k * L.ρ₀ := by
          refine (norm_sub_le_of_fderiv_bound (hGc n k) (hGD n k) x (L.v k)).trans ?_
          exact mul_le_mul_of_nonneg_left (by linarith [hηρ n, hηpos n]) (hCv k)
        have h2 : ‖L.φ x - L.φ (L.v k)‖ ≤ |M k| := (hMb k x (by
          rw [mem_closedBall, dist_eq_norm]; linarith [hηρ n, hηpos n])).trans (le_abs_self _)
        have hle : ‖G n k x - L.φ x‖ ≤ Cv k * L.ρ₀ + |M k| := by
          calc ‖G n k x - L.φ x‖ = ‖(G n k x - G n k (L.v k)) - (L.φ x - L.φ (L.v k))‖ := by
                rw [hGv n k]; congr 1; abel
            _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
        refine hle.trans ((Finset.single_le_sum (fun k _ => hT1 k) (Finset.mem_univ k)).trans ?_)
        linarith
      · push Not at hk
        rw [AssemblyHyp.fullAssembly_eq_of_not_mem hk]
        by_cases hR : ∃ e, x ∈ L.rhombus e
        · obtain ⟨e, he⟩ := hR
          rw [L.bandAssembly_of_mem he]
          refine (L.norm_band_sub_phi_le hc (hηpos n) e he).trans ?_
          have : 3 / 2 * c * η n * (A e / 4) ≤ 3 / 2 * c * η₁ * (A e / 4) := by
            have := hA0 e
            gcongr
            exact hηle n
          refine this.trans ((Finset.single_le_sum (fun e _ => hT2 e) (Finset.mem_univ e)).trans ?_)
          linarith
        · push Not at hR
          rw [AssemblyHyp.bandAssembly_eq_of_not_mem hR, sub_self, norm_zero]
          exact hC₀
    set f : ℕ → E2 → E3 := fun n x => if x ∈ Ω' then ψ n x else L.φ x
    have hcongr : ∀ n, eLpNorm (ψ n - L.φ) p (volume.restrict Ω') =
        eLpNorm (f n - L.φ) p (volume.restrict Ω') := by
      intro n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
      simp [f, hx]
    simp_rw [hcongr]
    have hμn : Tendsto (fun n => volume.restrict Ω' (L.modSet c (η n))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (L.tendsto_volume_modSet hc.le hηpos hηlim) (fun n => zero_le)
        (fun n => Measure.restrict_apply_le _ _)
    refine tendsto_eLpNorm_sub_zero_of_difference_support hp hp0 hμn hC₀
      (fun n => (L.isClosed_modSet c (η n)).measurableSet) (fun n x => ?_) (fun n x hx => ?_)
    · by_cases hx : x ∈ Ω'
      · simp only [f, hx, if_true]; exact hbound n x hx
      · simp only [f, hx, if_false, sub_self, norm_zero]; exact hC₀
    · by_contra hm
      apply hx
      by_cases hxΩ : x ∈ Ω'
      · simp only [Pi.sub_apply, f, hxΩ, if_true]
        rw [hψA n (hKU n (subset_closure hxΩ)), L.fullAssembly_eq_phi hc (hηpos n) (G n) hm,
          sub_self]
      · simp only [Pi.sub_apply, f, hxΩ, if_false, sub_self]
  · -- convergence of the derivatives
    set BD : ε → ℝ := fun e => ‖L.ξ e‖ + c * (A e / 4) + A e
    have hBD : ∀ e, 0 ≤ BD e := fun e => by have := hA0 e; positivity
    set CA := (∑ k, Cv k) + (∑ e, BD e) + Cφ
    have hSk : 0 ≤ ∑ k, Cv k := Finset.sum_nonneg fun k _ => hCv k
    have hSe : 0 ≤ ∑ e, BD e := Finset.sum_nonneg fun e _ => hBD e
    have hCA : 0 ≤ CA := by positivity
    have hfd : ∀ n, ∀ x ∈ Ω', ‖fderiv ℝ (ψ n) x‖ ≤ CA := by
      intro n x hx
      have hxW := hKW (subset_closure hx)
      rw [(hψeq n x (subset_closure hx)).fderiv_eq]
      by_cases hk : ∃ k, x ∈ ball (L.v k) (2 * (η n / 4))
      · obtain ⟨k, hk⟩ := hk
        rw [((hA n).fullAssembly_eventuallyEq_vertex hk).fderiv_eq]
        refine (hGD n k x).trans ((Finset.single_le_sum (fun k _ => hCv k)
          (Finset.mem_univ k)).trans ?_)
        linarith
      · push Not at hk
        have hxv : ∀ k, x ≠ L.v k := fun k hxk => hk k (by
          rw [hxk]; exact mem_ball_self (by linarith [hηpos n]))
        have hband := (hA n).fullAssembly_eventuallyEq_band hk
        rcases (hA n).bandAssembly_local hxW hxv with ⟨e, he, heq⟩ | ⟨-, heq⟩
        · rw [(hband.trans heq).fderiv_eq]
          refine (L.norm_fderiv_band_le hc (hηpos n) (hηℓ' n) e he).trans ?_
          have := Finset.single_le_sum (fun e _ => hBD e) (Finset.mem_univ e)
          change BD e ≤ CA
          linarith
        · rw [(hband.trans heq).fderiv_eq]
          linarith [hφg x hxW]
    set g : ℕ → E2 → (E2 →L[ℝ] E3) := fun n x =>
      if x ∈ Ω' then fderiv ℝ (ψ n) x else fderiv ℝ L.φ x
    have hcongr : ∀ n, eLpNorm (fun y => fderiv ℝ (ψ n) y - fderiv ℝ L.φ y) p
        (volume.restrict Ω') = eLpNorm (g n - fderiv ℝ L.φ) p (volume.restrict Ω') := by
      intro n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
      simp [g, hx]
    simp_rw [hcongr]
    have hμn : Tendsto (fun n => volume.restrict Ω' (L.modSet c (η n))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (L.tendsto_volume_modSet hc.le hηpos hηlim) (fun n => zero_le)
        (fun n => Measure.restrict_apply_le _ _)
    refine tendsto_eLpNorm_sub_zero_of_difference_support hp hp0 hμn (add_nonneg hCA hCφ)
      (fun n => (L.isClosed_modSet c (η n)).measurableSet) (fun n x => ?_) (fun n x hx => ?_)
    · by_cases hx : x ∈ Ω'
      · simp only [g, hx, if_true]
        have hxW := hKW (subset_closure hx)
        exact (norm_sub_le _ _).trans (add_le_add (hfd n x hx) (hφg x hxW))
      · simp only [g, hx, if_false, sub_self, norm_zero]; exact add_nonneg hCA hCφ
    · by_contra hm
      apply hx
      by_cases hxΩ : x ∈ Ω'
      · simp only [Pi.sub_apply, g, hxΩ, if_true]
        have heq : ψ n =ᶠ[𝓝 x] L.φ := by
          filter_upwards [(hUo n).mem_nhds (hKU n (subset_closure hxΩ)),
            (L.isClosed_modSet c (η n)).isOpen_compl.mem_nhds hm] with z hz hz'
          rw [hψA n hz, L.fullAssembly_eq_phi hc (hηpos n) (G n) hz']
        rw [heq.fderiv_eq, sub_self]
      · simp only [Pi.sub_apply, g, hxΩ, if_false, sub_self]

end SmoothingLayout

end

end BenBelgacemBennequin
