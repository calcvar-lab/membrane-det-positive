import BenBelgacemBennequin.GELocalization
import BenBelgacemBennequin.GENullSet

/-!
# Proposition `approxchampsvecteurs`

Let `h : ℝ² → ℝ²` be typical (`∇J ≠ 0` on `S = {J = 0}`, cusps isolated) and let
`g ⊕ h` be an immersion on a compact set `K`. With the kernel field
`L = kerVecN ∇g ∇h` of `GEImmersion`, every smooth `f` is the `W^{1,p}` limit of
smooth `f'` with `∇f'(x) L(x) > 0` on `K ∩ S`.

The proof follows Lemmas `champ de vecteurs` and `consequencecvc`:
(a) prescribe the derivative at the finitely many cusps of `K ∩ S`; (b) along the
fold curve, add `χ G J`, where `G` is a smooth approximation of
`(|∇f L| + 2) / (∇J L)` and `χ` vanishes near the cusps. Both corrections are
localized by Lemma `capacite`.
-/

namespace BenBelgacemBennequin

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable section

theorem contDiff_top_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E2 → F} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (v : E2) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ h x v :=
  (hh.fderiv_right (m := (⊤ : ℕ∞)) (by exact le_of_eq (by rfl))).clm_apply contDiff_const

theorem contDiff_planeJac {h : E2 → E2} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (planeJac h) := by
  have heq : planeJac h = fun x => det22 (fderiv ℝ h x) := funext (planeJac_eq_det22 h)
  rw [heq]
  unfold det22
  have hc : ∀ (v : E2) (i : Fin 2), ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ h x v i := fun v i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff.comp (contDiff_top_fderiv_apply hh v)
  exact ((hc _ 0).mul (hc _ 1)).sub ((hc _ 1).mul (hc _ 0))

/-- The kernel field of `GEImmersion`. -/
def kerField (g : E2 → ℝ) (h : E2 → E2) (x : E2) : E2 :=
  kerVecN (fderiv ℝ g x) (fderiv ℝ h x)

/-- Points where the kernel field is defined and continuous. -/
def kerDomain (g : E2 → ℝ) (h : E2 → E2) : Set E2 :=
  {x | fderiv ℝ g x (kerVec (fderiv ℝ g x) (fderiv ℝ h x)) ≠ 0}

section

variable {g : E2 → ℝ} {h : E2 → E2} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
include hg hh

theorem continuous_fderiv_pair :
    Continuous fun x => (fderiv ℝ g x, fderiv ℝ h x) :=
  (hg.continuous_fderiv (by simp)).prodMk (hh.continuous_fderiv (by simp))

theorem isOpen_kerDomain : IsOpen (kerDomain g h) := by
  have : Continuous fun x => fderiv ℝ g x (kerVec (fderiv ℝ g x) (fderiv ℝ h x)) :=
    (hg.continuous_fderiv (by simp)).clm_apply
      (continuous_kerVec.comp (continuous_fderiv_pair hg hh))
  exact isOpen_ne_fun this continuous_const

theorem continuousAt_kerField {x : E2} (hx : x ∈ kerDomain g h) :
    ContinuousAt (kerField g h) x :=
  (continuousAt_kerVecN (p := (fderiv ℝ g x, fderiv ℝ h x)) hx).comp
    (f := fun y => (fderiv ℝ g y, fderiv ℝ h y)) (continuous_fderiv_pair hg hh).continuousAt

/-- A smooth form applied to the kernel field is continuous on `kerDomain`. -/
theorem continuousAt_apply_kerField {F : E2 → ℝ} (hF : ContDiff ℝ 1 F) {x : E2}
    (hx : x ∈ kerDomain g h) :
    ContinuousAt (fun y => fderiv ℝ F y (kerField g h y)) x :=
  ((hF.continuous_fderiv one_ne_zero).continuousAt).clm_apply
    (continuousAt_kerField hg hh hx)

end

set_option maxHeartbeats 1000000 in
/-- **Proposition `approxchampsvecteurs`.** -/
theorem exists_positive_along_kernel {g : E2 → ℝ} {h : E2 → E2}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) {K : Set E2} (hK : IsCompact K)
    (hI : ∀ x ∈ K, ImmPairAt g h x)
    (hreg : ∀ x, planeJac h x = 0 → fderiv ℝ (planeJac h) x ≠ 0)
    (hcusp : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, IsCuspPoint h y → y = x)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f' : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f' ∧
      eLpNorm (fun x => f' x - f x) p volume ≤ ε ∧
      eLpNorm (fun x => fderiv ℝ f' x - fderiv ℝ f x) p volume ≤ ε ∧
      ∀ x ∈ K, planeJac h x = 0 → 0 < fderiv ℝ f' x (kerField g h x) := by
  classical
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have htop1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  set J := planeJac h
  have hJs : ContDiff ℝ (⊤ : ℕ∞) J := contDiff_planeJac hh
  have hJ1 : ContDiff ℝ 1 J := hJs.of_le htop1
  set L := kerField g h
  set S := K ∩ J ⁻¹' {0}
  have hSc : IsCompact S := hK.inter_right (isClosed_singleton.preimage hJs.continuous)
  have hSW : S ⊆ kerDomain g h := by
    intro x hx
    have hdet : det22 (fderiv ℝ h x) = 0 := by rw [← planeJac_eq_det22]; exact hx.2
    exact (G_kerVec_pos (hI x hx.1) hdet).ne'
  have hspec : ∀ x ∈ S, fderiv ℝ h x (L x) = 0 ∧ fderiv ℝ g x (L x) = 1 ∧ L x ≠ 0 := by
    intro x hx
    have hdet : det22 (fderiv ℝ h x) = 0 := by rw [← planeJac_eq_det22]; exact hx.2
    exact kerVecN_spec (hI x hx.1) hdet
  -- the function `a = ∇J · L` and the cusps
  set a : E2 → ℝ := fun x => fderiv ℝ J x (L x)
  have hac : ∀ x ∈ S, ContinuousAt a x := fun x hx =>
    continuousAt_apply_kerField hg hh hJ1 (hSW hx)
  have hcusp_iff : ∀ x ∈ S, IsCuspPoint h x ↔ a x = 0 := by
    intro x hx
    have hdet : det22 (fderiv ℝ h x) = 0 := by rw [← planeJac_eq_det22]; exact hx.2
    obtain ⟨hL0, hL1, hLne⟩ := hspec x hx
    constructor
    · rintro ⟨-, v, hv, hhv, hJv⟩
      have hvL := eq_smul_kerVecN (hI x hx.1) hdet hhv
      have hgv : fderiv ℝ g x v ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hvL; exact hv hvL
      have : fderiv ℝ g x v * a x = 0 := by
        simp only [a, L, kerField]
        rw [← smul_eq_mul, ← map_smul, ← hvL, hJv]
      exact (mul_eq_zero.mp this).resolve_left hgv
    · intro ha
      exact ⟨hx.2, L x, hLne, hL0, ha⟩
  set C := S ∩ a ⁻¹' {0}
  have hCc : IsCompact C := by
    refine hSc.of_isClosed_subset ?_ inter_subset_left
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (fun x hx => (hac x hx).continuousWithinAt) hSc.isClosed isClosed_singleton
  have hCfin : C.Finite := by
    choose! r hr hrc using hcusp
    obtain ⟨t, htC, hcov⟩ := hCc.elim_nhds_subcover (fun x => ball x (r x))
      (fun x _ => ball_mem_nhds x (hr x))
    refine t.finite_toSet.subset fun y hy => ?_
    have := hcov hy
    simp only [mem_iUnion] at this
    obtain ⟨x, hxt, hyx⟩ := this
    have hyc : IsCuspPoint h y := (hcusp_iff y hy.1).mpr hy.2
    have := hrc x y hyx hyc
    rw [this]; exact hxt
  -- Stage (a): cusps
  set ℓ : E2 → E2 →L[ℝ] ℝ := fun c => (‖L c‖ ^ 2)⁻¹ • innerSL ℝ (L c)
  set k : E2 → ℝ := fun c => |1 - fderiv ℝ f c (L c)|
  obtain ⟨βA, hβAs, hβAv, hβAg, hβAd⟩ := exists_prescribed_derivatives hCfin
    (fun c => k c • ℓ c) hp1 hp (ENNReal.half_pos hε.ne')
  set fA : E2 → ℝ := fun x => f x + βA x
  have hfAs : ContDiff ℝ (⊤ : ℕ∞) fA := hf.add hβAs
  have hfd : ∀ x, DifferentiableAt ℝ f x := fun x => hf.differentiable (by simp) x
  have hβAd' : ∀ x, DifferentiableAt ℝ βA x := fun x => hβAs.differentiable (by simp) x
  have hfAd : ∀ x, fderiv ℝ fA x = fderiv ℝ f x + fderiv ℝ βA x := fun x =>
    fderiv_fun_add (hfd x) (hβAd' x)
  set b : E2 → ℝ := fun x => fderiv ℝ fA x (L x)
  have hbc : ∀ x ∈ kerDomain g h, ContinuousAt b x := fun x hx =>
    continuousAt_apply_kerField hg hh (hfAs.of_le htop1) hx
  have hbC : ∀ x ∈ C, 0 < b x := by
    intro x hx
    have hLne := (hspec x hx.1).2.2
    have hℓ : ℓ x (L x) = 1 := by
      simp only [ℓ, ContinuousLinearMap.coe_smul', Pi.smul_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hLne))
    simp only [b, hfAd, ContinuousLinearMap.coe_add', Pi.add_apply, hβAd x hx,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, hℓ, smul_eq_mul, mul_one, k]
    have := le_abs_self (1 - fderiv ℝ f x (L x))
    linarith
  set V := kerDomain g h ∩ b ⁻¹' Ioi 0
  have hVo : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hbc x hx).continuousWithinAt) (isOpen_kerDomain hg hh) isOpen_Ioi
  have hCV : C ⊆ V := fun x hx => ⟨hSW hx.1, hbC x hx⟩
  obtain ⟨δ₀, hδ₀, hδ₀V⟩ := hCc.exists_cthickening_subset_open hVo hCV
  set r := δ₀ / 3
  have hr : 0 < r := by positivity
  obtain ⟨ω₀, hω₀s, hω₀01, hω₀1, hω₀supp, -⟩ := exists_smooth_cutoff hCc hr
  have h3r : 3 * r = δ₀ := by simp only [r]; ring
  rw [h3r] at hω₀supp
  set χ : E2 → ℝ := fun x => 1 - ω₀ x
  -- Stage (b): folds
  set Q := S \ thickening (r / 2) C
  have hQc : IsCompact Q := hSc.diff isOpen_thickening
  have haQ : ∀ x ∈ Q, a x ≠ 0 := by
    intro x hx ha
    exact hx.2 (self_subset_thickening (by positivity) C ⟨hx.1, ha⟩)
  obtain ⟨Ma, hMa⟩ := hQc.exists_bound_of_continuousOn
    (fun x hx => (hac x hx.1).continuousWithinAt)
  set u : E2 → ℝ := fun x => (|b x| + 2) / a x
  have huc : ContinuousOn u Q := by
    intro x hx
    exact (((hbc x (hSW hx.1)).abs.add continuousAt_const).div (hac x hx.1)
      (haQ x hx)).continuousWithinAt
  have hMa0 : 0 < |Ma| + 1 := by positivity
  obtain ⟨G, hGs, hGu⟩ := exists_smooth_near hQc huc (one_div_pos.mpr hMa0)
  have hGa : ∀ x ∈ Q, |b x| + 1 ≤ G x * a x := by
    intro x hx
    have hax := haQ x hx
    have hua : u x * a x = |b x| + 2 := by simp only [u]; field_simp
    have h1 : |(G x - u x) * a x| ≤ 1 := by
      rw [abs_mul]
      have hb1 := (hGu x hx).le
      have hb2 : |a x| ≤ |Ma| := (Real.norm_eq_abs _ ▸ hMa x hx).trans (le_abs_self _)
      calc |G x - u x| * |a x| ≤ 1 / (|Ma| + 1) * |Ma| :=
            mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
        _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hMa0]; linarith
    have : G x * a x = u x * a x + (G x - u x) * a x := by ring
    rw [this, hua]
    linarith [neg_abs_le ((G x - u x) * a x)]
  set γ : E2 → ℝ := fun x => χ x * G x * J x
  have hγs : ContDiff ℝ (⊤ : ℕ∞) γ := ((contDiff_const.sub hω₀s).mul hGs).mul hJs
  have hγS : ∀ z ∈ S, γ z = 0 := fun z hz => by simp only [γ]; rw [hz.2, mul_zero]
  have hS0 : volume S = 0 := volume_regular_zero_set hJ1 hK (fun x _ hx => hreg x hx)
  obtain ⟨βB, hβBs, hβBv, hβBg, hβBd, -⟩ :=
    exists_localized hSc hS0 hγs hγS hp0 hp (ENNReal.half_pos hε.ne') one_pos
  have hβBd' : ∀ x, DifferentiableAt ℝ βB x := fun x => hβBs.differentiable (by simp) x
  have hγd : ∀ x ∈ S, fderiv ℝ γ x = (χ x * G x) • fderiv ℝ J x := by
    intro x hx
    have hcd : DifferentiableAt ℝ (fun y => χ y * G y) x :=
      (((contDiff_const.sub hω₀s).mul hGs).differentiable (by simp)) x
    have hJd : DifferentiableAt ℝ J x := hJs.differentiable (by simp) x
    have := fderiv_mul (c := fun y => χ y * G y) (d := J) hcd hJd
    have hJx : J x = 0 := hx.2
    rw [show γ = (fun y => χ y * G y) * J from rfl, this, hJx, zero_smul, add_zero]
  -- the final function
  refine ⟨fun x => f x + βA x + βB x, (hf.add hβAs).add hβBs, ?_, ?_, ?_⟩
  · have heq : (fun x => f x + βA x + βB x - f x) = βA + βB := by
      funext x; simp only [Pi.add_apply]; ring
    rw [heq]
    calc eLpNorm (βA + βB) p volume ≤ eLpNorm βA p volume + eLpNorm βB p volume :=
          eLpNorm_add_le hβAs.continuous.aestronglyMeasurable
            hβBs.continuous.aestronglyMeasurable hp1
      _ ≤ ε / 2 + ε / 2 := add_le_add hβAv hβBv
      _ = ε := ENNReal.add_halves ε
  · have heq : (fun x => fderiv ℝ (fun x => f x + βA x + βB x) x - fderiv ℝ f x) =
        (fun x => fderiv ℝ βA x) + fun x => fderiv ℝ βB x := by
      funext x
      rw [fderiv_fun_add (show DifferentiableAt ℝ (fun y => f y + βA y) x from (hfd x).add (hβAd' x)) (hβBd' x), fderiv_fun_add (hfd x) (hβAd' x)]
      simp only [Pi.add_apply]; abel
    rw [heq]
    calc eLpNorm ((fun x => fderiv ℝ βA x) + fun x => fderiv ℝ βB x) p volume
        ≤ eLpNorm (fun x => fderiv ℝ βA x) p volume +
            eLpNorm (fun x => fderiv ℝ βB x) p volume :=
          eLpNorm_add_le (ε := E2 →L[ℝ] ℝ) (hβAs.continuous_fderiv (by simp)).aestronglyMeasurable
            (hβBs.continuous_fderiv (by simp)).aestronglyMeasurable hp1
      _ ≤ ε / 2 + ε / 2 := add_le_add hβAg hβBg
      _ = ε := ENNReal.add_halves ε
  · intro x hxK hJx
    have hxS : x ∈ S := ⟨hxK, hJx⟩
    have hder : fderiv ℝ (fun x => f x + βA x + βB x) x (L x) = b x + χ x * G x * a x := by
      rw [fderiv_fun_add (show DifferentiableAt ℝ (fun y => f y + βA y) x from (hfd x).add (hβAd' x)) (hβBd' x), hβBd x hxS, hγd x hxS]
      simp only [b, hfAd, a, ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        smul_eq_mul]
      rw [fderiv_fun_add (hfd x) (hβAd' x)]
      simp only [ContinuousLinearMap.coe_add', Pi.add_apply]
    show 0 < fderiv ℝ (fun x => f x + βA x + βB x) x (L x)
    rw [hder]
    have hχ01 : 0 ≤ χ x ∧ χ x ≤ 1 := by
      simp only [χ]; constructor <;> linarith [(hω₀01 x).1, (hω₀01 x).2]
    by_cases hxT : x ∈ thickening (r / 2) C
    · have hχ0 : χ x = 0 := by simp only [χ]; rw [hω₀1 x hxT, sub_self]
      have hxV : x ∈ V := hδ₀V (thickening_subset_cthickening_of_le
        (by linarith) C hxT)
      rw [hχ0, zero_mul, zero_mul, add_zero]
      exact hxV.2
    · have hxQ : x ∈ Q := ⟨hxS, hxT⟩
      have hGax := hGa x hxQ
      by_cases hxV : x ∈ V
      · have hbx : 0 < b x := hxV.2
        have : 0 ≤ χ x * G x * a x := by
          rw [mul_assoc]; exact mul_nonneg hχ01.1 (by linarith [abs_nonneg (b x)])
        linarith
      · have hω0 : ω₀ x = 0 := by
          by_contra hne; exact hxV (hδ₀V (hω₀supp x hne))
        have hχ1 : χ x = 1 := by simp only [χ]; rw [hω0, sub_zero]
        rw [hχ1, one_mul]
        linarith [neg_abs_le (b x)]

end

end BenBelgacemBennequin
