import BenBelgacemBennequin.IntroConvexLsc
import Homogenization.RankOne

/-!
# Finite quasiconvex integrands are rank-one convex

This adapts the affine-cell-envelope proof in Homogenization and the unit-cell convention
recorded in Relaxation-rank.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- Every affine-cell corrector on the unit cube is a Lipschitz zero-boundary test. -/
theorem mem_W1inf0_of_mem_Aff0 {φ : Sp N → Tgt m}
    (hφ : φ ∈ (Homogenization.Aff0 (unitCube N) : Set (Sp N → Tgt m))) :
    φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) := by
  rcases hφ with ⟨⟨K, hK⟩, hzero, _⟩
  exact ⟨⟨K, hK⟩, hzero⟩

/-- A quasiconvex integrand lies below its affine cell envelope on the article's open unit cube. -/
theorem le_ZW_of_isQuasiconvex {W : Mat m N → ℝ≥0∞} (hW : IsQuasiconvex W) (F : Mat m N) :
    W F ≤ ZW W F := by
  apply le_iInf₂
  intro φ hφ
  exact hW F φ (mem_W1inf0_of_mem_Aff0 hφ)

/-- The zero corrector shows that the affine cell envelope lies below the integrand. -/
theorem ZW_le_of_isQuasiconvex_domain {W : Mat m N → ℝ≥0∞} (F : Mat m N) :
    ZW W F ≤ W F := by
  have hUo : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center N]
    exact isOpen_cube 1 _
  have hvol : volume (unitCube N) = 1 := by
    rw [unitCube_eq_cube_one_center N, volume_cube]
    simp
  refine (iInf₂_le (0 : Sp N → Tgt m) (zero_mem_Aff0 hUo)).trans ?_
  rw [show (fun y : Sp N => W (F + fderiv ℝ (0 : Sp N → Tgt m) y)) = fun _ => W F by
    funext y; simp]
  rw [setLIntegral_const, hvol]
  simp

/-- A finite quasiconvex integrand agrees with the affine cell envelope `ZW`. -/
theorem ZW_eq_of_isQuasiconvex {W : Mat m N → ℝ≥0∞} (hW : IsQuasiconvex W) (F : Mat m N) :
    ZW W F = W F := le_antisymm (ZW_le_of_isQuasiconvex_domain F) (le_ZW_of_isQuasiconvex hW F)

/-- On a finite integrand, the open-cell envelope of the article agrees with Homogenization's
centered-cell envelope. This is the unit-cell identification used in Relaxation-rank. -/
theorem ZW_eq_Zaff {W : Mat m N → ℝ≥0∞} (F : Mat m N) : ZW W F = Homogenization.Zaff W F := by
  have hUo : IsOpen (unitCube N) := by
    rw [unitCube_eq_cube_one_center N]
    exact isOpen_cube 1 _
  have hUb : Bornology.IsBounded (unitCube N) :=
    (Metric.isBounded_Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1)).subset
      fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le,
        fun i => (hy i (mem_univ i)).2.le⟩
  have hne : (unitCube N).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    intro i _
    constructor <;> norm_num
  have hfront : volume (frontier (unitCube N)) = 0 := by
    rw [unitCube_eq_cube_one_center N]
    exact volume_frontier_cube 1 _
  have hvol : volume (unitCube N) = 1 := by
    rw [unitCube_eq_cube_one_center N, volume_cube]
    simp
  have h := Homogenization.aff0_domainIndependence W hUo hUb hne hfront F
  calc
    ZW W F = (volume (unitCube N))⁻¹ *
        Homogenization.Yt (fun _ => W) (unitCube N) F := by
          simp [ZW, Homogenization.Yt, hvol]
    _ = Homogenization.Zaff W F := h

/-- The finite quasiconvexity theorem of the introduction. -/
theorem quasiconvex_finite_imp_rankOneConvex_proof :
    quasiconvex_finite_imp_rankOneConvex := by
  intro m N W _hWm hfinite hqc
  have hEq : ∀ F : Mat m N, ZW W F = W F := fun F => ZW_eq_of_isQuasiconvex hqc F
  have hEqZ : Homogenization.Zaff W = W := by
    funext F
    rw [← ZW_eq_Zaff F, hEq F]
  have hdom : Homogenization.dom (Homogenization.Zaff W) = Set.univ := by
    rw [hEqZ]
    ext F
    simp [Homogenization.dom, lt_top_iff_ne_top, hfinite F]
  have hR : Homogenization.RankOneConvexOn Set.univ (Homogenization.Zaff W) := by
    have h := Homogenization.Zaff_rankOneConvexOn W
    simpa [hdom] using h
  intro F a b t ht0 ht1
  have weighted_self (x : ℝ≥0∞) :
      x ≤ ENNReal.ofReal t * x + ENNReal.ofReal (1 - t) * x := by
    have hc : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ t) (by linarith : 0 ≤ 1 - t)]
      norm_num
    rw [← add_mul, hc, one_mul]
  by_cases ha : a = 0
  · subst a
    simpa [rankOne] using weighted_self (W F)
  by_cases hb : b = 0
  · subst b
    simpa [rankOne] using weighted_self (W F)
  let bv : Sp N := fun j => b (Pi.single j 1)
  have hbv : bv ≠ 0 := by
    intro hz
    apply hb
    ext x
    have hx : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Sp N) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hzj : ∀ j, b (Pi.single j 1) = 0 := by
      intro j
      have := congrFun hz j
      simpa [bv] using this
    have hbx : b x = 0 := by
      rw [hx]
      simp [map_sum, hzj]
    exact hbx
  let ν : Sp N := ‖bv‖⁻¹ • bv
  have hν : ‖ν‖ = 1 := by
    change ‖‖bv‖⁻¹ • bv‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hbv)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hbv)
  have hscale : ‖bv‖ • ν = bv := by
    change ‖bv‖ • (‖bv‖⁻¹ • bv) = bv
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hbv), one_smul]
  have hrank0 : rankOne a b = Homogenization.rankOne a bv := by
    symm
    exact Homogenization.rankOne_eq_smulRight a bv b (by intro j; rfl)
  have hcoeff : ∀ j, (‖bv‖⁻¹ • b) (Pi.single j 1) = ν j := by
    intro j
    simp [ν, bv, smul_eq_mul]
  have hrank : rankOne a b = ‖bv‖ • Homogenization.rankOne a ν := by
    calc
      rankOne a b = b.smulRight a := rfl
      _ = ‖bv‖ • ((‖bv‖⁻¹ • b).smulRight a) := by
        ext x i
        change b x * a i = ‖bv‖ * ((‖bv‖⁻¹ * b x) * a i)
        field_simp [norm_ne_zero_iff.mpr hbv]
      _ = ‖bv‖ • Homogenization.rankOne a ν := by
        rw [← Homogenization.rankOne_eq_smulRight a ν (‖bv‖⁻¹ • b) hcoeff]
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have h := hR (F + (t : ℝ) • rankOne a b) (Set.mem_univ _) a ha ν hν
    (‖bv‖) t ht
  rw [hEqZ] at h
  have hD : ‖bv‖ • Homogenization.rankOne a ν = rankOne a b := by
    calc
      ‖bv‖ • Homogenization.rankOne a ν = Homogenization.rankOne a (‖bv‖ • ν) := by
        unfold Homogenization.rankOne
        apply (matCoordEquiv m N).injective
        funext ij
        simp [smul_eq_mul, mul_comm]
        ring
      _ = Homogenization.rankOne a bv := congrArg (Homogenization.rankOne a) hscale
      _ = rankOne a b := hrank0.symm
  have hplus : F + (t : ℝ) • rankOne a b +
      ((1 - t) * ‖bv‖) • Homogenization.rankOne a ν =
      F + rankOne a b := by
    calc
      _ = F + t • rankOne a b + (1 - t) • (‖bv‖ • Homogenization.rankOne a ν) := by
        rw [← smul_smul]
      _ = F + t • rankOne a b + (1 - t) • rankOne a b := by rw [hD]
      _ = _ := by module
  have hminus : F + (t : ℝ) • rankOne a b -
      (t * ‖bv‖) • Homogenization.rankOne a ν = F := by
    calc
      _ = F + t • rankOne a b - t • (‖bv‖ • Homogenization.rankOne a ν) := by
        rw [← smul_smul]
      _ = F + t • rankOne a b - t • rankOne a b := by rw [hD]
      _ = _ := by module
  rw [hplus, hminus] at h
  simpa [ENNReal.ofReal_one, mul_comm] using h

end

end BenBelgacemBennequin
