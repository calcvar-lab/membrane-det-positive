/-
Formalisation de : O. Anza Hafsa, J.-P. Mandallena,
"Relaxation and 3D-2D passage with determinant type constraints" (arXiv:0901.3688v3).

Lemme 3.12, recollement : `Ψ = ψ + Σ_j φ_j` sur un maillage régulier.

* `lamSum_eq_on_interior` : sur `int V_j`, `Σ_l φ_l = φ_j` ;
* `isAffRegC_add_lamSum` : `Ψ ∈ Aff^reg_c` (sur le maillage raffiné) ;
* `locInjOn_add_lamSum` : `Ψ` est localement injective là où `ψ` l'est.
-/
import Det3D2D.Section3.LamData

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec3

variable {N : ℕ} {vert : Fin N → Fin 3 → Sp 2}

/-- `Σ_j φ_j`. -/
noncomputable def lamSum (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3)
    (t : Fin N → ℝ) (n k : ℕ) (d₀ : ℝ) (x : Sp 2) : Tgt 3 :=
  ∑ j, lamPhi (hM.nondeg j) (a j) (b j) (t j) n k d₀ x

/-- Les hypothèses sur les paramètres. -/
structure LamParams (t : Fin N → ℝ) (n k : ℕ) (d₀ : ℝ) : Prop where
  t0 : ∀ j, 0 ≤ t j
  t1 : ∀ j, t j ≤ 1
  hn : n ≠ 0
  hk : 0 < k
  hd₀ : 0 < d₀
  hkd : 4 / (k : ℝ) ≤ d₀

lemma not_mem_interior_of_ne (hM : IsRegularMesh vert) {j l : Fin N} (hjl : j ≠ l) {x : Sp 2}
    (hx : x ∈ interior (closedTri (vert j))) : x ∉ interior (closedTri (vert l)) :=
  fun hx' => Set.disjoint_left.1 (hM.disjoint hjl) hx hx'

lemma lamSum_eq_on_interior (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3)
    {t : Fin N → ℝ} {n k : ℕ} {d₀ : ℝ} (hP : LamParams t n k d₀) {j : Fin N} {x : Sp 2}
    (hx : x ∈ interior (closedTri (vert j))) :
    lamSum hM a b t n k d₀ x = lamPhi (hM.nondeg j) (a j) (b j) (t j) n k d₀ x := by
  rw [lamSum, Finset.sum_eq_single j]
  · intro l _ hlj
    exact lamPhi_eq_zero_of_not_mem _ _ _ (hP.t0 l) (hP.t1 l) n hP.hk hP.hd₀ hP.hkd
      (not_mem_interior_of_ne hM (Ne.symm hlj) hx)
  · simp

/-- L'ouvert où toutes les `φ_l` sont nulles. -/
def lamZeroSet (hM : IsRegularMesh vert) (d₀ : ℝ) : Set (Sp 2) :=
  ⋂ l, {y | refRho (triInv (hM.nondeg l) y) < d₀ / 2}

lemma isOpen_lamZeroSet (hM : IsRegularMesh vert) (d₀ : ℝ) : IsOpen (lamZeroSet hM d₀) :=
  isOpen_iInter_of_finite fun _ =>
    isOpen_lt (lipschitzWith_refRho.continuous.comp (continuous_triInv _)) continuous_const

lemma mem_lamZeroSet (hM : IsRegularMesh vert) {d₀ : ℝ} (hd₀ : 0 < d₀) {x : Sp 2}
    (hx : ∀ l, x ∉ interior (closedTri (vert l))) : x ∈ lamZeroSet hM d₀ :=
  mem_iInter.2 fun l => by
    have := refRho_triInv_nonpos (hM.nondeg l) (hx l)
    show refRho _ < d₀ / 2
    linarith

lemma lamSum_eq_zero (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3)
    {t : Fin N → ℝ} {n k : ℕ} {d₀ : ℝ} (hP : LamParams t n k d₀) {x : Sp 2}
    (hx : x ∈ lamZeroSet hM d₀) : lamSum hM a b t n k d₀ x = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  exact lamPhi_eq_zero _ _ _ (hP.t0 l) (hP.t1 l) n hP.hk hP.hkd (mem_iInter.1 hx l)

/-- La constante de Lipschitz de `Σ φ_j`. -/
noncomputable def lamSumK (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3) : ℝ≥0 :=
  ∑ j, lamK (hM.nondeg j) (a j) (b j)

lemma lipschitzWith_lamSum (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3)
    {t : Fin N → ℝ} {n k : ℕ} {d₀ : ℝ} (hP : LamParams t n k d₀) :
    LipschitzWith (lamSumK hM a b) (lamSum hM a b t n k d₀) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, lamSum, lamSum, ← Finset.sum_sub_distrib, lamSumK, NNReal.coe_sum,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← dist_eq_norm]
  exact (lipschitzWith_lamPhi _ _ _ (hP.t0 j) (hP.t1 j) hP.hn hP.hk d₀).dist_le_mul x y

lemma norm_lamSum_le (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3)
    {t : Fin N → ℝ} {n k : ℕ} {d₀ : ℝ} (hP : LamParams t n k d₀) (x : Sp 2) :
    ‖lamSum hM a b t n k d₀ x‖ ≤ (∑ j, ‖b j‖) / n := by
  rw [lamSum, Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    norm_lamPhi_le _ _ _ (hP.t0 j) (hP.t1 j) n k d₀ x)

/-! ### `Ψ ∈ Aff^reg_c` -/

theorem isAffRegC_add_lamSum (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3)
    {t : Fin N → ℝ} {n k : ℕ} {d₀ : ℝ} (hP : LamParams t n k d₀) {ψ : Sp 2 → Tgt 3}
    (hψc : Continuous ψ)
    (hψaff : ∀ j, ∃ (c : Tgt 3) (L : Mat 3 2), ∀ x ∈ interior (closedTri (vert j)), ψ x = c + L x)
    (hψ0 : ∀ x ∉ ⋃ j, closedTri (vert j), ψ x = 0) :
    IsAffRegC (ψ + lamSum hM a b t n k d₀) := by
  have hk := hP.hk
  refine ⟨hψc.add (lipschitzWith_lamSum hM a b hP).continuous, _, _, isRegularMesh_refine hM hk,
    fun i => ?_, fun x hx => ?_⟩
  · set q := (Fintype.equivFin (Fin N × RefIdx k)).symm i
    obtain ⟨j, p⟩ := q
    obtain ⟨c, L, hcL⟩ := hψaff j
    obtain ⟨c', Λ, hφ⟩ := lamPhi_affine_on (hM.nondeg j) (a j) (b j) (t j) n hk d₀ p
    refine ⟨c + c' • b j, L + Λ.smulRight (b j), fun x hx => ?_⟩
    have hxT : x ∈ closedTri (refVert (vert j) k p) := interior_subset hx
    have hxV : x ∈ interior (closedTri (vert j)) :=
      interior_mono (closedTri_refVert_subset _ hk p) hx
    simp only [Pi.add_apply]
    rw [hcL x hxV, lamSum_eq_on_interior hM a b hP hxV, hφ x hxT]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, add_smul]
    abel
  · rw [iUnion_refMesh vert hk] at hx
    have hx' : ∀ l, x ∉ interior (closedTri (vert l)) := fun l h =>
      hx (mem_iUnion.2 ⟨l, interior_subset h⟩)
    simp only [Pi.add_apply]
    rw [hψ0 x hx, lamSum_eq_zero hM a b hP (mem_lamZeroSet hM hP.hd₀ hx'), add_zero]

/-! ### Injectivité locale -/

theorem locInjOn_add_lamSum (hM : IsRegularMesh vert) (a : Fin N → Sp 2) (b : Fin N → V3)
    {t : Fin N → ℝ} {n k : ℕ} {d₀ : ℝ} (hP : LamParams t n k d₀) {ψ : Sp 2 → Tgt 3}
    (c : Fin N → Tgt 3) (ξ : Fin N → M32)
    (hcξ : ∀ j, ∀ x ∈ interior (closedTri (vert j)), ψ x = c j + ξ j x)
    (hdata : ∀ j, b j = 0 ∨ (wedge (ξ j) ≠ 0 ∧ wedge (ξ j) ⬝ᵥ b j ≠ 0))
    {E : Set (Sp 2)} (hψ : LocInjOn ψ E) : LocInjOn (ψ + lamSum hM a b t n k d₀) E := by
  intro x hxE
  obtain ⟨ρ, hρ, hinj⟩ := hψ x hxE
  by_cases hint : ∃ j, x ∈ interior (closedTri (vert j))
  · obtain ⟨j, hj⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hj
    have heq : ∀ y ∈ Metric.ball x r, (ψ + lamSum hM a b t n k d₀) y =
        c j + ξ j y + sInterp (1 / (k : ℝ)) (lamG n (t j) d₀ (lamU (vert j) (a j)))
          (triInv (hM.nondeg j) y) • b j := by
      intro y hy
      simp only [Pi.add_apply]
      rw [hcξ j y (hball hy), lamSum_eq_on_interior hM a b hP (hball hy), lamPhi]
    rcases hdata j with hb | ⟨hw, hwb⟩
    · refine ⟨min ρ r, lt_min hρ hr, fun y hy y' hy' hyy => ?_⟩
      have hy1 := Metric.ball_subset_ball (min_le_left ρ r) hy
      have hy1' := Metric.ball_subset_ball (min_le_left ρ r) hy'
      have hy2 := Metric.ball_subset_ball (min_le_right ρ r) hy
      have hy2' := Metric.ball_subset_ball (min_le_right ρ r) hy'
      rw [heq y hy2, heq y' hy2', hb, smul_zero, smul_zero, add_zero, add_zero,
        ← hcξ j y (hball hy2), ← hcξ j y' (hball hy2')] at hyy
      exact hinj hy1 hy1' hyy
    · refine ⟨r, hr, fun y hy y' hy' hyy => ?_⟩
      rw [heq y hy, heq y' hy'] at hyy
      exact injective_affine_add_smul hw (Or.inr hwb) (c j)
        (fun z => sInterp (1 / (k : ℝ)) (lamG n (t j) d₀ (lamU (vert j) (a j)))
          (triInv (hM.nondeg j) z)) hyy
  · push Not at hint
    have hU := (isOpen_lamZeroSet hM d₀).mem_nhds (mem_lamZeroSet hM hP.hd₀ hint)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨min ρ r, lt_min hρ hr, fun y hy y' hy' hyy => ?_⟩
    have hy2 := hball (Metric.ball_subset_ball (min_le_right ρ r) hy)
    have hy2' := hball (Metric.ball_subset_ball (min_le_right ρ r) hy')
    simp only [Pi.add_apply] at hyy
    rw [lamSum_eq_zero hM a b hP hy2, lamSum_eq_zero hM a b hP hy2', add_zero, add_zero] at hyy
    exact hinj (Metric.ball_subset_ball (min_le_left ρ r) hy)
      (Metric.ball_subset_ball (min_le_left ρ r) hy') hyy

end Sec3

end Det3D2D
