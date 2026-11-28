import BenBelgacemBennequin.IntroStatement

/-!
# The two Lipschitz-domain conventions

The library `BenBelgacemBennequin` uses `IsLipschitzDomainN` (local strict epigraph of a
Lipschitz function inside a cylinder), the library `Homogenization` uses `HasLipschitzBoundary`
(local strict subgraph of a Lipschitz function in a neighbourhood). The first implies the
second. Hence the main theorem only assumes `GoodDomain S`.
-/

namespace MembraneDetPos

open Homogenization Function
open scoped ENNReal NNReal

variable {N : ℕ} [NeZero N]

/-- The linear map exchanging the coordinates `0` and `i` and changing the sign of the new
coordinate `0`. -/
noncomputable def flip (i : Fin N) : Sp N →ₗ[ℝ] Sp N where
  toFun w j := if j = 0 then -w i else if j = i then w 0 else w j
  map_add' v w := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c w := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The inverse of `flip i`. -/
noncomputable def unflip (i : Fin N) : Sp N →ₗ[ℝ] Sp N where
  toFun z j := if j = i then -z 0 else if j = 0 then z i else z j
  map_add' v w := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c w := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma unflip_flip (i : Fin N) (w : Sp N) : unflip i (flip i w) = w := by
  funext j
  simp only [unflip, flip, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hji : j = i
  · subst hji
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [hj0]
  · by_cases hj0 : j = 0
    · subst hj0
      simp [hji, Ne.symm hji]
    · simp [hji, hj0]

lemma flip_unflip (i : Fin N) (z : Sp N) : flip i (unflip i z) = z := by
  funext j
  simp only [unflip, flip, LinearMap.coe_mk, AddHom.coe_mk]
  rcases eq_or_ne j 0 with hj0 | hj0
  · subst hj0; simp
  · rcases eq_or_ne j i with hji | hji
    · subst hji
      simp [hj0, Ne.symm hj0]
    · simp [hji, hj0]

/-- `flip i` as a continuous linear equivalence. -/
noncomputable def flipEquiv (i : Fin N) : Sp N ≃L[ℝ] Sp N :=
  (LinearEquiv.ofLinearMap (flip i) (unflip i)
    (LinearMap.ext fun z => flip_unflip i z)
    (LinearMap.ext fun w => unflip_flip i w)).toContinuousLinearEquiv

lemma flipEquiv_apply (i : Fin N) (w : Sp N) : flipEquiv i w = flip i w := rfl

lemma flipEquiv_symm_apply (i : Fin N) (z : Sp N) : (flipEquiv i).symm z = unflip i z := rfl

lemma flip_apply_zero (i : Fin N) (w : Sp N) : flip i w 0 = -w i := by
  simp [flip]

lemma unflip_update_zero (i : Fin N) (z : Sp N) :
    unflip i (update z 0 0) = update (unflip i z) i 0 := by
  funext j
  simp only [unflip, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hji : j = i
  · subst hji; simp
  · by_cases hj0 : j = 0
    · subst hj0
      have hi0 : i ≠ 0 := Ne.symm hji
      simp [hji, hi0]
    · simp [hji, hj0]

/-- A Lipschitz domain in the sense of `IsLipschitzDomainN` has Lipschitz boundary in the
sense of `HasLipschitzBoundary`. -/
theorem hasLipschitzBoundary_of_isLipschitzDomainN {Ω : Set (Sp N)}
    (hΩ : BenBelgacemBennequin.IsLipschitzDomainN Ω) : HasLipschitzBoundary Ω := by
  intro x hx
  obtain ⟨A, i, g, K, r, h, hr, hh, hgK, hgi, -, -, hmem⟩ := hΩ x hx
  let T : Sp N ≃L[ℝ] Sp N := A.trans (flipEquiv i)
  let g' : Sp N → ℝ := fun z => -g ((flipEquiv i).symm z)
  let U : Set (Sp N) :=
    {z | ‖update (A (z - x)) i 0‖ < r} ∩ {z | |A (z - x) i| < h}
  have hcont : Continuous fun z : Sp N => A (z - x) :=
    A.continuous.comp (continuous_id.sub continuous_const)
  have hU : U ∈ nhds x := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact IsOpen.inter
        (isOpen_lt (continuous_norm.comp (hcont.update i continuous_const)) continuous_const)
        (isOpen_lt (continuous_abs.comp ((continuous_apply i).comp hcont)) continuous_const)
    · simp [U, hr, hh]
  have hg'L : LipschitzWith (K * ‖((flipEquiv i).symm : Sp N →L[ℝ] Sp N)‖₊) g' :=
    (hgK.comp (flipEquiv i).symm.lipschitz).neg
  refine ⟨T, g', _, U, hU, hg'L, ?_, ?_⟩
  · intro z
    simp only [g', flipEquiv_symm_apply, unflip_update_zero, ← hgi]
  · intro y hy
    have hT : T (y - x) = flip i (A (y - x)) := rfl
    have hg'T : g' (T (y - x)) = -g (A (y - x)) := by
      simp only [g', hT, flipEquiv_symm_apply, unflip_flip]
    rw [hmem y hy.1 hy.2, hg'T, hT, flip_apply_zero, neg_lt_neg_iff]

end MembraneDetPos
