import BenBelgacemBennequin.GEStatement
import BenBelgacemBennequin.MeshJacobian

/-!
# Immersions `g ⊕ h` (Lemmas `conservimm` and `selectionchampsvecteurs`)

For `g : ℝ² → ℝ` and `h : ℝ² → ℝ²`, the assembly `g ⊕ h` is an immersion at `x`
when `Ker ∇g(x) ∩ Ker ∇h(x) = 0` (`ImmPairAt`).

* `exists_immersion_constant`: on a compact set, a quantitative lower bound;
* `immPairAt_of_fderiv_close` (Lemma `conservimm`): the immersion property
  survives a `C¹`-small perturbation of `h`;
* `kerField` (Lemma `selectionchampsvecteurs`): an explicit kernel field `L` with
  `∇h(x) L(x) = 0` and `∇g(x) L(x) = 1` on the singular set, continuous on an open
  set containing it;
* `immPairAt_of_pos_kerField`: the immersion test used in Steps 3 and 3.3.
-/

namespace BenBelgacemBennequin

open Set Filter Topology

noncomputable section

/-- `g ⊕ h` is an immersion at `x`. -/
def ImmPairAt (g : E2 → ℝ) (h : E2 → E2) (x : E2) : Prop :=
  ∀ v : E2, fderiv ℝ g x v = 0 → fderiv ℝ h x v = 0 → v = 0

theorem basisVector_apply (i j : Fin 2) : basisVector i j = if j = i then 1 else 0 := by
  simp [basisVector]

/-- The determinant of a linear map of the plane in the standard basis. -/
def det22 (A : E2 →L[ℝ] E2) : ℝ :=
  A (basisVector 0) 0 * A (basisVector 1) 1 - A (basisVector 0) 1 * A (basisVector 1) 0

theorem linearMap_det_eq_det22 (A : E2 →L[ℝ] E2) :
    LinearMap.det (A : E2 →ₗ[ℝ] E2) = det22 A := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, det22, basisVector, EuclideanSpace.basisFun_apply]
  ring

theorem planeJac_eq_det22 (h : E2 → E2) (x : E2) :
    planeJac h x = det22 (fderiv ℝ h x) :=
  linearMap_det_eq_det22 _

/-- A vector in the kernel of a linear form on the plane. -/
def perpVec (ℓ : E2 →L[ℝ] ℝ) : E2 :=
  ℓ (basisVector 1) • basisVector 0 - ℓ (basisVector 0) • basisVector 1

theorem apply_perpVec (ℓ : E2 →L[ℝ] ℝ) : ℓ (perpVec ℓ) = 0 := by
  simp only [perpVec, map_sub, map_smul, smul_eq_mul]; ring

theorem linear_form_expansion (ℓ : E2 →L[ℝ] ℝ) (v : E2) :
    ℓ v = v 0 * ℓ (basisVector 0) + v 1 * ℓ (basisVector 1) := by
  conv_lhs => rw [plane_vector_expansion v]
  simp [map_add, map_smul, smul_eq_mul]

theorem perpVec_eq_zero_iff (ℓ : E2 →L[ℝ] ℝ) : perpVec ℓ = 0 ↔ ℓ = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun w : E2 => w 0) h
    have h1 := congrArg (fun w : E2 => w 1) h
    simp [perpVec, basisVector_apply] at h0 h1
    ext v
    rw [linear_form_expansion, h0, h1]; simp
  · rintro rfl; simp [perpVec]

/-- Coordinate forms of a linear map of the plane. -/
def rowForm (A : E2 →L[ℝ] E2) (i : Fin 2) : E2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).comp A

@[simp] theorem rowForm_apply (A : E2 →L[ℝ] E2) (i : Fin 2) (v : E2) :
    rowForm A i v = A v i := rfl

theorem eq_zero_of_rowForm (A : E2 →L[ℝ] E2) {v : E2}
    (h0 : rowForm A 0 v = 0) (h1 : rowForm A 1 v = 0) : A v = 0 := by
  apply WithLp.ofLp_injective 2
  funext i; fin_cases i
  · simpa using h0
  · simpa using h1

theorem rowForm_eq_zero (A : E2 →L[ℝ] E2) (hA : rowForm A 0 = 0) (hB : rowForm A 1 = 0) :
    A = 0 := by
  ext v : 1
  exact eq_zero_of_rowForm A (by rw [hA]; rfl) (by rw [hB]; rfl)

/-- On the singular set, both row kernels lie in the kernel. -/
theorem apply_perpVec_rowForm {A : E2 →L[ℝ] E2} (hdet : det22 A = 0) (i : Fin 2) :
    A (perpVec (rowForm A i)) = 0 := by
  have key : ∀ j, A (perpVec (rowForm A i)) j =
      A (basisVector 1) i * A (basisVector 0) j - A (basisVector 0) i * A (basisVector 1) j := by
    intro j; simp [perpVec, map_sub, map_smul]
  simp only [det22] at hdet
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · apply eq_zero_of_rowForm
    · rw [rowForm_apply, key]; ring
    · rw [rowForm_apply, key]; linarith
  · apply eq_zero_of_rowForm
    · rw [rowForm_apply, key]; linarith
    · rw [rowForm_apply, key]; ring

/-- A linear map of the plane with nonzero determinant is injective. -/
theorem eq_zero_of_det22_ne_zero {A : E2 →L[ℝ] E2} (hdet : det22 A ≠ 0) {v : E2}
    (hv : A v = 0) : v = 0 := by
  have h0 := congrArg (fun w : E2 => w 0) hv
  have h1 := congrArg (fun w : E2 => w 1) hv
  have e0 : A v 0 = v 0 * A (basisVector 0) 0 + v 1 * A (basisVector 1) 0 :=
    linear_form_expansion (rowForm A 0) v
  have e1 : A v 1 = v 0 * A (basisVector 0) 1 + v 1 * A (basisVector 1) 1 :=
    linear_form_expansion (rowForm A 1) v
  simp only [PiLp.zero_apply] at h0 h1
  rw [h0] at e0; rw [h1] at e1
  have hx0 : v 0 * det22 A = 0 := by
    simp only [det22]
    linear_combination (-A (basisVector 1) 1) * e0 + A (basisVector 1) 0 * e1
  have hx1 : v 1 * det22 A = 0 := by
    simp only [det22]
    linear_combination (-A (basisVector 0) 0) * e1 + A (basisVector 0) 1 * e0
  rw [plane_vector_expansion v, (mul_eq_zero.mp hx0).resolve_right hdet,
    (mul_eq_zero.mp hx1).resolve_right hdet]
  simp

/-! ### The kernel field -/

/-- Unnormalised kernel vector `(∇g w₀) w₀ + (∇g w₁) w₁`. -/
def kerVec (G : E2 →L[ℝ] ℝ) (A : E2 →L[ℝ] E2) : E2 :=
  G (perpVec (rowForm A 0)) • perpVec (rowForm A 0) +
    G (perpVec (rowForm A 1)) • perpVec (rowForm A 1)

/-- Normalised kernel vector. -/
def kerVecN (G : E2 →L[ℝ] ℝ) (A : E2 →L[ℝ] E2) : E2 :=
  (G (kerVec G A))⁻¹ • kerVec G A

theorem apply_kerVec {G : E2 →L[ℝ] ℝ} {A : E2 →L[ℝ] E2} (hdet : det22 A = 0) :
    A (kerVec G A) = 0 := by
  simp [kerVec, apply_perpVec_rowForm hdet]

theorem G_kerVec (G : E2 →L[ℝ] ℝ) (A : E2 →L[ℝ] E2) :
    G (kerVec G A) = G (perpVec (rowForm A 0)) ^ 2 + G (perpVec (rowForm A 1)) ^ 2 := by
  simp [kerVec, sq]

/-- Pointwise immersion condition for linear data. -/
def ImmLin (G : E2 →L[ℝ] ℝ) (A : E2 →L[ℝ] E2) : Prop :=
  ∀ v : E2, G v = 0 → A v = 0 → v = 0

theorem G_kerVec_pos {G : E2 →L[ℝ] ℝ} {A : E2 →L[ℝ] E2} (hI : ImmLin G A)
    (hdet : det22 A = 0) : 0 < G (kerVec G A) := by
  rw [G_kerVec]
  have hA : A ≠ 0 := by
    intro hA0
    have := hI (perpVec G) (apply_perpVec G) (by simp [hA0])
    rw [perpVec_eq_zero_iff] at this
    subst this
    have := hI (basisVector 0) (by simp) (by simp [hA0])
    have h := congrArg (fun w : E2 => w 0) this
    simp [basisVector_apply] at h
  have : ∃ i, rowForm A i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA (rowForm_eq_zero A (hc 0) (hc 1))
  obtain ⟨i, hi⟩ := this
  have hw : perpVec (rowForm A i) ≠ 0 := (perpVec_eq_zero_iff _).not.mpr hi
  have hG : G (perpVec (rowForm A i)) ≠ 0 := fun h0 =>
    hw (hI _ h0 (apply_perpVec_rowForm hdet i))
  fin_cases i
  · have := pow_pos (abs_pos.mpr hG) 2
    rw [sq_abs] at this
    positivity
  · have := pow_pos (abs_pos.mpr hG) 2
    rw [sq_abs] at this
    positivity

theorem kerVecN_spec {G : E2 →L[ℝ] ℝ} {A : E2 →L[ℝ] E2} (hI : ImmLin G A)
    (hdet : det22 A = 0) :
    A (kerVecN G A) = 0 ∧ G (kerVecN G A) = 1 ∧ kerVecN G A ≠ 0 := by
  have hpos := G_kerVec_pos hI hdet
  refine ⟨?_, ?_, ?_⟩
  · simp [kerVecN, apply_kerVec hdet]
  · simp [kerVecN, hpos.ne']
  · intro h0
    have : G (kerVecN G A) = 0 := by rw [h0, map_zero]
    simp [kerVecN, hpos.ne'] at this

/-- On the singular set the kernel is the line spanned by the kernel field. -/
theorem eq_smul_kerVecN {G : E2 →L[ℝ] ℝ} {A : E2 →L[ℝ] E2} (hI : ImmLin G A)
    (hdet : det22 A = 0) {u : E2} (hu : A u = 0) : u = G u • kerVecN G A := by
  obtain ⟨hA, hG, -⟩ := kerVecN_spec hI hdet
  have := hI (u - G u • kerVecN G A) (by simp [hG]) (by simp [hu, hA])
  exact sub_eq_zero.mp this

/-- **Step 3 test.** If `∇f(x) L(x) > 0` at the singular points, `f ⊕ h` is an
immersion. -/
theorem immLin_of_pos_kerVecN {G F : E2 →L[ℝ] ℝ} {A : E2 →L[ℝ] E2} (hI : ImmLin G A)
    (hF : det22 A = 0 → 0 < F (kerVecN G A)) : ImmLin F A := by
  intro v hFv hAv
  by_cases hdet : det22 A = 0
  · have hv := eq_smul_kerVecN hI hdet hAv
    have : G v * F (kerVecN G A) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hv, hFv]
    rcases mul_eq_zero.mp this with h | h
    · rw [hv, h, zero_smul]
    · exact absurd h (hF hdet).ne'
  · exact eq_zero_of_det22_ne_zero hdet hAv

/-! ### Continuity and the quantitative immersion bound -/

theorem continuous_perpVec : Continuous perpVec := by
  unfold perpVec
  fun_prop

theorem continuous_rowForm (i : Fin 2) : Continuous fun A : E2 →L[ℝ] E2 => rowForm A i := by
  unfold rowForm
  exact continuous_const.clm_comp continuous_id

theorem continuous_kerVec : Continuous fun p : (E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) =>
    kerVec p.1 p.2 := by
  unfold kerVec
  have h0 : Continuous fun p : (E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) => perpVec (rowForm p.2 0) :=
    continuous_perpVec.comp ((continuous_rowForm 0).comp continuous_snd)
  have h1 : Continuous fun p : (E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) => perpVec (rowForm p.2 1) :=
    continuous_perpVec.comp ((continuous_rowForm 1).comp continuous_snd)
  exact ((continuous_fst.clm_apply h0).smul h0).add ((continuous_fst.clm_apply h1).smul h1)

theorem continuousAt_kerVecN {p : (E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2)}
    (hp : p.1 (kerVec p.1 p.2) ≠ 0) :
    ContinuousAt (fun q : (E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) => kerVecN q.1 q.2) p := by
  unfold kerVecN
  have hk := continuous_kerVec
  have hG : Continuous fun q : (E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) => q.1 (kerVec q.1 q.2) :=
    continuous_fst.clm_apply hk
  exact (hG.continuousAt.inv₀ hp).smul hk.continuousAt

/-- **Quantitative immersion bound** on a compact set. -/
theorem exists_immLin_constant {K : Set E2} (hK : IsCompact K)
    {G : E2 → E2 →L[ℝ] ℝ} {A : E2 → E2 →L[ℝ] E2} (hGc : Continuous G) (hAc : Continuous A)
    (hI : ∀ x ∈ K, ImmLin (G x) (A x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E2, c * ‖v‖ ≤ |G x v| + ‖A x v‖ := by
  set Φ : E2 × E2 → ℝ := fun q => |G q.1 q.2| + ‖A q.1 q.2‖
  have hΦ : Continuous Φ :=
    ((hGc.comp continuous_fst).clm_apply continuous_snd).abs.add
      ((hAc.comp continuous_fst).clm_apply continuous_snd).norm
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : E2) 1) := hK.prod (isCompact_sphere 0 1)
  rcases (K ×ˢ Metric.sphere (0 : E2) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have : (x, ‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : E2) 1 :=
        ⟨hx, by simp [norm_smul, norm_ne_zero_iff.mpr hv]⟩
      rw [he] at this; exact absurd this (Set.notMem_empty _)
  obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne hΦ.continuousOn
  have hqpos : 0 < Φ q := by
    have hq2 : q.2 ≠ 0 := by
      intro h0; have := hq.2; rw [h0] at this; simp at this
    by_contra hle
    push Not at hle
    have hn1 : 0 ≤ |G q.1 q.2| := abs_nonneg _
    have hn2 : 0 ≤ ‖A q.1 q.2‖ := norm_nonneg _
    have hle' : |G q.1 q.2| + ‖A q.1 q.2‖ ≤ 0 := hle
    have hg : G q.1 q.2 = 0 := abs_eq_zero.mp (by linarith)
    have ha : A q.1 q.2 = 0 := norm_eq_zero.mp (by linarith)
    exact hq2 (hI q.1 hq.1 q.2 hg ha)
  refine ⟨Φ q, hqpos, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : (x, ‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : E2) 1 :=
      ⟨hx, by simp [norm_smul, hnv.ne']⟩
    have h : Φ q ≤ Φ (x, ‖v‖⁻¹ • v) := hmin hmem
    simp only [Φ, map_smul, smul_eq_mul, norm_smul, abs_mul, Real.norm_eq_abs,
      abs_inv, abs_norm] at h ⊢
    have : ‖v‖ * (‖v‖⁻¹ * |G x v| + ‖v‖⁻¹ * ‖A x v‖) = |G x v| + ‖A x v‖ := by
      field_simp
    calc Φ q * ‖v‖ ≤ (‖v‖⁻¹ * |G x v| + ‖v‖⁻¹ * ‖A x v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right h hnv.le
      _ = |G x v| + ‖A x v‖ := by rw [mul_comm]; exact this

/-- **Lemma `conservimm`.** A perturbation of `A` smaller than the immersion
constant keeps the immersion property. -/
theorem immLin_of_close {G : E2 →L[ℝ] ℝ} {A A' : E2 →L[ℝ] E2} {c : ℝ}
    (hc : ∀ v : E2, c * ‖v‖ ≤ |G v| + ‖A v‖) (hclose : ‖A' - A‖ < c) : ImmLin G A' := by
  intro v hG hA'
  by_contra hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 := hc v
  rw [hG, abs_zero, zero_add] at h1
  have h2 : ‖A v‖ ≤ ‖A' - A‖ * ‖v‖ := by
    have : A v = -((A' - A) v) := by simp [hA']
    rw [this, norm_neg]; exact (A' - A).le_opNorm v
  have : c * ‖v‖ < c * ‖v‖ := by
    calc c * ‖v‖ ≤ ‖A' - A‖ * ‖v‖ := h1.trans h2
      _ < c * ‖v‖ := mul_lt_mul_of_pos_right hclose hnv
  exact lt_irrefl _ this

theorem immPairAt_iff (g : E2 → ℝ) (h : E2 → E2) (x : E2) :
    ImmPairAt g h x ↔ ImmLin (fderiv ℝ g x) (fderiv ℝ h x) := Iff.rfl

end

end BenBelgacemBennequin
