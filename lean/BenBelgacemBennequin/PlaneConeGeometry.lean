import BenBelgacemBennequin.VertexWindows

/-!
# Positive cones spanned by two plane vectors

`posCone u w = {α u + β w | α, β ≥ 0}`. When `det(u, w) ≠ 0`, Cramer's rule
describes it by two linear inequalities: it is closed, its frontier lies on
the two generating rays, and it contains thin sectors next to each
generating ray on the side of the other generator.
-/

namespace BenBelgacemBennequin

open Set
open scoped RealInnerProductSpace

noncomputable section

/-- Determinant of two plane vectors. -/
def det2 (u w : E2) : ℝ := u 0 * w 1 - u 1 * w 0

/-- The positive cone spanned by `u` and `w`. -/
def posCone (u w : E2) : Set E2 := {x | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • u + β • w}

/-- Cramer's rule. -/
theorem cramer {u w : E2} (hD : det2 u w ≠ 0) (x : E2) :
    x = (det2 x w / det2 u w) • u + (det2 u x / det2 u w) • w := by
  have hD' : u 0 * w 1 - u 1 * w 0 ≠ 0 := hD
  ext i; fin_cases i
  · simp only [det2, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']; ring
  · simp only [det2, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']; ring

theorem cramer_unique {u w : E2} (hD : det2 u w ≠ 0) {α β : ℝ} {x : E2}
    (hx : x = α • u + β • w) : α = det2 x w / det2 u w ∧ β = det2 u x / det2 u w := by
  subst hx
  constructor <;> (rw [eq_div_iff hD]; simp [det2]; ring)

theorem mem_posCone_iff {u w : E2} (hD : det2 u w ≠ 0) (x : E2) :
    x ∈ posCone u w ↔ 0 ≤ det2 x w / det2 u w ∧ 0 ≤ det2 u x / det2 u w := by
  constructor
  · rintro ⟨α, β, hα, hβ, hx⟩
    obtain ⟨h1, h2⟩ := cramer_unique hD hx
    exact ⟨h1 ▸ hα, h2 ▸ hβ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, h1, h2, cramer hD x⟩

theorem continuous_det2_left (w : E2) : Continuous fun x : E2 => det2 x w := by
  unfold det2; fun_prop

theorem continuous_det2_right (u : E2) : Continuous fun x : E2 => det2 u x := by
  unfold det2; fun_prop

theorem isClosed_posCone {u w : E2} (hD : det2 u w ≠ 0) : IsClosed (posCone u w) := by
  have : posCone u w = {x | 0 ≤ det2 x w / det2 u w} ∩ {x | 0 ≤ det2 u x / det2 u w} := by
    ext x; exact mem_posCone_iff hD x
  rw [this]
  exact (isClosed_le continuous_const ((continuous_det2_left w).div_const _)).inter
    (isClosed_le continuous_const ((continuous_det2_right u).div_const _))

theorem posCone_smul {u w x : E2} (hx : x ∈ posCone u w) {a : ℝ} (ha : 0 < a) :
    a • x ∈ posCone u w := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := hx
  exact ⟨a * α, a * β, by positivity, by positivity, by simp [smul_add, smul_smul]⟩

/-- Frontier points lie on the generating rays. -/
theorem frontier_posCone_subset {u w : E2} (hD : det2 u w ≠ 0) {x : E2}
    (hx : x ∈ frontier (posCone u w)) :
    (∃ α : ℝ, 0 ≤ α ∧ x = α • u) ∨ (∃ β : ℝ, 0 ≤ β ∧ x = β • w) := by
  have hcl := isClosed_posCone hD
  have hmem : x ∈ posCone u w := hcl.frontier_subset hx
  rw [mem_posCone_iff hD] at hmem
  by_contra hno
  push Not at hno
  have hpos1 : 0 < det2 x w / det2 u w := by
    rcases hmem.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hno.2 (det2 u x / det2 u w) hmem.2
      conv_lhs => rw [cramer hD x]
      rw [← h, zero_smul, zero_add]
  have hpos2 : 0 < det2 u x / det2 u w := by
    rcases hmem.2.lt_or_eq with h | h
    · exact h
    · exfalso; apply hno.1 (det2 x w / det2 u w) hmem.1
      conv_lhs => rw [cramer hD x]
      rw [← h, zero_smul, add_zero]
  have hopen : IsOpen {y : E2 | 0 < det2 y w / det2 u w ∧ 0 < det2 u y / det2 u w} :=
    (isOpen_lt continuous_const ((continuous_det2_left w).div_const _)).inter
      (isOpen_lt continuous_const ((continuous_det2_right u).div_const _))
  have hsub : {y : E2 | 0 < det2 y w / det2 u w ∧ 0 < det2 u y / det2 u w} ⊆ posCone u w :=
    fun y hy => (mem_posCone_iff hD y).mpr ⟨hy.1.le, hy.2.le⟩
  exact hx.2 (interior_maximal hsub hopen ⟨hpos1, hpos2⟩)

/-- A thin sector next to the ray of `u`, on the side of `w`, lies in the cone. -/
theorem sector_subset_posCone {u w t n : E2} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : ⟪t, n⟫ = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hu : u = ℓ • t) (hb : 0 < ⟪w, n⟫)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτb : τ * |⟪w, t⟫| ≤ ⟪w, n⟫) {x : E2}
    (h1 : 0 < ⟪x, t⟫) (h2 : 0 ≤ ⟪x, n⟫) (h3 : ⟪x, n⟫ ≤ τ * ⟪x, t⟫) : x ∈ posCone u w := by
  set a := ⟪w, t⟫
  set b := ⟪w, n⟫
  set β := ⟪x, n⟫ / b
  have hβ : 0 ≤ β := div_nonneg h2 hb.le
  have hxa : ⟪x, n⟫ * a ≤ b * ⟪x, t⟫ := by
    have : ⟪x, n⟫ * a ≤ ⟪x, n⟫ * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) h2
    nlinarith [abs_nonneg a]
  refine ⟨(⟪x, t⟫ - β * a) / ℓ, β, div_nonneg ?_ hℓ.le, hβ, ?_⟩
  · rw [sub_nonneg]
    calc β * a = ⟪x, n⟫ * a / b := by simp only [β]; ring
      _ ≤ ⟪x, t⟫ := by rw [div_le_iff₀ hb]; linarith
  · have hx := plane_orthonormal_expansion ht hn htn x
    have hw := plane_orthonormal_expansion ht hn htn w
    rw [hu, smul_smul, div_mul_cancel₀ _ hℓ.ne']
    conv_lhs => rw [hx]
    conv_rhs => rw [hw]
    simp only [smul_add, smul_smul, sub_smul]
    have : β * b = ⟪x, n⟫ := by simp only [β]; field_simp
    rw [this]
    simp only [a, b]
    abel

end

end BenBelgacemBennequin
