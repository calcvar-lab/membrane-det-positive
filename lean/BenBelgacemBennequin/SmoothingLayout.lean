import BenBelgacemBennequin.AbstractAssembly
import BenBelgacemBennequin.EdgeReversal
import BenBelgacemBennequin.EdgeFrame
import BenBelgacemBennequin.EdgeWidth
import BenBelgacemBennequin.VertexRegularity

/-!
# Geometric layout of the smoothing on a mesh

The geometric facts about a mesh needed to assemble the edge bands and the
vertex patches, and the two compatibility lemmas of the assembly: bands agree
with `φ` near the frontier of their rhombus, and vertex formulas agree with
the band assembly on the annuli around the vertices.
-/

namespace BenBelgacemBennequin

open Set Filter Metric
open scoped RealInnerProductSpace Topology

noncomputable section

structure SmoothingLayout (ε κ : Type*) [Fintype ε] [Fintype κ] where
  φ : E2 → E3
  φ_cont : Continuous φ
  W : Set E2
  W_open : IsOpen W
  s : ε → E2
  t : ε → E2
  n : ε → E2
  t_unit : ∀ e, ‖t e‖ = 1
  n_unit : ∀ e, ‖n e‖ = 1
  tn_orth : ∀ e, ⟪t e, n e⟫ = 0
  ℓ : ε → ℝ
  ℓ_pos : ∀ e, 0 < ℓ e
  ξ : ε → E3
  a : ε → E3
  b : ε → E3
  slope : ℝ
  slope_pos : 0 < slope
  edge_form : ∀ e x, 0 < (edgeChart (s e) (t e) (n e) x).1 →
    (edgeChart (s e) (t e) (n e) x).1 < ℓ e →
    |(edgeChart (s e) (t e) (n e) x).2| <
      slope * min (edgeChart (s e) (t e) (n e) x).1 (ℓ e - (edgeChart (s e) (t e) (n e) x).1) →
    φ x = φ (s e) + edgeCone (ξ e) (a e) (b e) (edgeChart (s e) (t e) (n e) x)
  edge_end : ∀ e, φ (s e + ℓ e • t e) = φ (s e) + ℓ e • ξ e
  v : κ → E2
  ρ₀ : ℝ
  ρ₀_pos : 0 < ρ₀
  ρ₀_small : ∀ e, 4 * ρ₀ < ℓ e
  ιv : κ → Type
  ιv_fintype : ∀ k, Fintype (ιv k)
  V : ∀ k, @VertexConeData (ιv k) (ιv_fintype k)
  slope_le_tau : ∀ k, slope ≤ (V k).τ
  vertex_form : ∀ k y, ‖y‖ < ρ₀ → φ (v k + y) = φ (v k) + (V k).F y
  vedge : ∀ k, ιv k → ε
  vfirst : ∀ k, ιv k → Bool
  corr_first : ∀ k j, vfirst k j = true →
    v k = s (vedge k j) ∧ (V k).t j = t (vedge k j) ∧ (V k).n j = n (vedge k j) ∧
    (V k).ξ j = ξ (vedge k j) ∧ (V k).a j = a (vedge k j) ∧ (V k).b j = b (vedge k j)
  corr_second : ∀ k j, vfirst k j = false →
    v k = s (vedge k j) + ℓ (vedge k j) • t (vedge k j) ∧ (V k).t j = -t (vedge k j) ∧
    (V k).n j = -n (vedge k j) ∧ (V k).ξ j = -ξ (vedge k j) ∧
    (V k).a j = -b (vedge k j) ∧ (V k).b j = -a (vedge k j)
  corr_complete_first : ∀ k e, v k = s e → ∃ j, vedge k j = e ∧ vfirst k j = true
  corr_complete_second : ∀ k e, v k = s e + ℓ e • t e → ∃ j, vedge k j = e ∧ vfirst k j = false
  ends_vertices : ∀ e, (s e ∈ W → ∃ k, v k = s e) ∧ (s e + ℓ e • t e ∈ W → ∃ k, v k = s e + ℓ e • t e)
  rhombi_disj : ∀ e e', e ≠ e' → ∀ x,
    0 < (edgeChart (s e) (t e) (n e) x).1 → (edgeChart (s e) (t e) (n e) x).1 < ℓ e →
    |(edgeChart (s e) (t e) (n e) x).2| <
      slope * min (edgeChart (s e) (t e) (n e) x).1 (ℓ e - (edgeChart (s e) (t e) (n e) x).1) →
    ¬ (0 < (edgeChart (s e') (t e') (n e') x).1 ∧ (edgeChart (s e') (t e') (n e') x).1 < ℓ e' ∧
      |(edgeChart (s e') (t e') (n e') x).2| <
        slope * min (edgeChart (s e') (t e') (n e') x).1
          (ℓ e' - (edgeChart (s e') (t e') (n e') x).1))
  far_rhombus : ∀ k e, v k ≠ s e → v k ≠ s e + ℓ e • t e → ∀ x, ‖x - v k‖ < 2 * ρ₀ →
    ¬ (0 < (edgeChart (s e) (t e) (n e) x).1 ∧ (edgeChart (s e) (t e) (n e) x).1 < ℓ e ∧
      |(edgeChart (s e) (t e) (n e) x).2| <
        slope * min (edgeChart (s e) (t e) (n e) x).1 (ℓ e - (edgeChart (s e) (t e) (n e) x).1))

namespace SmoothingLayout

variable {ε κ : Type*} [Fintype ε] [Fintype κ] (L : SmoothingLayout ε κ)

instance instFintypeIv (k : κ) : Fintype (L.ιv k) := L.ιv_fintype k

/-- Coordinates of edge `e`. -/
def chart (e : ε) (x : E2) : ℝ × ℝ := edgeChart (L.s e) (L.t e) (L.n e) x

/-- The rhombus of edge `e`. -/
def rhombus (e : ε) : Set E2 :=
  {x | 0 < (L.chart e x).1 ∧ (L.chart e x).1 < L.ℓ e ∧
    |(L.chart e x).2| < L.slope * min (L.chart e x).1 (L.ℓ e - (L.chart e x).1)}

/-- The band map of edge `e`. -/
def band (c η : ℝ) (e : ε) (x : E2) : E3 :=
  L.φ (L.s e) + edgeSmooth (L.ξ e) (L.a e) (L.b e) (edgeWidth c η (L.ℓ e)) (L.chart e x)

theorem continuous_chart (e : ε) : Continuous (L.chart e) := by
  unfold chart edgeChart
  exact ((continuous_id.sub continuous_const).inner continuous_const).prodMk
    ((continuous_id.sub continuous_const).inner continuous_const)

theorem isOpen_rhombus (e : ε) : IsOpen (L.rhombus e) := by
  have h1 : Continuous fun x => (L.chart e x).1 := continuous_fst.comp (L.continuous_chart e)
  have h2 : Continuous fun x => (L.chart e x).2 := continuous_snd.comp (L.continuous_chart e)
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt h2.abs (continuous_const.mul (h1.min (continuous_const.sub h1)))))

/-- A point is determined by its edge coordinates. -/
theorem eq_of_chart (e : ε) (x : E2) :
    x = L.s e + (L.chart e x).1 • L.t e + (L.chart e x).2 • L.n e := by
  have h := plane_orthonormal_expansion (L.t_unit e) (L.n_unit e) (L.tn_orth e) (x - L.s e)
  simp only [chart, edgeChart]
  rw [add_assoc, ← h]; abel

/-- The closed band, a closed set containing the band. -/
def closedBand (c : ℝ) (e : ε) : Set E2 :=
  {x | 0 ≤ (L.chart e x).1 ∧ (L.chart e x).1 ≤ L.ℓ e ∧
    |(L.chart e x).2| ≤ c * min (L.chart e x).1 (L.ℓ e - (L.chart e x).1)}

theorem isClosed_closedBand (c : ℝ) (e : ε) : IsClosed (L.closedBand c e) := by
  have h1 : Continuous fun x => (L.chart e x).1 := continuous_fst.comp (L.continuous_chart e)
  have h2 : Continuous fun x => (L.chart e x).2 := continuous_snd.comp (L.continuous_chart e)
  exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
    (isClosed_le h2.abs (continuous_const.mul (h1.min (continuous_const.sub h1)))))

/-- The closed band lies in the rhombus, except for the two endpoints. -/
theorem closedBand_subset {c : ℝ} (hc : c < L.slope) (e : ε) {x : E2}
    (hx : x ∈ L.closedBand c e) :
    x ∈ L.rhombus e ∨ x = L.s e ∨ x = L.s e + L.ℓ e • L.t e := by
  obtain ⟨h1, h2, h3⟩ := hx
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · left
      refine ⟨h1, h2, h3.trans_lt ?_⟩
      exact mul_lt_mul_of_pos_right hc (lt_min h1 (by linarith))
    · right; right
      rw [h2, sub_self, min_eq_right (L.ℓ_pos e).le, mul_zero, abs_nonpos_iff] at h3
      conv_lhs => rw [L.eq_of_chart e x]
      rw [h2, h3, zero_smul, add_zero]
  · right; left
    rw [← h1, sub_zero, min_eq_left (L.ℓ_pos e).le, mul_zero, abs_nonpos_iff] at h3
    conv_lhs => rw [L.eq_of_chart e x]
    rw [← h1, h3, zero_smul, zero_smul, add_zero, add_zero]

/-- Off the band, the band map is the cone map. -/
theorem band_eq_phi {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {e : ε} {y : E2}
    (hy : y ∈ L.rhombus e) (hnot : edgeWidth c η (L.ℓ e) (L.chart e y).1 ≤ |(L.chart e y).2|) :
    L.band c η e y = L.φ y := by
  have hf := edgeWidth_pos hc hη hy.1 hy.2.1
  unfold band
  rw [edgeSmooth_eq_edgeCone hf hnot, L.edge_form e y hy.1 hy.2.1 hy.2.2]
  rfl

/-- **Bands vanish near the frontier of their rhombus.** -/
theorem band_vanish {c η : ℝ} (hc : 0 < c) (hcs : c < L.slope) (hη : 0 < η) (e : ε)
    {x : E2} (hxW : x ∈ L.W) (hx : x ∉ L.rhombus e) (hxv : ∀ k, x ≠ L.v k) :
    ∀ᶠ y in 𝓝 x, y ∈ L.rhombus e → L.band c η e y = L.φ y := by
  have hxK : x ∉ L.closedBand c e := by
    intro hK
    rcases L.closedBand_subset hcs e hK with h | h | h
    · exact hx h
    · obtain ⟨k, hk⟩ := (L.ends_vertices e).1 (h ▸ hxW)
      exact hxv k (h.trans hk.symm)
    · obtain ⟨k, hk⟩ := (L.ends_vertices e).2 (h ▸ hxW)
      exact hxv k (h.trans hk.symm)
  filter_upwards [(L.isClosed_closedBand c e).isOpen_compl.mem_nhds hxK] with y hy hyR
  apply L.band_eq_phi hc hη hyR
  by_contra hlt
  push Not at hlt
  apply hy
  refine ⟨hyR.1.le, hyR.2.1.le, hlt.le.trans (edgeWidth_le_dist hc.le hη hyR.1.le hyR.2.1.le)⟩

theorem rhombus_disjoint {e e' : ε} (h : e ≠ e') : Disjoint (L.rhombus e) (L.rhombus e') :=
  Set.disjoint_left.mpr fun x hx hx' => L.rhombi_disj e e' h x hx.1 hx.2.1 hx.2.2 hx'

theorem bandAssembly_of_mem {c η : ℝ} {e : ε} {x : E2} (hx : x ∈ L.rhombus e) :
    bandAssembly L.φ L.rhombus (L.band c η) x = L.band c η e x := by
  classical
  have hex : ∃ e, x ∈ L.rhombus e := ⟨e, hx⟩
  unfold bandAssembly
  rw [dif_pos hex]
  have : hex.choose = e := by
    by_contra hne
    exact Set.disjoint_left.mp (L.rhombus_disjoint hne) hex.choose_spec hx
  rw [this]

theorem edgeSmooth_congr_width (ξ a b : E3) {f g : ℝ → ℝ} {y : ℝ × ℝ} (h : f y.1 = g y.1) :
    edgeSmooth ξ a b f y = edgeSmooth ξ a b g y := by
  simp [edgeSmooth, h]

theorem abs_inner_le_of_unit {u y : E2} (hu : ‖u‖ = 1) : |⟪y, u⟫| ≤ ‖y‖ := by
  have := abs_real_inner_le_norm y u
  rwa [hu, mul_one] at this

/-- Edge coordinates seen from the first endpoint. -/
theorem chart_of_first {k : κ} {j : L.ιv k} (hj : L.vfirst k j = true) (x : E2) :
    L.chart (L.vedge k j) x = vcoord ((L.V k).t j) ((L.V k).n j) (x - L.v k) := by
  obtain ⟨hv, ht, hn, -⟩ := L.corr_first k j hj
  simp [chart, edgeChart, vcoord, hv, ht, hn]

/-- Edge coordinates seen from the second endpoint. -/
theorem chart_of_second {k : κ} {j : L.ιv k} (hj : L.vfirst k j = false) (x : E2) :
    L.chart (L.vedge k j) x =
      (L.ℓ (L.vedge k j) - (vcoord ((L.V k).t j) ((L.V k).n j) (x - L.v k)).1,
        -(vcoord ((L.V k).t j) ((L.V k).n j) (x - L.v k)).2) := by
  obtain ⟨hv, ht, hn, -⟩ := L.corr_second k j hj
  have hx : x - L.s (L.vedge k j) = (x - L.v k) + L.ℓ (L.vedge k j) • L.t (L.vedge k j) := by
    rw [hv]; abel
  simp only [chart, edgeChart, vcoord, ht, hn, hx, inner_add_left, inner_smul_left,
    real_inner_self_eq_norm_sq, L.t_unit, inner_neg_right, neg_neg]
  have hnt : ⟪L.t (L.vedge k j), L.n (L.vedge k j)⟫ = 0 := L.tn_orth _
  simp [hnt]; ring

/-- **The band assembly near a vertex is the smoothed vertex cone.** -/
theorem bandAssembly_near_vertex {c η : ℝ} (hc : 0 < c) (hcs : c < L.slope) (hη : 0 < η)
    (hηℓ : ∀ e, 4 * η < L.ℓ e) (k : κ) {x : E2} (hxρ : ‖x - L.v k‖ < L.ρ₀)
    (hxη : ‖x - L.v k‖ < η) :
    bandAssembly L.φ L.rhombus (L.band c η) x =
      L.φ (L.v k) + (L.V k).smoothed c (x - L.v k) := by
  set y := x - L.v k with hy
  have hcτ : c ≤ (L.V k).τ := hcs.le.trans (L.slope_le_tau k)
  have hcoord : ∀ j : L.ιv k, |(vcoord ((L.V k).t j) ((L.V k).n j) y).1| ≤ ‖y‖ :=
    fun j => abs_inner_le_of_unit ((L.V k).t_unit j)
  by_cases hR : ∃ e, x ∈ L.rhombus e
  · obtain ⟨e, he⟩ := hR
    rw [L.bandAssembly_of_mem he]
    -- the edge is incident to the vertex
    have hinc : L.v k = L.s e ∨ L.v k = L.s e + L.ℓ e • L.t e := by
      by_contra hno
      push Not at hno
      exact L.far_rhombus k e hno.1 hno.2 x (by linarith [L.ρ₀_pos]) he
    rcases hinc with hv | hv
    · obtain ⟨j, hje, hjf⟩ := L.corr_complete_first k e hv
      obtain ⟨-, -, -, hξ, ha, hb⟩ := L.corr_first k j hjf
      subst hje
      have hch := L.chart_of_first hjf x
      have hy1 : 0 < (vcoord ((L.V k).t j) ((L.V k).n j) y).1 := by rw [← hch]; exact he.1
      have hsmall : (vcoord ((L.V k).t j) ((L.V k).n j) y).1 < η := (le_abs_self _).trans_lt
        ((hcoord j).trans_lt hxη)
      have hhalf : (vcoord ((L.V k).t j) ((L.V k).n j) y).1 ≤
          L.ℓ (L.vedge k j) - (vcoord ((L.V k).t j) ((L.V k).n j) y).1 := by
        linarith [hηℓ (L.vedge k j)]
      have hsec : |(vcoord ((L.V k).t j) ((L.V k).n j) y).2| <
          (L.V k).τ * (vcoord ((L.V k).t j) ((L.V k).n j) y).1 := by
        have h3 := he.2.2
        rw [hch, min_eq_left hhalf] at h3
        exact h3.trans_le (mul_le_mul_of_nonneg_right (L.slope_le_tau k) hy1.le)
      rw [VertexConeData.smoothed_eq_on_sector _ hc hcτ hy1 hsec, band, hch, ← hv]
      congr 1
      rw [edgeSmooth_congr_width _ _ _ (g := fun s => c * s)
        (by rw [edgeWidth_of_near_end hη (by rw [min_eq_left hhalf]; exact hsmall.le),
              min_eq_left hhalf])]
      simp only [VertexConeData.edgeMap, hξ, ha, hb]
      rfl
    · obtain ⟨j, hje, hjf⟩ := L.corr_complete_second k e hv
      obtain ⟨-, -, -, hξ, ha, hb⟩ := L.corr_second k j hjf
      subst hje
      have hch := L.chart_of_second hjf x
      set y₁ := (vcoord ((L.V k).t j) ((L.V k).n j) y).1
      set y₂ := (vcoord ((L.V k).t j) ((L.V k).n j) y).2
      have hℓ := L.ℓ_pos (L.vedge k j)
      have hy1 : 0 < y₁ := by have := he.2.1; rw [hch] at this; simp only at this; linarith
      have hsmall : y₁ < η := (le_abs_self _).trans_lt ((hcoord j).trans_lt hxη)
      have hhalf : y₁ ≤ L.ℓ (L.vedge k j) - y₁ := by linarith [hηℓ (L.vedge k j)]
      have hsec : |y₂| < (L.V k).τ * y₁ := by
        have h3 := he.2.2
        rw [hch] at h3
        simp only [abs_neg, sub_sub_cancel] at h3
        rw [min_eq_right hhalf] at h3
        exact h3.trans_le (mul_le_mul_of_nonneg_right (L.slope_le_tau k) hy1.le)
      rw [VertexConeData.smoothed_eq_on_sector _ hc hcτ hy1 hsec, band, hch,
        edgeSmooth_reversed, ← add_assoc, ← L.edge_end, ← hv]
      congr 1
      rw [edgeSmooth_congr_width _ _ _ (g := fun s => c * s) (by
        show edgeWidth c η (L.ℓ (L.vedge k j)) (L.ℓ (L.vedge k j) - y₁) = c * y₁
        rw [edgeWidth_of_near_end hη (by rw [sub_sub_cancel, min_eq_right hhalf]; exact hsmall.le),
          sub_sub_cancel, min_eq_right hhalf])]
      simp only [VertexConeData.edgeMap, hξ, ha, hb]
      rfl
  · push Not at hR
    rw [AssemblyHyp.bandAssembly_eq_of_not_mem hR]
    have hyρ : ‖y‖ < L.ρ₀ := hxρ
    rw [show x = L.v k + y by rw [hy]; abel, L.vertex_form k y hyρ]
    congr 1
    unfold VertexConeData.smoothed
    rw [Finset.sum_eq_zero, add_zero]
    intro j _
    apply VertexConeData.corr_eq_zero_of_not_band _ hc
    rintro ⟨hb1, hb2⟩
    have hsmall : (vcoord ((L.V k).t j) ((L.V k).n j) y).1 < η :=
      (le_abs_self _).trans_lt ((hcoord j).trans_lt hxη)
    have hℓ := hηℓ (L.vedge k j)
    have hbs : |(vcoord ((L.V k).t j) ((L.V k).n j) y).2| <
        L.slope * (vcoord ((L.V k).t j) ((L.V k).n j) y).1 :=
      hb2.trans (mul_lt_mul_of_pos_right hcs hb1)
    have e1 : (vcoord ((L.V k).t j) ((L.V k).n j) (x - L.v k)).1 = ⟪y, (L.V k).t j⟫ := rfl
    have e2 : (vcoord ((L.V k).t j) ((L.V k).n j) y).1 = ⟪y, (L.V k).t j⟫ := rfl
    have e3 : (vcoord ((L.V k).t j) ((L.V k).n j) (x - L.v k)).2 = ⟪y, (L.V k).n j⟫ := rfl
    have e4 : (vcoord ((L.V k).t j) ((L.V k).n j) y).2 = ⟪y, (L.V k).n j⟫ := rfl
    rw [e2] at hsmall
    rw [e2, e4] at hbs
    cases hjf : L.vfirst k j
    · apply hR (L.vedge k j)
      have hch := L.chart_of_second hjf x
      refine ⟨?_, ?_, ?_⟩ <;> rw [hch] <;> simp only [abs_neg, sub_sub_cancel, e1, e3]
      · linarith
      · linarith
      · rw [min_eq_right (by linarith)]; exact hbs
    · apply hR (L.vedge k j)
      have hch := L.chart_of_first hjf x
      refine ⟨?_, ?_, ?_⟩ <;> rw [hch] <;> simp only [e1, e3]
      · exact hb1
      · linarith
      · rw [min_eq_left (by linarith)]; exact hbs

end SmoothingLayout

end

end BenBelgacemBennequin
