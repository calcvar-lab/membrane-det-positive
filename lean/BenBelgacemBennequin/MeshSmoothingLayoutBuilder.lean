import BenBelgacemBennequin.MeshSmoothingLayout
import BenBelgacemBennequin.FinalFromLayout

/-! A conforming mesh together with an open working region determines the
geometric part of a `SmoothingLayout`. -/

namespace BenBelgacemBennequin

open Set Filter Metric MeasureTheory Homogenization
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

theorem MeshEdgeGeometry.edge_map_endpoint_formula
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) (e : ε) :
    M.affine.map (M.incidence.position (M.endpoints e).2) =
      M.affine.map (M.incidence.position (M.endpoints e).1) +
        M.edgeLength e • M.edgeXi1 e := by
  let p := M.incidence.position (M.endpoints e).1
  let q := M.incidence.position (M.endpoints e).2
  let i := (M.incident e).1
  have hp : p ∈ M.affine.mesh.triangles i := by
    rw [M.triangle_eq_hull i]
    exact subset_convexHull ℝ _ ⟨(M.endpoints e).1, (M.endpoints_in_first e).1, rfl⟩
  have hq : q ∈ M.affine.mesh.triangles i := by
    rw [M.triangle_eq_hull i]
    exact subset_convexHull ℝ _ ⟨(M.endpoints e).2, (M.endpoints_in_first e).2, rfl⟩
  rw [M.affine.affine_on_cell i q hq, M.affine.affine_on_cell i p hp]
  have hqeq : q = p + M.edgeLength e • M.tangent e := by
    have h := M.edge_vector e
    dsimp [p, q] at h ⊢
    rw [← h]
    abel
  rw [hqeq]
  simp only [map_add, map_smul, MeshEdgeGeometry.edgeXi1]
  abel

/-- Construct a layout on the interior vertices of a conforming mesh. The
open set is required to lie in the mesh domain; this is exactly what makes any
mesh endpoint in it an interior vertex. -/
theorem MeshEdgeGeometry.exists_smoothing_layout
    {ι κ ε : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) [Fintype M.InteriorVertex]
    (C : MeshConformity M)
    {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (hcont : Continuous M.affine.map) (W : Set E2) (hWopen : IsOpen W)
    (hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i) :
    ∃ L : SmoothingLayout ε M.InteriorVertex,
      L.φ = M.affine.map ∧ L.W = W ∧
      (∀ e, L.s e = M.incidence.position (M.endpoints e).1 ∧
        L.t e = M.tangent e ∧ L.n e = M.normal e ∧ L.ℓ e = M.edgeLength e) ∧
      (∀ k, L.v k = M.incidence.position k.1) ∧
      L.ξ = M.edgeXi1 ∧ L.a = M.edgeXi2First ∧ L.b = M.edgeXi2Second ∧
      ∀ k k', k ≠ k' → Disjoint (ball (L.v k) (2 * L.ρ₀))
        (ball (L.v k') (2 * L.ρ₀)) := by
  classical
  obtain ⟨ρJ, μ, cJ, τ, hρJ, hμ, hcJ, hτ, hcτ, hballs, hρℓ, _, _, hvertex,
      hform, hnp, hnm, hnf, hdirs⟩ :=
    M.exists_joint_smoothing_slope C hr hinj (by norm_num : (0 : ℝ) < 1)
  obtain ⟨ρV, hρV, hvertexForm⟩ := M.exists_uniform_interior_vertex_cone_formula C hr hinj
  obtain ⟨dV, hdV, hvertexEdgeSep⟩ := M.exists_uniform_interior_vertex_edge_separation C
  obtain ⟨dE, hdE, hsegmentSep⟩ := M.exists_uniform_nonincident_edge_separation C
  let d := min dV dE
  have hd : 0 < d := lt_min hdV hdE
  have hsegSep : ∀ e e',
      (M.endpoints e).1 ≠ (M.endpoints e').1 →
      (M.endpoints e).1 ≠ (M.endpoints e').2 →
      (M.endpoints e).2 ≠ (M.endpoints e').1 →
      (M.endpoints e).2 ≠ (M.endpoints e').2 →
      ∀ x ∈ segment ℝ (M.incidence.position (M.endpoints e).1)
          (M.incidence.position (M.endpoints e).2),
        ∀ y ∈ segment ℝ (M.incidence.position (M.endpoints e').1)
          (M.incidence.position (M.endpoints e').2), d ≤ dist x y := by
    intro e e' h₁ h₂ h₃ h₄ x hx y hy
    exact (min_le_right dV dE).trans (hsegmentSep e e' h₁ h₂ h₃ h₄ x hx y hy)
  let H : ℝ := ∑ e : ε, M.edgeLength e
  have hH : 0 ≤ H := by
    dsimp [H]
    exact Finset.sum_nonneg fun e _ => (M.edgeLength_pos e).le
  have hℓ : ∀ e, M.edgeLength e ≤ H := by
    intro e
    dsimp [H]
    exact Finset.single_le_sum (fun e _ => (M.edgeLength_pos e).le) (Finset.mem_univ e)
  let c := min cJ (d / (H + 1))
  have hc : 0 < c := lt_min hcJ (div_pos hd (by linarith))
  have hcJ' : c ≤ cJ := min_le_left _ _
  have hcτ : c ≤ τ := hcJ'.trans hcτ
  have hcd : c ≤ d / (H + 1) := min_le_right _ _
  have hform' : ∀ e x, 0 < (edgeChart (M.incidence.position (M.endpoints e).1)
      (M.tangent e) (M.normal e) x).1 →
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
      |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| < c * min
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1
          (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1) →
      M.affine.map x = M.affine.map (M.incidence.position (M.endpoints e).1) +
        edgeCone (M.edgeXi1 e) (M.edgeXi2First e) (M.edgeXi2Second e)
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x) := by
    intro e x h₁ h₂ h₃
    apply hform e x h₁ h₂
    have hmin : 0 ≤ min (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1
        (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
          (M.tangent e) (M.normal e) x).1) := by
      positivity
    exact h₃.trans_le (mul_le_mul_of_nonneg_right hcJ' hmin)
  have hwidth : ∀ e e', c * (M.edgeLength e + M.edgeLength e') / 2 < d := by
    intro e e'
    have hsum : M.edgeLength e + M.edgeLength e' ≤ 2 * H := by
      have h₁ := hℓ e
      have h₂ := hℓ e'
      linarith
    have hmul₁ : c * (M.edgeLength e + M.edgeLength e') / 2 ≤ c * H := by
      have h := mul_le_mul_of_nonneg_left hsum hc.le
      nlinarith
    have hmul₂ : c * H ≤ (d / (H + 1)) * H :=
      mul_le_mul_of_nonneg_right hcd hH
    have hfrac : (d / (H + 1)) * H < d := by
      have hden : 0 < H + 1 := by linarith
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hden).2
      nlinarith
    exact hmul₁.trans_lt (hmul₂.trans_lt hfrac)
  have hrhombi : ∀ e e' : ε, e ≠ e' → ∀ x,
      0 < (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 →
      (edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).1 < M.edgeLength e →
      |(edgeChart (M.incidence.position (M.endpoints e).1)
        (M.tangent e) (M.normal e) x).2| < c * min
          (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1
          (M.edgeLength e - (edgeChart (M.incidence.position (M.endpoints e).1)
            (M.tangent e) (M.normal e) x).1) →
      ¬ (0 < (edgeChart (M.incidence.position (M.endpoints e').1)
        (M.tangent e') (M.normal e') x).1 ∧
        (edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).1 < M.edgeLength e' ∧
        |(edgeChart (M.incidence.position (M.endpoints e').1)
          (M.tangent e') (M.normal e') x).2| < c * min
            (edgeChart (M.incidence.position (M.endpoints e').1)
              (M.tangent e') (M.normal e') x).1
            (M.edgeLength e' - (edgeChart (M.incidence.position (M.endpoints e').1)
              (M.tangent e') (M.normal e') x).1)) := by
    intro e e' hne x h₁ h₂ h₃ h'
    rcases h' with ⟨h₁', h₂', h₃'⟩
    exact M.rhombi_disjoint_of_conformity C hτ hc hcτ hdirs hsegSep hwidth
      e e' hne h₁ h₂ h₃ h₁' h₂' h₃'
  let ρ₀ := min ρJ (min ρV (d / 4))
  have hρ₀ : 0 < ρ₀ := lt_min hρJ (lt_min hρV (by positivity))
  have hρJ' : ρ₀ ≤ ρJ := min_le_left _ _
  have hρV' : ρ₀ ≤ ρV := (min_le_right _ _).trans (min_le_left _ _)
  have hρd : ρ₀ ≤ d / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρℓ' : ∀ e, 4 * ρ₀ < M.edgeLength e := by
    intro e
    exact (mul_le_mul_of_nonneg_left hρJ' (by norm_num)).trans_lt (hρℓ e)
  refine ⟨{
    φ := M.affine.map
    φ_cont := hcont
    W := W
    W_open := hWopen
    s := fun e => M.incidence.position (M.endpoints e).1
    t := M.tangent
    n := M.normal
    t_unit := M.tangent_unit
    n_unit := M.normal_unit
    tn_orth := M.tangent_normal_orthogonal
    ℓ := M.edgeLength
    ℓ_pos := M.edgeLength_pos
    ξ := M.edgeXi1
    a := M.edgeXi2First
    b := M.edgeXi2Second
    slope := c
    slope_pos := hc
    edge_form := hform'
    edge_end := by
      intro e
      have hp : M.incidence.position (M.endpoints e).1 +
          M.edgeLength e • M.tangent e = M.incidence.position (M.endpoints e).2 := by
        rw [← M.edge_vector e]
        abel
      rw [hp]
      exact M.edge_map_endpoint_formula e
    v := fun k => M.incidence.position k.1
    ρ₀ := ρ₀
    ρ₀_pos := hρ₀
    ρ₀_small := hρℓ'
    ιv := fun k => M.IncidentEdge k.1
    ιv_fintype := fun k => inferInstance
    V := fun k => M.interiorVertexConeData C hr hinj k
    slope_le_tau := fun k => le_of_lt (lt_of_le_of_lt hcJ' (hvertex k))
    vertex_form := fun k y hy => hvertexForm k y (lt_of_lt_of_le hy hρV')
    vedge := fun _ j => j.1
    vfirst := fun k j => if k.1 = (M.endpoints j.1).1 then true else false
    corr_first := by
      intro k j hj
      have hfirst : k.1 = (M.endpoints j.1).1 := by
        by_contra hnot
        simp [hnot] at hj
      have h := M.interior_vertex_edge_correspondence C hr hinj k j
      rcases h.1 hfirst with ⟨ht, hn, hξ, ha, hb⟩
      exact ⟨by simp [hfirst], ht, hn, hξ, ha, hb⟩
    corr_second := by
      intro k j hj
      have hnot : k.1 ≠ (M.endpoints j.1).1 := by
        intro heq
        simp [heq] at hj
      have hsecond : k.1 = (M.endpoints j.1).2 := j.2.resolve_left hnot
      have h := M.interior_vertex_edge_correspondence C hr hinj k j
      rcases h.2 hsecond with ⟨ht, hn, hξ, ha, hb⟩
      have hp : M.incidence.position (M.endpoints j.1).1 +
          M.edgeLength j.1 • M.tangent j.1 = M.incidence.position (M.endpoints j.1).2 := by
        rw [← M.edge_vector j.1]
        abel
      exact ⟨by simpa [hsecond, hp], ht, hn, hξ, ha, hb⟩
    corr_complete_first := by
      intro k e hke
      have hlabel : k.1 = (M.endpoints e).1 :=
        C.position_injective (by simpa using hke)
      refine ⟨⟨e, Or.inl hlabel⟩, rfl, ?_⟩
      simp [hlabel]
    corr_complete_second := by
      intro k e hke
      have hp : M.incidence.position k.1 = M.incidence.position (M.endpoints e).2 := by
        have hp' : M.incidence.position (M.endpoints e).1 + M.edgeLength e • M.tangent e =
            M.incidence.position (M.endpoints e).2 := by
          rw [← M.edge_vector e]
          abel
        change M.incidence.position k.1 =
          M.incidence.position (M.endpoints e).1 + M.edgeLength e • M.tangent e at hke
        rw [hp'] at hke
        exact hke
      have hlabel : k.1 = (M.endpoints e).2 := C.position_injective hp
      refine ⟨⟨e, Or.inr hlabel⟩, rfl, ?_⟩
      simp [hlabel, (M.endpoints_distinct e).symm]
    ends_vertices := by
      intro e
      constructor
      · intro hs
        have hpint : M.incidence.position (M.endpoints e).1 ∈
            interior (⋃ i, M.affine.mesh.triangles i) :=
          interior_maximal hWsub hWopen hs
        let k : M.InteriorVertex := ⟨(M.endpoints e).1,
          ⟨(M.incident e).1, (M.endpoints_in_first e).1, hpint⟩⟩
        exact ⟨k, by simp [k]⟩
      · intro ht
        have hpint : M.incidence.position (M.endpoints e).2 ∈
            interior (⋃ i, M.affine.mesh.triangles i) := by
          have hp : M.incidence.position (M.endpoints e).1 +
              M.edgeLength e • M.tangent e = M.incidence.position (M.endpoints e).2 := by
            rw [← M.edge_vector e]
            abel
          have hs' : M.incidence.position (M.endpoints e).2 ∈ W := by
            rw [← hp]
            exact ht
          exact interior_maximal hWsub hWopen hs'
        let k : M.InteriorVertex := ⟨(M.endpoints e).2,
          ⟨(M.incident e).1, (M.endpoints_in_first e).2, hpint⟩⟩
        have hp : M.incidence.position (M.endpoints e).1 +
            M.edgeLength e • M.tangent e = M.incidence.position (M.endpoints e).2 := by
          rw [← M.edge_vector e]
          abel
        exact ⟨k, by simpa [k, hp]⟩
    rhombi_disj := by
      intro e e' hne x h₁ h₂ h₃ h'
      rcases h' with ⟨h₁', h₂', h₃'⟩
      exact hrhombi e e' hne x h₁ h₂ h₃ ⟨h₁', h₂', h₃'⟩
    far_rhombus := by
      intro k e hstart hend x hx h'
      rcases h' with ⟨h₁, h₂, h₃⟩
      have hlabel₁ : k.1 ≠ (M.endpoints e).1 := by
        intro heq
        apply hstart
        simpa [MeshEdgeGeometry.exists_smoothing_layout, heq]
      have hlabel₂ : k.1 ≠ (M.endpoints e).2 := by
        intro heq
        apply hend
        have hvec := M.edge_vector e
        have hp : M.incidence.position (M.endpoints e).1 +
            M.edgeLength e • M.tangent e = M.incidence.position (M.endpoints e).2 := by
          rw [← hvec]
          abel
        simpa [MeshEdgeGeometry.exists_smoothing_layout, hp, heq]
      have hfar := hvertexEdgeSep k e hlabel₁ hlabel₂
      have hsmall : 2 * ρ₀ + c * M.edgeLength e / 2 ≤ dV := by
        have hlen := hℓ e
        have hprod : c * M.edgeLength e ≤ d := by
          calc
            c * M.edgeLength e ≤ (d / (H + 1)) * H :=
              mul_le_mul hcd hlen (M.edgeLength_pos e).le (by positivity)
            _ ≤ d := by
              have hden : 0 < H + 1 := by linarith
              rw [div_mul_eq_mul_div]
              apply (div_le_iff₀ hden).2
              nlinarith
        have hρbound : 2 * ρ₀ ≤ d / 2 := by linarith [hρd]
        have hwidthbound : c * M.edgeLength e / 2 ≤ d / 2 := by linarith
        have hdle : d ≤ dV := min_le_left dV dE
        linarith
      exact M.no_nonincident_edge_rhombus_near_vertex (d := dV) (ρ := ρ₀) (slope := c)
        hρ₀ hc k e hfar hsmall hx h₁ h₂ h₃
  }, rfl, rfl, (by intro e; exact ⟨rfl, rfl, rfl, rfl⟩),
    (by intro k; rfl), rfl, rfl, rfl, ?_⟩
  intro k k' hne
  have hrads : 2 * ρ₀ ≤ 2 * ρJ := by nlinarith [hρJ']
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact (Set.disjoint_left.mp (hballs k k' hne))
    (Metric.ball_subset_ball hrads hx) (Metric.ball_subset_ball hrads hx')

/-- Final theorem from a conforming affine mesh once the regularity and
Jacobian estimates away from its edge and vertex models are available. This
uses the mesh-built layout, and derives the edge fold hypotheses from
conformity. -/
theorem MeshEdgeGeometry.final_of_conforming_mesh
    {ι κ ε : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (M : MeshEdgeGeometry ι κ ε) [Fintype M.InteriorVertex]
    (C : MeshConformity M) {r : ℝ} (hr : 0 < r)
    (hinj : ∀ v : κ, InjOn M.affine.map (ball (M.incidence.position v) r))
    (hcont : Continuous M.affine.map) (W : Set E2) (hWopen : IsOpen W)
    (hWsub : W ⊆ ⋃ i, M.affine.mesh.triangles i)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {Cφ : ℝ} (hCφ : 0 ≤ Cφ)
    (hφs : ∀ L : SmoothingLayout ε M.InteriorVertex,
      L.φ = M.affine.map → L.W = W →
      (∀ e, L.s e = M.incidence.position (M.endpoints e).1 ∧
        L.t e = M.tangent e ∧ L.n e = M.normal e ∧ L.ℓ e = M.edgeLength e) →
      (∀ k, L.v k = M.incidence.position k.1) →
      ∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) →
        ContDiffAt ℝ 1 L.φ x)
    (hφj : ∀ L : SmoothingLayout ε M.InteriorVertex,
      L.φ = M.affine.map → L.W = W →
      (∀ e, L.s e = M.incidence.position (M.endpoints e).1 ∧
        L.t e = M.tangent e ∧ L.n e = M.normal e ∧ L.ℓ e = M.edgeLength e) →
      (∀ k, L.v k = M.incidence.position k.1) →
      ∀ x ∈ L.W, (∀ e, x ∉ L.rhombus e) → (∀ k, x ≠ L.v k) →
        δ₁ ≤ jacobian2 L.φ x)
    (hφg : ∀ L : SmoothingLayout ε M.InteriorVertex,
      L.φ = M.affine.map → L.W = W →
      ∀ x ∈ L.W, ‖fderiv ℝ L.φ x‖ ≤ Cφ)
    {Ω : Set (Sp 2)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hKW : toSp2 ⁻¹' closure Ω ⊆ W) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpt : p < ⊤)
    {u : W1p 2 3 p Ω}
    (hu : ∀ x ∈ Ω, u.toFun x = toModel M.affine.map x) :
    ∃ (ψₙ : ℕ → Sp 2 → Tgt 3) (δ : ℝ),
      0 < δ ∧
      (∀ n, ContDiff ℝ 1 (ψₙ n)) ∧
      (∀ n x, x ∈ closure Ω → 0 < modelJacobian (ψₙ n) x) ∧
      (∀ n x, x ∈ Ω → δ ≤ modelJacobian (ψₙ n) x) ∧
      Tendsto (fun n => eLpNorm (ψₙ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψₙ n) x - fderiv ℝ u.toFun x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨L, hLφ, hLW, hLs, hLv, hLξ, hLa, hLb, hballs⟩ :=
    M.exists_smoothing_layout C hr hinj hcont W hWopen hWsub
  obtain ⟨hnp, hnm, hnf⟩ := M.edge_side_hypotheses_of_conformity C
  have hnpL : ∀ e, cross (L.ξ e) (L.a e) ≠ 0 := by
    intro e
    simpa [hLξ, hLa] using hnp e
  have hnmL : ∀ e, cross (L.ξ e) (L.b e) ≠ 0 := by
    intro e
    simpa [hLξ, hLb] using hnm e
  have hnfL : ∀ e (κ' : ℝ), 0 < κ' →
      cross (L.ξ e) (L.b e) ≠ -(κ' • cross (L.ξ e) (L.a e)) := by
    intro e κ' hκ'
    simpa [hLξ, hLa, hLb] using hnf e κ' hκ'
  have huL : ∀ x ∈ Ω, u.toFun x = toModel L.φ x := by
    intro x hx
    rw [hLφ]
    exact hu x hx
  exact final_of_layout L hballs (hφs L hLφ hLW hLs hLv) hδ₁
    (hφj L hLφ hLW hLs hLv)
    hCφ (hφg L hLφ hLW) hnpL hnmL hnfL hΩ hΩb
    (by simpa [hLW] using hKW) hp1 hpt huL

end

end BenBelgacemBennequin
