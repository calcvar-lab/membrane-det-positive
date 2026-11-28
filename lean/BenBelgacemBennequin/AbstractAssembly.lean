import BenBelgacemBennequin.Scaling

/-!
# Abstract assembly of edge bands and vertex patches

Rhombi `R e` (open, pairwise disjoint) carry band maps `B e`; balls of radius
`2r` around the vertices `v k` (pairwise disjoint) carry vertex maps `G k`.
The assembled map is `G k` on `ball (v k) r`, else `B e` on `R e`, else `φ`.
Under local compatibility hypotheses it is C¹ on `W`, with the Jacobian lower
bound of its pieces.
-/

namespace BenBelgacemBennequin

open Set Filter Metric
open scoped Topology

noncomputable section

variable {ε κ : Type*} [Fintype ε] [Fintype κ]

/-- Edge-smoothed map. -/
def bandAssembly (φ : E2 → E3) (R : ε → Set E2) (B : ε → E2 → E3) (x : E2) : E3 := by
  classical
  exact if h : ∃ e, x ∈ R e then B h.choose x else φ x

/-- Fully assembled map. -/
def fullAssembly (φ : E2 → E3) (R : ε → Set E2) (B : ε → E2 → E3) (v : κ → E2) (r : ℝ)
    (G : κ → E2 → E3) (x : E2) : E3 := by
  classical
  exact if h : ∃ k, x ∈ ball (v k) r then G h.choose x else bandAssembly φ R B x

structure AssemblyHyp (φ : E2 → E3) (R : ε → Set E2) (B : ε → E2 → E3) (v : κ → E2) (r : ℝ)
    (G : κ → E2 → E3) (W : Set E2) : Prop where
  R_open : ∀ e, IsOpen (R e)
  R_disj : ∀ e e', e ≠ e' → Disjoint (R e) (R e')
  r_pos : 0 < r
  balls_disj : ∀ k k', k ≠ k' → Disjoint (ball (v k) (2 * r)) (ball (v k') (2 * r))
  phi_smooth : ∀ x ∈ W, (∀ e, x ∉ R e) → (∀ k, x ≠ v k) → ContDiffAt ℝ 1 φ x
  band_vanish : ∀ e, ∀ x ∈ W, x ∉ R e → (∀ k, x ≠ v k) →
    ∀ᶠ y in 𝓝 x, y ∈ R e → B e y = φ y
  band_smooth : ∀ e, ∀ x ∈ R e, ContDiffAt ℝ 1 (B e) x
  vertex_smooth : ∀ k, ContDiff ℝ 1 (G k)
  annulus : ∀ k x, r ≤ ‖x - v k‖ → ‖x - v k‖ < 2 * r → G k x = bandAssembly φ R B x

namespace AssemblyHyp

variable {φ : E2 → E3} {R : ε → Set E2} {B : ε → E2 → E3} {v : κ → E2} {r : ℝ}
  {G : κ → E2 → E3} {W : Set E2}

theorem bandAssembly_eq_of_mem (h : AssemblyHyp φ R B v r G W) {e : ε} {x : E2}
    (hx : x ∈ R e) : bandAssembly φ R B x = B e x := by
  classical
  have hex : ∃ e, x ∈ R e := ⟨e, hx⟩
  unfold bandAssembly
  rw [dif_pos hex]
  have : hex.choose = e := by
    by_contra hne
    exact Set.disjoint_left.mp (h.R_disj _ _ hne) hex.choose_spec hx
  rw [this]

theorem bandAssembly_eq_of_not_mem {x : E2} (hx : ∀ e, x ∉ R e) :
    bandAssembly φ R B x = φ x := by
  classical
  unfold bandAssembly
  rw [dif_neg (fun ⟨e, he⟩ => hx e he)]

theorem fullAssembly_eq_of_mem (h : AssemblyHyp φ R B v r G W) {k : κ} {x : E2}
    (hx : x ∈ ball (v k) r) : fullAssembly φ R B v r G x = G k x := by
  classical
  have hex : ∃ k, x ∈ ball (v k) r := ⟨k, hx⟩
  unfold fullAssembly
  rw [dif_pos hex]
  have : hex.choose = k := by
    by_contra hne
    have h1 : x ∈ ball (v hex.choose) (2 * r) :=
      ball_subset_ball (by linarith [h.r_pos]) hex.choose_spec
    have h2 : x ∈ ball (v k) (2 * r) := ball_subset_ball (by linarith [h.r_pos]) hx
    exact Set.disjoint_left.mp (h.balls_disj _ _ hne) h1 h2
  rw [this]

theorem fullAssembly_eq_of_not_mem {x : E2} (hx : ∀ k, x ∉ ball (v k) r) :
    fullAssembly φ R B v r G x = bandAssembly φ R B x := by
  classical
  unfold fullAssembly
  rw [dif_neg (fun ⟨k, hk⟩ => hx k hk)]

/-- Near a vertex, the assembled map is the vertex map. -/
theorem fullAssembly_eventuallyEq_vertex (h : AssemblyHyp φ R B v r G W) {k : κ} {x : E2}
    (hx : x ∈ ball (v k) (2 * r)) : fullAssembly φ R B v r G =ᶠ[𝓝 x] G k := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  by_cases hyk : y ∈ ball (v k) r
  · exact h.fullAssembly_eq_of_mem hyk
  · have hno : ∀ j, y ∉ ball (v j) r := by
      intro j hj
      by_cases hjk : j = k
      · exact hyk (hjk ▸ hj)
      · exact Set.disjoint_left.mp (h.balls_disj j k hjk)
          (ball_subset_ball (by linarith [h.r_pos]) hj) hy
    rw [fullAssembly_eq_of_not_mem hno]
    rw [mem_ball, dist_eq_norm, not_lt] at hyk
    rw [mem_ball, dist_eq_norm] at hy
    exact (h.annulus k y hyk hy).symm

/-- Away from the vertex balls, the assembled map is the band assembly. -/
theorem fullAssembly_eventuallyEq_band (h : AssemblyHyp φ R B v r G W) {x : E2}
    (hx : ∀ k, x ∉ ball (v k) (2 * r)) :
    fullAssembly φ R B v r G =ᶠ[𝓝 x] bandAssembly φ R B := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h.r_pos : x ∈ ball x r)] with y hy
  apply fullAssembly_eq_of_not_mem
  intro k hk
  apply hx k
  rw [mem_ball, dist_eq_norm] at hy hk ⊢
  have := norm_sub_le_norm_sub_add_norm_sub x y (v k)
  rw [norm_sub_rev x y] at this
  linarith

/-- Local formula of the band assembly away from the vertices. -/
theorem bandAssembly_local (h : AssemblyHyp φ R B v r G W) {x : E2} (hxW : x ∈ W)
    (hxv : ∀ k, x ≠ v k) :
    (∃ e, x ∈ R e ∧ bandAssembly φ R B =ᶠ[𝓝 x] B e) ∨
      ((∀ e, x ∉ R e) ∧ bandAssembly φ R B =ᶠ[𝓝 x] φ) := by
  by_cases hR : ∃ e, x ∈ R e
  · obtain ⟨e, he⟩ := hR
    refine Or.inl ⟨e, he, ?_⟩
    filter_upwards [(h.R_open e).mem_nhds he] with y hy
    exact h.bandAssembly_eq_of_mem hy
  · push Not at hR
    refine Or.inr ⟨hR, ?_⟩
    filter_upwards [eventually_all.mpr fun e => h.band_vanish e x hxW (hR e) hxv] with y hy
    by_cases hyR : ∃ e, y ∈ R e
    · obtain ⟨e, he⟩ := hyR
      rw [h.bandAssembly_eq_of_mem he, hy e he]
    · push Not at hyR
      exact bandAssembly_eq_of_not_mem hyR

/-- **The assembled map is C¹ on `W`.** -/
theorem contDiffAt (h : AssemblyHyp φ R B v r G W) {x : E2} (hxW : x ∈ W) :
    ContDiffAt ℝ 1 (fullAssembly φ R B v r G) x := by
  by_cases hk : ∃ k, x ∈ ball (v k) (2 * r)
  · obtain ⟨k, hk⟩ := hk
    exact (h.vertex_smooth k).contDiffAt.congr_of_eventuallyEq
      (h.fullAssembly_eventuallyEq_vertex hk)
  · push Not at hk
    have hxv : ∀ k, x ≠ v k := fun k hxk => hk k (by rw [hxk]; exact mem_ball_self (by
      linarith [h.r_pos]))
    have hband := h.fullAssembly_eventuallyEq_band hk
    rcases h.bandAssembly_local hxW hxv with ⟨e, he, heq⟩ | ⟨hR, heq⟩
    · exact (h.band_smooth e x he).congr_of_eventuallyEq (hband.trans heq)
    · exact (h.phi_smooth x hxW hR hxv).congr_of_eventuallyEq (hband.trans heq)

/-- **Jacobian lower bound of the assembled map.** -/
theorem jacobian2_ge (h : AssemblyHyp φ R B v r G W) {δ : ℝ}
    (hG : ∀ k y, δ ≤ jacobian2 (G k) y)
    (hB : ∀ e, ∀ y ∈ R e, δ ≤ jacobian2 (B e) y)
    (hφ : ∀ y ∈ W, (∀ e, y ∉ R e) → (∀ k, y ≠ v k) → δ ≤ jacobian2 φ y)
    {x : E2} (hxW : x ∈ W) : δ ≤ jacobian2 (fullAssembly φ R B v r G) x := by
  unfold jacobian2
  by_cases hk : ∃ k, x ∈ ball (v k) (2 * r)
  · obtain ⟨k, hk⟩ := hk
    rw [(h.fullAssembly_eventuallyEq_vertex hk).fderiv_eq]
    exact hG k x
  · push Not at hk
    have hxv : ∀ k, x ≠ v k := fun k hxk => hk k (by rw [hxk]; exact mem_ball_self (by
      linarith [h.r_pos]))
    have hband := h.fullAssembly_eventuallyEq_band hk
    rcases h.bandAssembly_local hxW hxv with ⟨e, he, heq⟩ | ⟨hR, heq⟩
    · rw [(hband.trans heq).fderiv_eq]; exact hB e x he
    · rw [(hband.trans heq).fderiv_eq]; exact hφ x hxW hR hxv

end AssemblyHyp

end

end BenBelgacemBennequin
