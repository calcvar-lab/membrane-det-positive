import Homogenization.PwAffineInterp
import Homogenization
import BenBelgacemBennequin.GEStatement

/-! Compact support of Kuhn interpolation. -/

namespace BenBelgacemBennequin

open Homogenization Set

noncomputable section

/-- Kuhn interpolation enlarges the support by at most one mesh radius.
Outside the closed `h`-neighborhood of the original compact support, all
values used by the local interpolant vanish. -/
theorem exists_closedBall_tsupport_pwInterp_of_hasCompactSupport
    {N m : ℕ} {f : Sp N → Tgt m} (hf : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport (pwInterp h f) ⊆
      Metric.closedBall (0 : Sp N) (R + h) := by
  obtain ⟨R₀, hR₀⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Sp N)
  let R : ℝ := max R₀ 0
  have hRnonneg : 0 ≤ R := le_max_right _ _
  have hsupport : tsupport f ⊆ Metric.closedBall (0 : Sp N) R := by
    intro x hx
    have hx₀ : x ∈ Metric.closedBall (0 : Sp N) R₀ := hR₀ hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀ ⊢
    exact hx₀.trans (le_max_left _ _)
  have houter : Function.support (pwInterp h f) ⊆
      Metric.closedBall (0 : Sp N) (R + h) := by
    intro x hx
    by_contra hxout
    have hxnorm : R + h < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxout
      exact hxout
    have hzero : ∀ z, ‖z - x‖ ≤ h → f z = 0 := by
      intro z hzx
      have htriangle : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
        calc
          ‖x‖ = ‖(x - z) + z‖ := by congr 1; abel
          _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
      have hzx' : ‖x - z‖ ≤ h := by simpa [norm_sub_rev] using hzx
      have hzlarge : R < ‖z‖ := by nlinarith
      have hznot : z ∉ tsupport f := by
        intro hz
        have hzb := hsupport hz
        rw [Metric.mem_closedBall, dist_zero_right] at hzb
        linarith
      by_contra h
      exact hznot (subset_closure (Function.mem_support.mpr h))
    have hpx := pwInterp_eq_zero hh hzero
    exact (Function.mem_support.mp hx) hpx
  have htsupport : tsupport (pwInterp h f) ⊆
      Metric.closedBall (0 : Sp N) (R + h) :=
    closure_minimal houter Metric.isClosed_closedBall
  exact ⟨R, hRnonneg, htsupport⟩

/-- Kuhn interpolation of compactly supported data still has compact
support. -/
theorem hasCompactSupport_pwInterp_of_hasCompactSupport
    {N m : ℕ} {f : Sp N → Tgt m} (hf : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) : HasCompactSupport (pwInterp h f) := by
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_tsupport_pwInterp_of_hasCompactSupport hf hh
  have hcompact : IsCompact (Metric.closedBall (0 : Sp N) (R + h)) :=
    isCompact_closedBall 0 (R + h)
  exact hcompact.of_isClosed_subset (isClosed_tsupport _) hsub

/-- An `Aff0` map on a bounded open set has compact support after its zero
extension to the whole model space. -/
theorem Aff0.hasCompactSupport_of_bounded
    {N m : ℕ} {U : Set (Sp N)} (hU : Bornology.IsBounded U) {ψ : Sp N → Tgt m}
    (hψ : ψ ∈ (Aff0 U : Set (Sp N → Tgt m))) : HasCompactSupport ψ := by
  obtain ⟨_, _, _, _, _, hzero, _, _, _, _, _, _⟩ := Homogenization.Aff0.data hψ
  have hsupport : Function.support ψ ⊆ closure U := by
    intro x hx
    by_contra hxc
    have hxU : x ∉ U := by
      intro hxU
      exact hxc (subset_closure hxU)
    have hψx : ψ x = 0 := hzero x hxU
    exact (Function.mem_support.mp hx) hψx
  have htsupport : tsupport ψ ⊆ closure U := closure_minimal hsupport isClosed_closure
  have hcompact : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hU.closure
  exact hcompact.of_isClosed_subset (isClosed_tsupport ψ) htsupport

/-- Every `AffRegC` map has compact support: its zero set contains the
complement of the finite union of closed mesh triangles. -/
theorem AffRegC.hasCompactSupport {ψ : E2 → E3} (hψ : AffRegC ψ) :
    HasCompactSupport ψ := by
  obtain ⟨_, n, m, T, A, b, _, hzero⟩ := hψ
  let S : Set E2 := ⋃ i, T.triangle i
  have htri : ∀ i, IsCompact (T.triangle i) := by
    intro i
    rw [T.triangle_eq_hull i]
    have hf : (T.position '' (↑(T.cells i) : Set (Fin m))).Finite := by
      apply (Set.finite_range T.position).subset
      rintro x ⟨v, -, rfl⟩
      exact ⟨v, rfl⟩
    exact hf.isCompact_convexHull ℝ
  have hS : IsCompact S := by
    dsimp [S]
    exact isCompact_iUnion htri
  have hsupp : Function.support ψ ⊆ S := by
    intro x hx
    by_contra hxS
    have hψx : ψ x = 0 := hzero x hxS
    exact (Function.mem_support.mp hx) hψx
  have htsupp : tsupport ψ ⊆ S :=
    closure_minimal hsupp hS.isClosed
  exact hS.of_isClosed_subset (isClosed_tsupport ψ) htsupp

end

end BenBelgacemBennequin
