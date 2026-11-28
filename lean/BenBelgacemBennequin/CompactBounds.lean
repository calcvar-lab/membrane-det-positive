import BenBelgacemBennequin.CrossProduct
import Mathlib.Topology.Order.Compact

/-!
# Compactness constants in the conical interpolation

These results produce the positive lower bound and the finite upper bound
from continuous tangent data on a compact parameter set. They do not assert
the existence of such tangent data or the topological homotopy.
-/

namespace BenBelgacemBennequin

variable {X : Type*} [TopologicalSpace X] {K : Set X}

/-- A continuous nowhere vanishing vector field on a nonempty compact
set has a uniform positive norm lower bound. -/
theorem exists_positive_norm_lower_bound {E : Type*} [NormedAddCommGroup E]
    {u : X → E} (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hzero : ∀ x ∈ K, u x ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ ‖u x‖ := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hu.norm
  exact ⟨‖u x‖, norm_pos_iff.mpr (hzero x hx), fun y hy => hmin hy⟩

/-- A continuous vector field on a nonempty compact set has a finite
nonnegative norm upper bound. -/
theorem exists_norm_upper_bound {E : Type*} [NormedAddCommGroup E]
    {u : X → E} (hK : IsCompact K) (hne : K.Nonempty) (hu : ContinuousOn u K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖u x‖ ≤ M := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hu.norm
  exact ⟨‖u x‖, norm_nonneg _, fun y hy => hmax hy⟩

/-- The compactness constants required for quantitative conical
interpolation. The third field represents the homotopy time derivative. -/
theorem exists_cross_bounds {u v w : X → E3}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) (hw : ContinuousOn w K)
    (hzero : ∀ x ∈ K, cross (u x) (v x) ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧
      (∀ x ∈ K, m ≤ ‖cross (u x) (v x)‖) ∧
      (∀ x ∈ K, ‖cross (w x) (v x)‖ ≤ M) := by
  have huv : ContinuousOn (fun x => cross (u x) (v x)) K :=
    continuous_cross.comp_continuousOn (hu.prodMk hv)
  have hwv : ContinuousOn (fun x => cross (w x) (v x)) K :=
    continuous_cross.comp_continuousOn (hw.prodMk hv)
  obtain ⟨m, hm, hml⟩ := exists_positive_norm_lower_bound hK hne huv hzero
  obtain ⟨M, hM, hMu⟩ := exists_norm_upper_bound hK hne hwv
  exact ⟨m, M, hm, hM, hml, hMu⟩

end BenBelgacemBennequin
