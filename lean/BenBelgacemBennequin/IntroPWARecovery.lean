import BenBelgacemBennequin.IntroDacorogna
import Homogenization.DensityZaff

/-!
# Piecewise-affine recovery: cell-domain bridge

The homogenization development defines its affine cell formula on a cube centred at zero,
whereas the article uses the unit cube centred at `(1/2,…,1/2)`. This module records the
domain-independence bridge needed when transferring cell correctors.
-/

open MeasureTheory
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- The homogenization cell formula uses the cube centred at zero; `ZW` uses the translated cube. -/
theorem Zaff_eq_ZW (W : Mat m N → ℝ≥0∞) : Homogenization.Zaff W = ZW W := by
  funext F
  let c : Sp N := fun _ => (1 / 2 : ℝ)
  have hc : c ∈ Homogenization.cube 1 c := by
    simp [Homogenization.cube, c]
  have hdom := Homogenization.aff0_domainIndependence W
    (Homogenization.isOpen_cube 1 c) (Homogenization.isBounded_cube 1 c)
    ⟨c, hc⟩ (Homogenization.volume_frontier_cube 1 c) F
  have hvol : volume (Homogenization.cube 1 c) = 1 := by
    rw [Homogenization.volume_cube]
    simp
  have hcell : Homogenization.Yt (fun _ : Sp N => W)
      (Homogenization.cube 1 c) F = Homogenization.Zaff W F := by
    simpa [hvol] using hdom
  change Homogenization.Zaff W F =
    Homogenization.Yt (fun _ : Sp N => W) (unitCube N) F
  rw [unitCube_eq_cube_one_center]
  exact hcell.symm

end

end BenBelgacemBennequin
