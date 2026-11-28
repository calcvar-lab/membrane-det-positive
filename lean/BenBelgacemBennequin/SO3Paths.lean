import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Connected.PathConnected

/-!
# Path algebra in `SO(3)`

This module fixes the matrix model for `SO(3)` and packages the elementary
operations on paths that will be used when constructing explicit rotation
homotopies.  Path connectedness of the group is not asserted here.
-/

namespace BenBelgacemBennequin

noncomputable section

/-- The matrix group of orientation-preserving orthogonal transformations of
three-dimensional real space. -/
abbrev SO3 := {A : Matrix (Fin 3) (Fin 3) ℝ //
  A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}

/-- A continuous path in `SO(3)` with prescribed endpoints. -/
abbrev SO3Path (A B : SO3) := Path A B

/-- Every rotation has its constant path. -/
def so3PathRefl (A : SO3) : SO3Path A A := Path.refl A

/-- Reversing a path in `SO(3)` reverses its endpoints. -/
def so3PathSymm {A B : SO3} (γ : SO3Path A B) : SO3Path B A := γ.symm

/-- Concatenating composable paths gives a path in `SO(3)`. -/
def so3PathTrans {A B C : SO3} (γ : SO3Path A B) (η : SO3Path B C) :
    SO3Path A C := γ.trans η

end

end BenBelgacemBennequin
