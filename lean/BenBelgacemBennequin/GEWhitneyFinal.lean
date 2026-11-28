import BenBelgacemBennequin.GEWhitneySurj
import BenBelgacemBennequin.GEElementsFinis

/-!
# Whitney's theorem and the unconditional approximation theorems of §4.1
-/

namespace BenBelgacemBennequin

/-- **Whitney's density theorem** (Lemma ThomBordman): typical maps are
`C¹`-dense on compacts among smooth maps of the plane. -/
theorem whitneyTypicalDensity_proof : WhitneyTypicalDensity :=
  whitneyTypicalDensity_of_genericAE whitneyGenericAE_proof

/-- **Theorem GEapproxTheo-bis**, unconditional. -/
theorem gromovEliashbergBis_proof : gromovEliashbergBis :=
  gromovEliashbergBis_of_whitney whitneyTypicalDensity_proof

/-- **Theorem GEdensityTheo**, unconditional. -/
theorem gromovEliashbergDensity_proof : gromovEliashbergDensity :=
  gromovEliashbergDensity_of_whitney whitneyTypicalDensity_proof

end BenBelgacemBennequin
