import MembraneDetPos

/-! Run with `lake env lean scripts/CheckAxioms.lean`. Expected output for each declaration:
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms MembraneDetPos.mainTheorem
#print axioms MembraneDetPos.thMemb2_proof
#print axioms MembraneDetPos.hasLipschitzBoundary_of_isLipschitzDomainN
