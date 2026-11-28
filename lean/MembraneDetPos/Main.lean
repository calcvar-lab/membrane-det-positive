import MembraneDetPos.Statement
import MembraneDetPos.Lipschitz
import MembraneDetPos.Proof

/-!
# The main theorem

`mainTheorem : MainStatement` is the theorem of the article. It follows from `thMemb2_proof`
(the statement `thMemb2` of the source project, which also assumes
`IsLipschitzDomain S = HasLipschitzBoundary S`) and from
`hasLipschitzBoundary_of_isLipschitzDomainN`, which shows that this extra hypothesis follows
from `GoodDomain S`.
-/

namespace MembraneDetPos

open BenBelgacemBennequin

/-- **Main theorem**. -/
theorem mainTheorem : MainStatement := by
  intro p S W hS hp hW hcoer hdet hgrowth
  exact thMemb2_proof p S W hS (hasLipschitzBoundary_of_isLipschitzDomainN hS.2.2.2) hp hW
    hcoer hdet hgrowth

end MembraneDetPos
