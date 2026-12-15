

import Binary73.FTransport49
import Binary73.Geometric49
import Binary73.Physical49

namespace Binary73
open BinaryBasics Binary58 CodeArithmetic
/-- One actual leaf, using the seven rows in the original coordinate order.
    The certificate's positive weight is extracted using only the U-distance bound. -/
theorem excludes_leaf008 {C : BinaryCode 73} {U : Submodule F C}
    (hcell : Intrinsic.Cell C U 34) : ¬ Nonempty (EightTFrame C U) := by
  rintro ⟨fr⟩
  exact EightT.excludes_physical fr.rows fr.independent fr.vInK fr.eInD fr.oddTypes hcell.distance

#print axioms Binary73.excludes_leaf008
end Binary73
