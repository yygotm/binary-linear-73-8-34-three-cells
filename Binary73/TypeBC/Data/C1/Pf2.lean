import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf2 : Pf := (.s [(0, 0, 18), (0, 0, 24)] 0 17716474614338007104981513312648205071050218577158588456143098376314252773884705 (.h [] 3) (.h [] 98))

theorem run2 : run d ents 2 (ents.getD 2 []) pf2 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
