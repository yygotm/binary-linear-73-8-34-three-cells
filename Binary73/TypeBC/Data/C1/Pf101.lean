import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf101 : Pf := (.s [(0, 1, 18), (0, 1, 24)] 1 17716474614338007104981513312648205071050218577158588456143098376314252773884705 (.h [] 102) (.h [] 110))

theorem run101 : run d ents 101 (ents.getD 101 []) pf101 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
