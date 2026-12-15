import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf456 : Pf := (.s [(0, 0, 19), (0, 0, 21), (0, 0, 23), (0, 0, 25)] 0 1537598291968 (.h [] 457) (.h [] 480))

theorem run456 : run d ents 456 (ents.getD 456 []) pf456 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
