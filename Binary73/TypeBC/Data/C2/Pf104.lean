import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf104 : Pf := (.s [(0, 0, 25), (0, 0, 26)] 0 16384 (.h [] 105) (.h [] 108))

theorem run104 : run d ents 104 (ents.getD 104 []) pf104 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
