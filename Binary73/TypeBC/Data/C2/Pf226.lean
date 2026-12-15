import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf226 : Pf := (.s [(0, 0, 21), (0, 0, 24), (0, 0, 25), (0, 0, 28)] 0 131072 (.h [] 227) (.h [] 282))

theorem run226 : run d ents 226 (ents.getD 226 []) pf226 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
