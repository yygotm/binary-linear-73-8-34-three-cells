import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf24 : Pf := (.s [(0, 4, 17), (0, 4, 21), (0, 4, 22), (0, 4, 25), (0, 4, 26), (0, 17, 0), (0, 17, 8)] 4 131072 (.h [] 25) (.h [] 26))

theorem run24 : run d ents 24 (ents.getD 24 []) pf24 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
