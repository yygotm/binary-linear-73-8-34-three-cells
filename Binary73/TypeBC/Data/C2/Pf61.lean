import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf61 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 17, 2), (0, 19, 2)] 1 16777216 (.h [] 62) (.h [] 65))

theorem run61 : run d ents 61 (ents.getD 61 []) pf61 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
