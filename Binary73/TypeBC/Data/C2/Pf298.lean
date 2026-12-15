import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf298 : Pf := (.s [(0, 1, 23), (0, 1, 26)] 1 20282409603651670423947251286016 (.h [] 299) (.e [(0, 1, 17), (0, 1, 21), (0, 17, 2), (0, 21, 2)] 2))

theorem run298 : run d ents 298 (ents.getD 298 []) pf298 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
