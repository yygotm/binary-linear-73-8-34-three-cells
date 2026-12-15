import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf165 : Pf := (.s [(0, 0, 16), (0, 0, 17), (0, 0, 19), (0, 0, 21), (0, 0, 23), (0, 0, 26), (0, 0, 28)] 1 388557469437010785520426967371781092818121484884979123544238454824034117888303379257 (.h [] 166) (.h [] 206))

theorem run165 : run d ents 165 (ents.getD 165 []) pf165 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
