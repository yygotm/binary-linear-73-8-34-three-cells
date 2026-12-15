import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf389 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 22, 2), (0, 23, 2), (0, 24, 2), (0, 25, 2)] 2 81129638414606969926165156855808 (.h [] 390) (.h [] 395))

theorem run389 : run d ents 389 (ents.getD 389 []) pf389 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
