import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf246 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 22, 2), (0, 23, 2), (0, 25, 2)] 2 9671406556917033397911552 (.h [] 247) (.h [] 249))

theorem run246 : run d ents 246 (ents.getD 246 []) pf246 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
