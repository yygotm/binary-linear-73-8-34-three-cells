import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf323 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 22, 2), (0, 24, 2)] 2 20282409603651670423947251549184 (.h [] 324) (.h [] 332))

theorem run323 : run d ents 323 (ents.getD 323 []) pf323 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
