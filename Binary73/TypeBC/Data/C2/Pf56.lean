import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf56 : Pf := (.s [(1, 2, 4), (1, 2, 5), (0, 2, 15), (0, 2, 18), (0, 2, 21), (0, 2, 24), (0, 2, 25), (0, 2, 28), (0, 15, 3)] 2 144115188075855872 (.h [] 57) (.h [] 58))

theorem run56 : run d ents 56 (ents.getD 56 []) pf56 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
