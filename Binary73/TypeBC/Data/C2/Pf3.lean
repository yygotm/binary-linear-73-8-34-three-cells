import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf3 : Pf := (.s [(1, 0, 1), (1, 0, 3), (1, 0, 4), (1, 0, 5), (1, 0, 7), (1, 0, 8), (1, 0, 9), (1, 0, 11), (0, 0, 15), (0, 0, 18), (0, 0, 24), (0, 0, 28)] 0 38912 (.h [] 4) (.h [] 18))

theorem run3 : run d ents 3 (ents.getD 3 []) pf3 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
