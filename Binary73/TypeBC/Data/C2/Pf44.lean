import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf44 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 18), (0, 2, 24), (0, 2, 28)] 2 72057594037927936 (.h [] 45) (.h [] 47))

theorem run44 : run d ents 44 (ents.getD 44 []) pf44 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
