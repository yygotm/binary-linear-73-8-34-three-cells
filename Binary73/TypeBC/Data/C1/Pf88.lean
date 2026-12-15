import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf88 : Pf := (.s [(0, 0, 19), (0, 0, 21), (0, 0, 23), (0, 0, 27)] 0 9223372071214514176 (.h [] 89) (.h [] 90))

theorem run88 : run d ents 88 (ents.getD 88 []) pf88 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
