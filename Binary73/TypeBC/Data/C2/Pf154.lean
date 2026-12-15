import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf154 : Pf := (.s [(0, 0, 16), (0, 0, 19), (0, 0, 21), (0, 0, 23), (0, 0, 25)] 0 270532642 (.h [] 155) (.h [] 181))

theorem run154 : run d ents 154 (ents.getD 154 []) pf154 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
