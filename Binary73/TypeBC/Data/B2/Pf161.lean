import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf161 : Pf := (.s [(0, 4, 15)] 4 2236937 (.h [] 162) (.h [] 165))

theorem run161 : run d ents 161 (ents.getD 161 []) pf161 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
