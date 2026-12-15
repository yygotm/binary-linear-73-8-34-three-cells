import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf92 : Pf := (.s [(0, 0, 17), (0, 0, 19), (0, 0, 27)] 0 2656331146614175432704 (.h [] 93) (.h [] 94))

theorem run92 : run d ents 92 (ents.getD 92 []) pf92 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
