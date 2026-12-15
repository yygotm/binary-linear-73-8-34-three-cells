import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf77 : Pf := (.s [(0, 0, 17), (0, 0, 19), (0, 0, 23), (0, 0, 27)] 0 589824 (.h [] 78) (.h [] 79))

theorem run77 : run d ents 77 (ents.getD 77 []) pf77 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
