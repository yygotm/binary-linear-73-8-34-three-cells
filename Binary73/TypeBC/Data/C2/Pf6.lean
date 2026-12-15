import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf6 : Pf := (.s [(0, 0, 20), (0, 0, 28)] 0 4096 (.h [] 7) (.h [] 16))

theorem run6 : run d ents 6 (ents.getD 6 []) pf6 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
