import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf80 : Pf := (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28)] 1 65536 (.h [] 81) (.h [] 87))

theorem run80 : run d ents 80 (ents.getD 80 []) pf80 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
