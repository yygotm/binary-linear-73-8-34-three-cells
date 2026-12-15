import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf181 : Pf := (.s [(0, 0, 15), (0, 0, 17), (0, 0, 18), (0, 0, 20)] 0 1179649 (.h [] 182) (.h [] 449))

theorem run181 : run d ents 181 (ents.getD 181 []) pf181 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
