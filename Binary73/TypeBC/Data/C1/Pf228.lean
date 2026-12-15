import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf228 : Pf := (.s [(0, 0, 16), (0, 0, 17), (0, 0, 19), (0, 0, 21), (0, 0, 23), (0, 0, 26), (0, 0, 28)] 0 4503668347240448 (.h [] 229) (.h [] 232))

theorem run228 : run d ents 228 (ents.getD 228 []) pf228 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
