import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf23 : Pf := (.s [] 1 1329227995784915872903807060280344576 (.h [] 24) (.h [] 25))

theorem run23 : run d ents 23 (ents.getD 23 []) pf23 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
