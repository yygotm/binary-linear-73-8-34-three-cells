import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf135 : Pf := (.s [] 0 1329227995784915872903807060280344576 (.h [] 136) (.h [] 138))

theorem run135 : run d ents 135 (ents.getD 135 []) pf135 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
