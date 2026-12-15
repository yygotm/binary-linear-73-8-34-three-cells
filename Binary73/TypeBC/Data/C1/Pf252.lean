import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf252 : Pf := (.s [] 1 1329227995784915872903807060280344576 (.h [] 253) (.h [] 255))

theorem run252 : run d ents 252 (ents.getD 252 []) pf252 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
