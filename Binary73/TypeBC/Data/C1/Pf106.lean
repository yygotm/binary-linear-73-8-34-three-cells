import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf106 : Pf := (.s [] 0 1329227995784915872903807060280344576 (.h [] 107) (.h [] 108))

theorem run106 : run d ents 106 (ents.getD 106 []) pf106 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
