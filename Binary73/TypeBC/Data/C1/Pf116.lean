import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf116 : Pf := (.s [] 0 1329227995784915872903807060280344576 (.h [] 117) (.h [] 119))

theorem run116 : run d ents 116 (ents.getD 116 []) pf116 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
