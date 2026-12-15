import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf128 : Pf := (.s [] 0 1329227995784915872903807060280344576 (.h [] 129) (.h [] 130))

theorem run128 : run d ents 128 (ents.getD 128 []) pf128 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
