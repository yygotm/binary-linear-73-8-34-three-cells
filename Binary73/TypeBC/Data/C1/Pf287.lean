import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf287 : Pf := (.s [(0, 0, 15)] 0 1685048088715863770396416278116494904896524266612206757230097203200 (.h [] 288) (.h [] 290))

theorem run287 : run d ents 287 (ents.getD 287 []) pf287 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
