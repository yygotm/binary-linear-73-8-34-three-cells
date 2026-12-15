import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf468 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 25), (0, 21, 2), (0, 22, 2)] 1 212270138111250234204301994412815387601501394924276430734482228360 (.h [] 469) (.h [] 475))

theorem run468 : run d ents 468 (ents.getD 468 []) pf468 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
