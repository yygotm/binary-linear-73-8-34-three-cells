import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf166 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 25)] 1 212270138111250234204301994412815387601501394924276430734482228360 (.h [] 167) (.h [] 170))

theorem run166 : run d ents 166 (ents.getD 166 []) pf166 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
