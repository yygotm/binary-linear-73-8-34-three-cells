import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf374 : Pf := (.s [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 22, 2), (0, 24, 2), (0, 25, 2), (0, 27, 2), (0, 2, 26)] 1 10889035741470030830827987437889597210624 (.h [] 375) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 15, 2), (0, 17, 2), (0, 19, 2)] 2))

theorem run374 : run d ents 374 (ents.getD 374 []) pf374 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
