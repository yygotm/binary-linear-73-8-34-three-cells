import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf73 : Pf := (.s [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 22, 2), (0, 26, 2), (0, 27, 2), (0, 2, 20)] 1 10889035741470030830827987437889597210624 (.h [] 74) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 23), (0, 1, 25), (0, 15, 2), (0, 17, 2), (0, 23, 2), (0, 25, 2)] 2))

theorem run73 : run d ents 73 (ents.getD 73 []) pf73 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
