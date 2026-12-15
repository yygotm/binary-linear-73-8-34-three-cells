import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf133 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 10889035741470030830827996445088851951648 (.e [(0, 1, 22), (0, 1, 25), (0, 1, 27), (0, 22, 2), (0, 25, 2), (0, 27, 2)] 2) (.h [] 134))

theorem run133 : run d ents 133 (ents.getD 133 []) pf133 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
