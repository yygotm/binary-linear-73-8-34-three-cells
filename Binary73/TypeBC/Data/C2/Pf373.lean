import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf373 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 10889035741470030830827996445088851951648 (.h [] 374) (.h [] 381))

theorem run373 : run d ents 373 (ents.getD 373 []) pf373 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
