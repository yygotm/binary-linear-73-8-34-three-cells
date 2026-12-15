import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf115 : Pf := (.s [(0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 17, 2)] 1 79228162551157825740963053572 (.h [] 116) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 15, 2), (0, 17, 2), (0, 19, 2), (0, 21, 2), (0, 23, 2)] 2))

theorem run115 : run d ents 115 (ents.getD 115 []) pf115 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
