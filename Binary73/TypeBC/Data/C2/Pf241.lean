import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf241 : Pf := (.s [(0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 22, 2)] 1 79228162551157825740963053572 (.h [] 242) (.e [(0, 1, 15), (0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 26), (0, 15, 2), (0, 21, 2), (0, 23, 2), (0, 25, 2), (0, 26, 2)] 2))

theorem run241 : run d ents 241 (ents.getD 241 []) pf241 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
