import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf317 : Pf := (.s [(0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 24, 2), (0, 28, 2)] 1 79228162551157825740963053572 (.h [] 318) (.e [(0, 1, 15), (0, 1, 21), (0, 1, 26), (0, 15, 2), (0, 21, 2), (0, 26, 2)] 2))

theorem run317 : run d ents 317 (ents.getD 317 []) pf317 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
