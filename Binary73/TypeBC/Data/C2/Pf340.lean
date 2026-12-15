import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf340 : Pf := (.s [(0, 2, 16), (0, 2, 17), (0, 2, 19), (0, 2, 20)] 2 20282409603651670423947251286016 (.h [] 341) (.h [] 347))

theorem run340 : run d ents 340 (ents.getD 340 []) pf340 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
