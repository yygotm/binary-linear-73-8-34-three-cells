import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf78 : Pf := (.s [(0, 4, 21), (0, 4, 22), (0, 4, 24), (0, 4, 25), (0, 4, 26), (0, 4, 28), (0, 21, 6), (0, 22, 6), (0, 24, 6), (0, 25, 6), (0, 26, 6), (0, 28, 6)] 4 512 (.h [] 79) (.h [] 81))

theorem run78 : run d ents 78 (ents.getD 78 []) pf78 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
