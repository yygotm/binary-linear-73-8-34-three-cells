import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf54 : Pf := (.s [(0, 4, 22), (0, 4, 23), (0, 4, 24), (0, 4, 26), (0, 4, 27), (0, 4, 28), (0, 22, 6), (0, 23, 6), (0, 24, 6), (0, 26, 6), (0, 27, 6), (0, 28, 6)] 4 32 (.h [] 55) (.h [] 57))

theorem run54 : run d ents 54 (ents.getD 54 []) pf54 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
