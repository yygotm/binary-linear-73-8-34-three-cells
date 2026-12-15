import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf147 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28)] 4 5592422 (.h [] 148) (.h [] 149))

theorem run147 : run d ents 147 (ents.getD 147 []) pf147 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
