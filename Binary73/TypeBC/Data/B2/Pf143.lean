import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf143 : Pf := (.s [(0, 1, 17), (0, 1, 20), (0, 1, 22), (0, 1, 24), (0, 1, 26), (0, 1, 28)] 1 2 (.h [] 144) (.h [] 147))

theorem run143 : run d ents 143 (ents.getD 143 []) pf143 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
