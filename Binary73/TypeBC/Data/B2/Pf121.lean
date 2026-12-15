import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf121 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20)] 4 9 (.h [] 122) (.h [] 125))

theorem run121 : run d ents 121 (ents.getD 121 []) pf121 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
