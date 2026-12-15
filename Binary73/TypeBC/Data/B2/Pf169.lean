import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf169 : Pf := (.s [(0, 4, 15)] 4 1118500 (.h [] 170) (.h [] 173))

theorem run169 : run d ents 169 (ents.getD 169 []) pf169 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
