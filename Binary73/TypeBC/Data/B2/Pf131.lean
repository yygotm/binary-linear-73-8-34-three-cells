import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf131 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20)] 4 144 (.h [] 132) (.h [] 137))

theorem run131 : run d ents 131 (ents.getD 131 []) pf131 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
