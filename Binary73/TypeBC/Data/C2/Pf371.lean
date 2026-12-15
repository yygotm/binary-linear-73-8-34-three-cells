import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf371 : Pf := (.s [(0, 1, 16), (0, 1, 20)] 1 200867255628833650743534082648045044196095588178612716638241 (.h [] 372) (.h [] 427))

theorem run371 : run d ents 371 (ents.getD 371 []) pf371 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
