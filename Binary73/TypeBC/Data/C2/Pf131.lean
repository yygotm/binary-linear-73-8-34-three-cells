import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf131 : Pf := (.s [(0, 1, 16), (0, 1, 20), (0, 16, 2), (0, 20, 2)] 1 200867255628833650743534082648045044196095588178612716638241 (.h [] 132) (.h [] 140))

theorem run131 : run d ents 131 (ents.getD 131 []) pf131 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
