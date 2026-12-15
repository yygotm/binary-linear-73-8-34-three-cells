import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf70 : Pf := (.s [(0, 1, 16), (0, 1, 20)] 1 200867255628833650743534082648045044196095588178612716638241 (.h [] 71) (.h [] 95))

theorem run70 : run d ents 70 (ents.getD 70 []) pf70 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
