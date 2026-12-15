import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf487 : Pf := (.s [(0, 1, 16), (0, 1, 20), (0, 16, 2), (0, 20, 2)] 1 200867255628833650743534082648045044196095588178612716638241 (.h [] 488) (.s [(0, 1, 16), (0, 16, 2), (0, 2, 18), (0, 2, 21), (0, 2, 25), (0, 18, 1), (0, 21, 1), (0, 25, 1), (0, 1, 17), (0, 17, 2)] 1 309485009821345103084519424 (.e [(0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 22, 2), (0, 23, 2), (0, 24, 2)] 2) (.e [(0, 1, 21), (0, 1, 22), (0, 21, 2), (0, 22, 2)] 2)))

theorem run487 : run d ents 487 (ents.getD 487 []) pf487 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
