import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf356 : Pf := (.s [(0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 28)] 1 1128098946875392 (.h [] 357) (.e [(0, 1, 15), (0, 1, 21), (0, 1, 24), (0, 1, 26), (0, 1, 27), (0, 15, 2), (0, 21, 2), (0, 24, 2), (0, 26, 2), (0, 27, 2)] 2))

theorem run356 : run d ents 356 (ents.getD 356 []) pf356 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
