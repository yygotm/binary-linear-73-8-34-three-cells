import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf309 : Pf := (.s [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 22, 2), (0, 25, 2), (0, 2, 26)] 1 365375409332725729550921208179070755068601958400 (.h [] 310) (.e [(0, 1, 15), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 15, 2), (0, 23, 2), (0, 24, 2), (0, 25, 2)] 2))

theorem run309 : run d ents 309 (ents.getD 309 []) pf309 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
