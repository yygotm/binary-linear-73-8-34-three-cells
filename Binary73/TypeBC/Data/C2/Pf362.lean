import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf362 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 22, 2), (0, 24, 2), (0, 26, 2)] 2 4835703350516110736752640 (.h [] 363) (.h [] 368))

theorem run362 : run d ents 362 (ents.getD 362 []) pf362 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
