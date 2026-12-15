import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf99 : Pf := (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28)] 1 309485009821345068724781056 (.h [] 100) (.h [] 101))

theorem run99 : run d ents 99 (ents.getD 99 []) pf99 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
