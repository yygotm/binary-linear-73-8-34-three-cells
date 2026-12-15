import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf221 : Pf := (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 21, 2), (0, 24, 2), (0, 25, 2)] 1 309485009821345068724781056 (.h [] 222) (.h [] 225))

theorem run221 : run d ents 221 (ents.getD 221 []) pf221 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
