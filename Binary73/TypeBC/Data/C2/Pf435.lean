import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf435 : Pf := (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 24, 2), (0, 28, 2), (0, 2, 21), (0, 2, 25)] 1 309485009821345068724781056 (.h [] 436) (.h [] 446))

theorem run435 : run d ents 435 (ents.getD 435 []) pf435 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
