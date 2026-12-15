import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf296 : Pf := (.s [(0, 1, 19), (0, 1, 25), (0, 25, 2), (0, 2, 20)] 1 348459777551007265913478828466612891287552 (.e [(0, 1, 15), (0, 1, 19), (0, 1, 21), (0, 1, 28), (0, 15, 2), (0, 19, 2), (0, 21, 2), (0, 28, 2)] 2) (.h [] 297))

theorem run296 : run d ents 296 (ents.getD 296 []) pf296 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
