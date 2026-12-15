import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf335 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 23, 2), (0, 2, 22), (0, 2, 26)] 2 5212579269347405118569072755212288 (.h [] 336) (.h [] 350))

theorem run335 : run d ents 335 (ents.getD 335 []) pf335 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
