import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf82 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 18), (0, 2, 24), (0, 2, 28)] 2 2251799813685256 (.h [] 83) (.h [] 85))

theorem run82 : run d ents 82 (ents.getD 82 []) pf82 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
