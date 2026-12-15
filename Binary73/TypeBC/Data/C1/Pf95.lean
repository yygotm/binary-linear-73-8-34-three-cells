import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf95 : Pf := (.s [(0, 0, 19), (0, 0, 25), (0, 0, 27)] 0 1042128803135845758812138865078191170679429861990765076355118256071218166759424 (.h [] 96) (.h [] 97))

theorem run95 : run d ents 95 (ents.getD 95 []) pf95 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
