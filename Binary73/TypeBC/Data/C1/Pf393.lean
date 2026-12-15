import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf393 : Pf := (.s [(0, 0, 17), (0, 0, 21)] 0 6739986666793790071134374510955021204071631283132787963734161096704 (.h [] 394) (.h [] 397))

theorem run393 : run d ents 393 (ents.getD 393 []) pf393 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
