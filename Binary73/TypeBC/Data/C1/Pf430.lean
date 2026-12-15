import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf430 : Pf := (.s [(0, 1, 26), (0, 1, 27)] 1 30591344106343093449705299641912095804350637875471078046351075551053687656280000580 (.h [] 431) (.h [] 443))

theorem run430 : run d ents 430 (ents.getD 430 []) pf430 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
