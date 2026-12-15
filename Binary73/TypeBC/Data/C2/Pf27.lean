import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf27 : Pf := (.s [(0, 1, 18)] 1 3397144962065177468423363420152700701251782285520770508400155967620 (.h [] 28) (.h [] 70))

theorem run27 : run d ents 27 (ents.getD 27 []) pf27 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
