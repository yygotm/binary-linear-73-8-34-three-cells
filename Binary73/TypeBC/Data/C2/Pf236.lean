import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf236 : Pf := (.s [(0, 1, 18)] 1 3397144962065177468423363420152700701251782285520770508400155967620 (.h [] 237) (.h [] 257))

theorem run236 : run d ents 236 (ents.getD 236 []) pf236 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
