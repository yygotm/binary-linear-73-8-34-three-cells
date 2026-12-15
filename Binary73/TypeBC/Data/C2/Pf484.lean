import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf484 : Pf := (.s [(0, 1, 18)] 1 3397144962065177468423363420152700701251782285520770508400155967620 (.h [] 485) (.h [] 487))

theorem run484 : run d ents 484 (ents.getD 484 []) pf484 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
