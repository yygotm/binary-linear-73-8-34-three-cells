import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf186 : Pf := (.s [(0, 1, 18)] 1 3397144962065177468423363420152700701251782285520770508400155967620 (.h [] 187) (.h [] 205))

theorem run186 : run d ents 186 (ents.getD 186 []) pf186 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
