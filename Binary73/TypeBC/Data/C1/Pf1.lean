import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf1 : Pf := (.s [(0, 0, 27)] 0 137589867095645622985534117661676560396519200277409443844242753887842456212788020001 (.h [] 2) (.h [] 162))

theorem run1 : run d ents 1 (ents.getD 1 []) pf1 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
