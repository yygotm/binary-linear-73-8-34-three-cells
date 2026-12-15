import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf166 : Pf := (.s [(0, 1, 27)] 1 137589867095645622985534117661676560396519200277409443844242753887842456212788020001 (.h [] 167) (.h [] 184))

theorem run166 : run d ents 166 (ents.getD 166 []) pf166 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
