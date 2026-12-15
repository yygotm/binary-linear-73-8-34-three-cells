import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf291 : Pf := (.s [(0, 0, 15)] 0 694752535437382185232720286107294211441638689669132521620465525863418681098240 (.h [] 292) (.h [] 294))

theorem run291 : run d ents 291 (ents.getD 291 []) pf291 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
