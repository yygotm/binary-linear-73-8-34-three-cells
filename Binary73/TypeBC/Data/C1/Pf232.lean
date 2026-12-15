import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf232 : Pf := (.s [(0, 0, 15), (0, 0, 27)] 0 36029346774777856 (.h [] 233) (.h [] 234))

theorem run232 : run d ents 232 (ents.getD 232 []) pf232 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
