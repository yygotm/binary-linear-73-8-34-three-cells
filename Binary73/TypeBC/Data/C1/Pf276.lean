import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf276 : Pf := (.s [(0, 1, 15), (0, 1, 27)] 1 36029346774777856 (.h [] 277) (.h [] 278))

theorem run276 : run d ents 276 (ents.getD 276 []) pf276 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
