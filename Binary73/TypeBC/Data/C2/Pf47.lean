import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf47 : Pf := (.s [(0, 2, 21), (0, 2, 25)] 2 18446744073709551616 (.h [] 48) (.h [] 51))

theorem run47 : run d ents 47 (ents.getD 47 []) pf47 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
