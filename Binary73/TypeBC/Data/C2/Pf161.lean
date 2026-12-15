import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf161 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 21, 2), (0, 22, 2)] 1 19283258255165469542466468978748875799989452484622540031262720 (.h [] 162) (.h [] 165))

theorem run161 : run d ents 161 (ents.getD 161 []) pf161 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
