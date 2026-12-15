import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf460 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 21, 2)] 1 19283258255165469542466468978748875799989452484622540031262720 (.h [] 461) (.h [] 462))

theorem run460 : run d ents 460 (ents.getD 460 []) pf460 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
