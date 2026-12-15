import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf401 : Pf := (.s [(0, 0, 18), (0, 0, 26)] 0 98271276558025123042229003116013576399551646210023489536 (.h [] 402) (.h [] 403))

theorem run401 : run d ents 401 (ents.getD 401 []) pf401 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
