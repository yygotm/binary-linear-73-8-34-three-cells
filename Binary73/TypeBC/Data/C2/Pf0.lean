import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf0 : Pf := (.s [(0, 0, 16), (0, 15, 2)] 0 7680425884 (.h [] 1) (.h [] 153))

theorem run0 : run d ents 0 (ents.getD 0 []) pf0 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
