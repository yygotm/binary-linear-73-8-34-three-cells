import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf153 : Pf := (.s [(0, 0, 27)] 0 842137699 (.h [] 154) (.h [] 456))

theorem run153 : run d ents 153 (ents.getD 153 []) pf153 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
