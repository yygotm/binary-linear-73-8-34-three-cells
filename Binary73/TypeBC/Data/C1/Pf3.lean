import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf3 : Pf := (.s [(0, 0, 15), (0, 0, 20), (0, 0, 22), (0, 0, 25)] 0 56980817865432574484342177624113594359275693639550063202681651785308832545 (.h [] 4) (.h [] 67))

theorem run3 : run d ents 3 (ents.getD 3 []) pf3 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
