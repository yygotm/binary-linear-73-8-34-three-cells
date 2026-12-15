import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf311 : Pf := (.s [(0, 1, 17), (0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 24, 2)] 2 2417870085973332058963968 (.h [] 312) (.h [] 314))

theorem run311 : run d ents 311 (ents.getD 311 []) pf311 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
