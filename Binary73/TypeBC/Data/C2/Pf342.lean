import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf342 : Pf := (.s [(0, 4, 18), (0, 18, 3), (0, 18, 6)] 4 327815390337812982221929972643929018631775474969302955458953296 (.h [] 343) (.h [] 344))

theorem run342 : run d ents 342 (ents.getD 342 []) pf342 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
