import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf283 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 327815390337812982221929972643929018631775474969302955458953296 (.h [] 284) (.h [] 293))

theorem run283 : run d ents 283 (ents.getD 283 []) pf283 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
