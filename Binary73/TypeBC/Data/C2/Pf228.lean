import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf228 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 327815390337812982221929972643929018631775474969302955458953296 (.h [] 229) (.h [] 230))

theorem run228 : run d ents 228 (ents.getD 228 []) pf228 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
