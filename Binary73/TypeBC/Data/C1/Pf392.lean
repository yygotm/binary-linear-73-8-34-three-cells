import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf392 : Pf := (.s [(0, 0, 16), (0, 0, 17), (0, 0, 19), (0, 0, 21), (0, 0, 23), (0, 0, 26), (0, 0, 28)] 0 31067968540557727728492950863421163727762320949721057095233475486679040 (.h [] 393) (.h [] 400))

theorem run392 : run d ents 392 (ents.getD 392 []) pf392 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
