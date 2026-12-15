import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf243 : Pf := (.s [(0, 1, 17), (0, 1, 21)] 1 441711766194596082395824375185729628956870974218904739530401550323154944 (.h [] 244) (.h [] 246))

theorem run243 : run d ents 243 (ents.getD 243 []) pf243 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
