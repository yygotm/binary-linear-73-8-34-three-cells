import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf14 : Pf := (.s [(0, 0, 17), (0, 0, 21)] 0 441711766194596082395824375185729628956870974218904739530401550323154944 (.h [] 15) (.h [] 17))

theorem run14 : run d ents 14 (ents.getD 14 []) pf14 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
