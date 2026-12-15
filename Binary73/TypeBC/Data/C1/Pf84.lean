import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf84 : Pf := (.s [(0, 0, 23), (0, 0, 25), (0, 0, 27)] 0 3062541302288446171170371466885913903104 (.h [] 85) (.h [] 86))

theorem run84 : run d ents 84 (ents.getD 84 []) pf84 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
