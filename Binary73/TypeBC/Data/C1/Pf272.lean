import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf272 : Pf := (.s [(0, 2, 15), (0, 2, 16), (0, 2, 17), (0, 2, 18), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 22), (0, 2, 23), (0, 2, 24), (0, 2, 26), (0, 2, 27), (0, 2, 28)] 1 4503668347240448 (.h [] 273) (.h [] 276))

theorem run272 : run d ents 272 (ents.getD 272 []) pf272 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
