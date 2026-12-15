import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf43 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 22, 2), (0, 23, 2)] 2 20282409603670189225614998765568 (.h [] 44) (.h [] 56))

theorem run43 : run d ents 43 (ents.getD 43 []) pf43 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
