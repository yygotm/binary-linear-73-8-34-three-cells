import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf33 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 28), (0, 17, 2), (0, 23, 2), (0, 2, 17), (0, 2, 21)] 2 18889465931478580854784 (.h [] 34) (.h [] 35))

theorem run33 : run d ents 33 (ents.getD 33 []) pf33 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
