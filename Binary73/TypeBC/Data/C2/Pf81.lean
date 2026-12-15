import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf81 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 22, 2), (0, 23, 2), (0, 2, 21), (0, 2, 25)] 2 147576213185583120392 (.h [] 82) (.h [] 86))

theorem run81 : run d ents 81 (ents.getD 81 []) pf81 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
