import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf142 : Pf := (.s [(1, 1, 2), (1, 1, 5), (1, 1, 9), (1, 1, 10), (0, 1, 15), (0, 1, 16), (0, 1, 17), (0, 1, 18), (0, 1, 19), (0, 1, 20), (0, 2, 18), (0, 9, 18), (0, 10, 18)] 1 258 (.h [] 143) (.h [] 150))

theorem run142 : run d ents 142 (ents.getD 142 []) pf142 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
