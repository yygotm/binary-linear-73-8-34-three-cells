import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf120 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 23, 2), (1, 2, 4), (0, 2, 15), (0, 2, 16), (0, 2, 18), (0, 2, 19), (0, 2, 21), (0, 2, 22), (0, 2, 24), (0, 2, 25), (0, 2, 26), (0, 2, 28)] 2 18446744073709551616 (.h [] 121) (.h [] 123))

theorem run120 : run d ents 120 (ents.getD 120 []) pf120 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
