import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf88 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 16), (0, 2, 17), (0, 2, 18), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 22), (0, 2, 24), (0, 2, 25), (0, 2, 26), (0, 2, 28)] 2 288230376151711744 (.h [] 89) (.h [] 91))

theorem run88 : run d ents 88 (ents.getD 88 []) pf88 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
