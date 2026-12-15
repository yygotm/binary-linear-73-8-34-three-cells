import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf436 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 22, 2), (0, 23, 2)] 2 1208925819615728686334208 (.h [] 437) (.h [] 445))

theorem run436 : run d ents 436 (ents.getD 436 []) pf436 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
