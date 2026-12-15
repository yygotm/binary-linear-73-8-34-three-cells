import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf487 : Pf := (.s [(0, 1, 21), (0, 21, 2)] 1 173592885900485943288372838426186777245959367397818157224563891805498638593 (.h [] 488) (.h [] 496))

theorem run487 : run d ents 487 (ents.getD 487 []) pf487 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
