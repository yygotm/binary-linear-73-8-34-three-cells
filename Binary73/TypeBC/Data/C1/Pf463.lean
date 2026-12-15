import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf463 : Pf := (.s [(0, 2, 19), (0, 2, 20), (0, 2, 23), (0, 2, 24), (0, 2, 25), (0, 2, 26), (0, 26, 0), (0, 26, 1)] 2 29152976568843341438124408762258155511153484298447712809006502321329274882 (.h [] 464) (.e [(0, 2, 15), (0, 2, 16), (0, 2, 27), (0, 2, 28), (0, 15, 0), (0, 16, 0), (0, 27, 1), (0, 28, 1), (0, 0, 25), (0, 1, 25)] 25))

theorem run463 : run d ents 463 (ents.getD 463 []) pf463 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
