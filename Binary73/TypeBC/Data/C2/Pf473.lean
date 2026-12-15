import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf473 : Pf := (.s [(0, 1, 19), (0, 1, 20), (0, 1, 23), (0, 1, 24)] 1 20282409603651670423947251286016 (.h [] 474) (.s [(0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 25, 2)] 1 324518553658426726783156020576256 (.e [(0, 1, 18), (0, 1, 19), (0, 1, 20), (0, 1, 25), (0, 18, 2), (0, 19, 2), (0, 20, 2), (0, 25, 2)] 2) (.e [(0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 25, 2), (0, 26, 2), (0, 27, 2), (0, 28, 2)] 2)))

theorem run473 : run d ents 473 (ents.getD 473 []) pf473 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
