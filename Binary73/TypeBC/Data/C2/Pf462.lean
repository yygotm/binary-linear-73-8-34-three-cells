import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf462 : Pf := (.s [(0, 1, 21), (0, 21, 2), (0, 2, 22)] 1 3396322209780003747268831910605045834004032941289943586028939902976 (.h [] 463) (.e [(0, 1, 16), (0, 1, 17), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 16, 2), (0, 17, 2), (0, 23, 2), (0, 24, 2), (0, 25, 2), (0, 2, 18), (0, 2, 19), (0, 2, 20), (0, 2, 25), (0, 2, 26), (0, 18, 1), (0, 19, 1), (0, 20, 1), (0, 25, 1), (0, 26, 1)] 1))

theorem run462 : run d ents 462 (ents.getD 462 []) pf462 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
