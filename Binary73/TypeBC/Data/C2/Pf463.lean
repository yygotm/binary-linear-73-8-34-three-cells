import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf463 : Pf := (.s [(0, 1, 16), (0, 1, 17), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 25, 2)] 1 3369994136862864076449927671785347112832563157441252776649645096960 (.e [(0, 1, 18), (0, 1, 19), (0, 1, 20), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 18, 2), (0, 19, 2), (0, 20, 2), (0, 25, 2), (0, 26, 2), (0, 27, 2), (0, 28, 2)] 2) (.h [] 464))

theorem run463 : run d ents 463 (ents.getD 463 []) pf463 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
