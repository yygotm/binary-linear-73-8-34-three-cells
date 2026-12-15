import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf307 : Pf := (.s [(0, 1, 16), (0, 1, 17), (0, 1, 20), (0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 26), (0, 22, 2), (0, 23, 2), (0, 26, 2)] 1 14245204565088417060357906978143980334407940123683036638561058005358479364 (.h [] 308) (.e [(0, 1, 15), (0, 1, 18), (0, 1, 19), (0, 15, 2), (0, 18, 2), (0, 19, 2)] 2))

theorem run307 : run d ents 307 (ents.getD 307 []) pf307 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
