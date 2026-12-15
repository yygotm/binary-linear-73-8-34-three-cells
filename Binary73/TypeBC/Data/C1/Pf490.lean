import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf490 : Pf := (.s [(0, 2, 15), (0, 2, 16), (0, 2, 17), (0, 2, 18), (0, 2, 19), (0, 2, 20), (0, 18, 0), (0, 18, 1)] 2 105312291668557186697918201918876119805668924557398187431052705792 (.h [] 491) (.e [(0, 2, 23), (0, 2, 24), (0, 2, 27), (0, 2, 28), (0, 23, 0), (0, 24, 0), (0, 27, 1), (0, 28, 1), (0, 0, 17), (0, 1, 17)] 17))

theorem run490 : run d ents 490 (ents.getD 490 []) pf490 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
