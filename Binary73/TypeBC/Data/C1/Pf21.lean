import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf21 : Pf := (.s [(0, 2, 17), (0, 2, 18), (0, 2, 23), (0, 2, 24), (0, 2, 27), (0, 2, 28), (0, 18, 0), (0, 18, 1)] 2 52656145834278593348959100975388795852255266142274200382652547072 (.h [] 22) (.e [(0, 2, 15), (0, 2, 16), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 25), (0, 15, 0), (0, 16, 0), (0, 19, 1), (0, 20, 1), (0, 21, 1), (0, 25, 0), (0, 0, 17), (0, 1, 17)] 17))

theorem run21 : run d ents 21 (ents.getD 21 []) pf21 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
