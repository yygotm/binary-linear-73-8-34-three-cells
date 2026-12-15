import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf248 : Pf := (.s [(0, 1, 16), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 16, 2), (0, 26, 2)] 1 17716417633520141672407028970470580957455859301464948906079895694662467465052160 (.e [(0, 1, 20), (0, 1, 22), (0, 1, 28), (0, 20, 2), (0, 22, 2), (0, 28, 2)] 2) (.h [] 249))

theorem run248 : run d ents 248 (ents.getD 248 []) pf248 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
