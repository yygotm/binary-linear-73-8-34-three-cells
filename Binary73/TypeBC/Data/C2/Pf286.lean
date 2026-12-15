import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf286 : Pf := (.s [(0, 1, 20), (0, 1, 21), (0, 21, 2)] 1 43556142965880123323625544400519393705984 (.h [] 287) (.s [(0, 1, 17)] 1 182687704666362864775460604089535377456993665024 (.e [(0, 1, 15), (0, 1, 17), (0, 1, 23), (0, 15, 2), (0, 17, 2), (0, 23, 2)] 2) (.s [(0, 1, 19), (0, 1, 21), (0, 19, 2), (0, 2, 17)] 1 16 (.e [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 21, 2), (0, 24, 2), (0, 25, 2), (0, 26, 2)] 2) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 15, 2), (0, 17, 2), (0, 19, 2)] 2))))

theorem run286 : run d ents 286 (ents.getD 286 []) pf286 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
