import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf252 : Pf := (.s [(0, 1, 20), (0, 20, 2)] 1 6129982163463555433433388108601236734510985569758085120 (.e [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 22, 2), (0, 24, 2), (0, 26, 2), (0, 27, 2), (0, 2, 19), (0, 2, 21), (0, 2, 24), (0, 2, 25), (0, 19, 1), (0, 21, 1), (0, 24, 1), (0, 25, 1)] 1) (.h [] 253))

theorem run252 : run d ents 252 (ents.getD 252 []) pf252 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
