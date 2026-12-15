import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf59 : Pf := (.s [(0, 1, 20), (0, 20, 2)] 1 6129982163463555433433388108601236734510985569758085120 (.e [(0, 1, 22), (0, 1, 24), (0, 1, 26), (0, 1, 27), (0, 22, 2), (0, 24, 2), (0, 26, 2), (0, 27, 2)] 2) (.h [] 60))

theorem run59 : run d ents 59 (ents.getD 59 []) pf59 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
