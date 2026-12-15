import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf124 : Pf := (.s [(0, 1, 20), (0, 20, 2)] 1 6129982163463555433433388108601236734510985569758085120 (.e [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 27), (0, 22, 2), (0, 24, 2), (0, 25, 2), (0, 27, 2)] 2) (.h [] 125))

theorem run124 : run d ents 124 (ents.getD 124 []) pf124 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
