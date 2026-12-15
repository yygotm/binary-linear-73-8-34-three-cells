import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf452 : Pf := (.s [(0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24), (0, 0, 25), (0, 0, 26), (0, 0, 27), (0, 0, 28)] 1 7161237545848677820716140336353596126016382501341983168372993460224 (.h [] 453) (.h [] 454))

theorem run452 : run d ents 452 (ents.getD 452 []) pf452 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
