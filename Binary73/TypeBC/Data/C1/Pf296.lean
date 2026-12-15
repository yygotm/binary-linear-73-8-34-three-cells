import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf296 : Pf := (.s [(0, 1, 15), (0, 1, 18), (0, 1, 20), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 15, 2), (0, 18, 2), (0, 22, 2)] 1 29152976582008181365767070241350331893943441636125759672007985457945117698 (.h [] 297) (.e [(0, 1, 19), (0, 1, 23), (0, 1, 26), (0, 19, 2), (0, 23, 2), (0, 26, 2)] 2))

theorem run296 : run d ents 296 (ents.getD 296 []) pf296 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
