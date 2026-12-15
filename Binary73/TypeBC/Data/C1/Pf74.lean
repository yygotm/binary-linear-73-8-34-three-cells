import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf74 : Pf := (.s [(0, 2, 22), (0, 2, 23), (0, 2, 25), (0, 2, 28)] 2 29152976582008181365767070241350331893943441636125844748391697386895852674 (.e [(0, 2, 15), (0, 2, 17), (0, 2, 21), (0, 2, 26), (0, 2, 27), (0, 15, 0), (0, 17, 0), (0, 21, 0), (0, 26, 0), (0, 27, 0)] 0) (.h [] 75))

theorem run74 : run d ents 74 (ents.getD 74 []) pf74 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
