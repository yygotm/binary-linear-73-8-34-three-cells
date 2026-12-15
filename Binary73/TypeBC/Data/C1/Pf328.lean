import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf328 : Pf := (.s [(0, 0, 15), (0, 0, 18), (0, 0, 20), (0, 0, 22), (0, 0, 24), (0, 0, 25)] 0 29152976582008181365767070241350331893943441636125759672007985457945117698 (.h [] 329) (.h [] 392))

theorem run328 : run d ents 328 (ents.getD 328 []) pf328 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
