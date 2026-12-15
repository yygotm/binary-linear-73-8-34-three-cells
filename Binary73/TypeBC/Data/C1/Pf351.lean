import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf351 : Pf := (.s [(0, 1, 23)] 1 504685969034228004136663111135935969319900625536026967369987649392246259258781942914 (.h [] 352) (.h [] 373))

theorem run351 : run d ents 351 (ents.getD 351 []) pf351 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
