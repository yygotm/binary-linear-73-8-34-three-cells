import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf507 : Pf := (.s [(0, 1, 23)] 1 504685969034228004136663111135935969319900625536026967369987649392246259258781942914 (.h [] 508) (.h [] 529))

theorem run507 : run d ents 507 (ents.getD 507 []) pf507 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
