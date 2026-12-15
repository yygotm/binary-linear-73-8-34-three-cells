import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf400 : Pf := (.s [(0, 0, 17), (0, 0, 21)] 0 107839786668701213579111301943335341284421378843857746255405010386944 (.h [] 401) (.h [] 404))

theorem run400 : run d ents 400 (ents.getD 400 []) pf400 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
