import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf206 : Pf := (.s [(0, 1, 27), (0, 27, 2)] 1 1554111422657861012798893153587349246044068190946068783825622484220377061697545880770 (.h [] 207) (.h [] 224))

theorem run206 : run d ents 206 (ents.getD 206 []) pf206 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
