import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf286 : Pf := (.s [(0, 2, 15), (0, 2, 16), (0, 2, 17), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 22), (0, 2, 23), (0, 2, 24), (0, 2, 25), (0, 2, 26), (0, 2, 27), (0, 2, 28)] 0 28644994755891023493717285619536966355378166128574641377738393387008 (.h [] 287) (.h [] 291))

theorem run286 : run d ents 286 (ents.getD 286 []) pf286 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
