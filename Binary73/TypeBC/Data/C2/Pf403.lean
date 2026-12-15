import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf403 : Pf := (.s [(0, 2, 22), (0, 2, 23), (0, 2, 26), (0, 2, 27)] 2 158456325028528675187087900672 (.h [] 404) (.h [] 406))

theorem run403 : run d ents 403 (ents.getD 403 []) pf403 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
