import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf469 : Pf := (.s [(0, 1, 16), (0, 1, 17), (0, 1, 23), (0, 1, 24), (0, 23, 2), (0, 24, 2)] 1 748288838661882154748043636821459015997490836030600 (.h [] 470) (.h [] 471))

theorem run469 : run d ents 469 (ents.getD 469 []) pf469 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
