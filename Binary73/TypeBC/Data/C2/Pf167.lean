import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf167 : Pf := (.s [(0, 1, 16), (0, 1, 17), (0, 1, 23), (0, 1, 24), (0, 16, 2), (0, 17, 2), (0, 23, 2), (0, 24, 2)] 1 748288838661882154748043636821459015997490836030600 (.h [] 168) (.h [] 169))

theorem run167 : run d ents 167 (ents.getD 167 []) pf167 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
