import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf207 : Pf := (.s [(0, 1, 17)] 1 29184044550548739093495563192213753057671203957075480729103218933431796738 (.h [] 208) (.h [] 216))

theorem run207 : run d ents 207 (ents.getD 207 []) pf207 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
