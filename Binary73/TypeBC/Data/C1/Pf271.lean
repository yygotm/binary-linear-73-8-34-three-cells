import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf271 : Pf := (.s [(0, 1, 16), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 26), (0, 1, 28)] 2 17716620410450592707089410838872199357986162932036303799715183519024143779497219 (.s [] 2 173623953869026501016101331377050198409687129718767878281659125280985317633 (.e [(0, 2, 19), (0, 2, 23), (0, 19, 1), (0, 23, 1)] 1) (.e [(0, 2, 16), (0, 2, 28), (0, 16, 1), (0, 28, 1)] 1)) (.h [] 272))

theorem run271 : run d ents 271 (ents.getD 271 []) pf271 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
