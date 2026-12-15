import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf408 : Pf := (.s [(0, 0, 16), (0, 0, 17), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 26)] 0 14245204565088417060357906978143980334407940123683036638561058005358479364 (.h [] 409) (.h [] 472))

theorem run408 : run d ents 408 (ents.getD 408 []) pf408 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
