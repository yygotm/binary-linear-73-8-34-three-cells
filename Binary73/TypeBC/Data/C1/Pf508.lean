import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf508 : Pf := (.s [(0, 1, 18), (0, 1, 28)] 1 17716446786496723680588394737540822307787753244906585031924644086359854360904834 (.h [] 509) (.h [] 517))

theorem run508 : run d ents 508 (ents.getD 508 []) pf508 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
