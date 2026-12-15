import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf75 : Pf := (.s [(0, 2, 15), (0, 2, 17), (0, 2, 20), (0, 2, 21), (0, 2, 24), (0, 2, 26), (0, 2, 27)] 0 1768572501365081970536148346421596537357370685517708211744153593537167360 (.h [] 76) (.h [] 87))

theorem run75 : run d ents 75 (ents.getD 75 []) pf75 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
