import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf73 : Pf := (.s [(0, 2, 18), (0, 2, 19)] 2 17716446786496723680588394737540822307787753244906585031924644086359854360904834 (.h [] 74) (.s [(0, 2, 17), (0, 2, 22), (0, 2, 23), (0, 2, 25), (0, 22, 0), (0, 23, 0), (0, 25, 0)] 2 122365403507170234999708083397185713280174120418266478020770465883587357483756158976 (.e [(0, 2, 15), (0, 2, 17), (0, 15, 0), (0, 17, 0)] 0) (.e [(0, 2, 21), (0, 2, 26), (0, 21, 0), (0, 26, 0)] 0)))

theorem run73 : run d ents 73 (ents.getD 73 []) pf73 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
