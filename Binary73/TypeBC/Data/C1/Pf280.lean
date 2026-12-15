import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf280 : Pf := (.s [(0, 2, 18)] 2 17716620410450592707089410838872199357986162932036303800142959795292729157175203 (.h [] 281) (.h [] 282))

theorem run280 : run d ents 280 (ents.getD 280 []) pf280 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
