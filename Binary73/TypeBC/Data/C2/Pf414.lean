import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf414 : Pf := (.s [(0, 2, 16), (0, 2, 17), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 25)] 2 633825300261688653338028015616 (.h [] 415) (.h [] 417))

theorem run414 : run d ents 414 (ents.getD 414 []) pf414 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
