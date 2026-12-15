import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf163 : Pf := (.s [(0, 0, 25)] 0 250955791548262698473378860882956310803996839486471945122764582979981760458393653256 (.h [] 164) (.h [] 227))

theorem run163 : run d ents 163 (ents.getD 163 []) pf163 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
