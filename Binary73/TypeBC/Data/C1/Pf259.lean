import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf259 : Pf := (.s [(0, 1, 25), (0, 25, 2)] 1 250955791548262698473378860882956310803996839486471945122764582979981760458393653256 (.h [] 260) (.h [] 270))

theorem run259 : run d ents 259 (ents.getD 259 []) pf259 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
