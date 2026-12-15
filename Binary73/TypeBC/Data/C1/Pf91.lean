import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf91 : Pf := (.s [(0, 0, 23)] 0 226156424291633194187428327865526514455097112313654383887706109940722565120 (.h [] 92) (.h [] 95))

theorem run91 : run d ents 91 (ents.getD 91 []) pf91 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
