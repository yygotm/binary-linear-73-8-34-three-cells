import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf480 : Pf := (.s [(0, 0, 21)] 0 241062052166564935942336 (.h [] 481) (.h [] 482))

theorem run480 : run d ents 480 (ents.getD 480 []) pf480 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
