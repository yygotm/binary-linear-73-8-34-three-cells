import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf387 : Pf := (.s [(0, 0, 17), (0, 0, 21)] 0 883423532389192164791648750371459257913741948437809479060803100646309888 (.h [] 388) (.h [] 390))

theorem run387 : run d ents 387 (ents.getD 387 []) pf387 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
