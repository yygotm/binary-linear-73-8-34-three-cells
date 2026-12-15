import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf458 : Pf := (.s [(0, 1, 17), (0, 1, 21)] 1 883423532389192164791648750371459257913741948437809479060803100646309888 (.h [] 459) (.h [] 460))

theorem run458 : run d ents 458 (ents.getD 458 []) pf458 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
