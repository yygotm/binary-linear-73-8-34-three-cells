import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf156 : Pf := (.s [(0, 2, 17), (0, 2, 21)] 2 883423532389192164791648750371459257913741948437809479060803100646309888 (.h [] 157) (.h [] 158))

theorem run156 : run d ents 156 (ents.getD 156 []) pf156 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
