import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf148 : Pf := (.s [(0, 1, 17), (0, 1, 21)] 1 883423532389192164791648750371459257913741948437809479060803100646309888 (.h [] 149) (.h [] 150))

theorem run148 : run d ents 148 (ents.getD 148 []) pf148 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
