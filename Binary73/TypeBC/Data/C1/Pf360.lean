import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf360 : Pf := (.s [(0, 0, 17), (0, 0, 21)] 0 883423532389192164791648750371459257913741948437809479060803100646309888 (.h [] 361) (.h [] 363))

theorem run360 : run d ents 360 (ents.getD 360 []) pf360 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
