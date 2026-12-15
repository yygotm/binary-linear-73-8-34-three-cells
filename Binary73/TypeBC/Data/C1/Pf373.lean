import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf373 : Pf := (.s [(0, 1, 18), (0, 1, 28), (0, 18, 2), (0, 28, 2)] 1 980879435903425778115842363546481193850132372192944137283158240131440237749389922376 (.h [] 374) (.h [] 383))

theorem run373 : run d ents 373 (ents.getD 373 []) pf373 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
