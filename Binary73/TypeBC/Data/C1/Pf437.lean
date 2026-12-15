import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf437 : Pf := (.s [] 0 10633823966279326983230456482242756608 (.h [] 438) (.h [] 440))

theorem run437 : run d ents 437 (ents.getD 437 []) pf437 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
