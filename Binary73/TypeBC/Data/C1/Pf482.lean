import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf482 : Pf := (.s [(0, 0, 15), (0, 0, 25)] 0 91418318978156631301509436501759301840675358452187719043891704081934452125069213696 (.h [] 483) (.h [] 484))

theorem run482 : run d ents 482 (ents.getD 482 []) pf482 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
