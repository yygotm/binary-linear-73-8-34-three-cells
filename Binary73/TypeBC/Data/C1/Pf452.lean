import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf452 : Pf := (.s [(0, 1, 17), (0, 17, 2)] 1 1042158013051835128015655878678086600927525514659225066610199074208969967797250 (.h [] 453) (.h [] 461))

theorem run452 : run d ents 452 (ents.getD 452 []) pf452 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
