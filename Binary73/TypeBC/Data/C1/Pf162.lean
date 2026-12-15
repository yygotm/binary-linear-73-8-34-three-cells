import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf162 : Pf := (.s [(0, 0, 18), (0, 0, 24)] 0 250955791548262698473378860882956310803996839486471945122765208140181204389612367896 (.h [] 163) (.h [] 235))

theorem run162 : run d ents 162 (ents.getD 162 []) pf162 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
