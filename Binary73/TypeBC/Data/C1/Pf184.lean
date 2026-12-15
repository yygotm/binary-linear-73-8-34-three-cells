import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf184 : Pf := (.s [(0, 1, 18), (0, 1, 24)] 1 250955791548262698473378860882956310803996839486471945122765208140181204389612367896 (.h [] 185) (.h [] 197))

theorem run184 : run d ents 184 (ents.getD 184 []) pf184 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
