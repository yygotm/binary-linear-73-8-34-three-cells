import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf27 : Pf := (.s [(0, 1, 18), (0, 1, 24), (0, 18, 2), (0, 24, 2)] 1 250955791548262698473378860882956310803996839486471945122765208140181204389612367896 (.h [] 28) (.h [] 37))

theorem run27 : run d ents 27 (ents.getD 27 []) pf27 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
