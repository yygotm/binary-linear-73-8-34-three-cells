import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf188 : Pf := (.s [(0, 2, 18)] 2 1254778733831545671435657668526942558033207748655936630443831762196241001191838234716 (.h [] 189) (.h [] 190))

theorem run188 : run d ents 188 (ents.getD 188 []) pf188 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
