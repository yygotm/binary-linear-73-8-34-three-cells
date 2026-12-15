import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf7 : Pf := (.s [(0, 0, 17), (0, 0, 24), (0, 0, 25)] 1 16981935851281522160678043003509108473037978616365846177293093175296 (.h [] 8) (.h [] 11))

theorem run7 : run d ents 7 (ents.getD 7 []) pf7 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
