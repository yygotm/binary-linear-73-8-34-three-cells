import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf160 : Pf := (.s [(0, 0, 21), (0, 0, 22), (0, 0, 25), (0, 0, 26)] 1 16981935851281522160678043003509108473037978616365846177293093175296 (.h [] 161) (.h [] 166))

theorem run160 : run d ents 160 (ents.getD 160 []) pf160 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
