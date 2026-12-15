import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf16 : Pf := (.s [(0, 4, 17), (0, 4, 18), (0, 4, 19), (0, 4, 20), (0, 4, 21), (0, 4, 22), (0, 4, 25), (0, 4, 26)] 4 67108992 (.h [] 17) (.h [] 18))

theorem run16 : run d ents 16 (ents.getD 16 []) pf16 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
