import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf397 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 24, 2), (0, 25, 2), (0, 28, 2)] 2 5274219402380447448703464598667264 (.h [] 398) (.h [] 420))

theorem run397 : run d ents 397 (ents.getD 397 []) pf397 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
