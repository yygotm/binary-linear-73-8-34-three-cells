import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf377 : Pf := (.s [(0, 2, 15), (0, 2, 16), (0, 2, 21), (0, 2, 22), (0, 2, 23), (0, 2, 24), (0, 22, 0), (0, 22, 1)] 2 6582018229284824168976688653447430365373278585746282276848664576 (.h [] 378) (.e [(0, 2, 17), (0, 2, 19), (0, 2, 20), (0, 2, 27), (0, 2, 28), (0, 17, 1), (0, 19, 0), (0, 20, 0), (0, 27, 1), (0, 28, 1), (0, 1, 21), (0, 0, 21)] 21))

theorem run377 : run d ents 377 (ents.getD 377 []) pf377 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
