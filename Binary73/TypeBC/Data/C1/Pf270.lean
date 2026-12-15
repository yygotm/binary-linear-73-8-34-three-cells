import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf270 : Pf := (.s [(0, 1, 15), (0, 1, 17), (0, 1, 20), (0, 1, 21), (0, 1, 22), (0, 1, 25), (0, 25, 2)] 1 623389271479839979741200 (.s [(0, 1, 16), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 28), (0, 16, 2), (0, 17, 2), (0, 19, 2), (0, 21, 2), (0, 23, 2), (0, 28, 2)] 2 26329679855183555664755048883009949321559294270673856716655820800 (.e [(0, 2, 20), (0, 2, 24), (0, 20, 1), (0, 24, 1)] 1) (.e [(0, 2, 15), (0, 2, 19), (0, 2, 23), (0, 2, 27), (0, 15, 0), (0, 19, 0), (0, 23, 0), (0, 27, 0)] 0)) (.h [] 271))

theorem run270 : run d ents 270 (ents.getD 270 []) pf270 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
