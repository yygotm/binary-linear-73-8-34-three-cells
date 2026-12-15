import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf31 : Pf := (.s [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 22, 2), (0, 24, 2), (0, 26, 2), (0, 27, 2), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 23), (0, 2, 25), (0, 23, 1), (0, 1, 19), (0, 1, 21)] 1 365375409332725729550921208179070755051422089216 (.e [(0, 1, 17), (0, 1, 23), (0, 17, 2), (0, 23, 2)] 2) (.h [] 32))

theorem run31 : run d ents 31 (ents.getD 31 []) pf31 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
