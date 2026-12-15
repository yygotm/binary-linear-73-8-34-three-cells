import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf178 : Pf := (.s [(0, 2, 15), (0, 2, 16), (0, 2, 25), (0, 2, 26), (0, 2, 27), (0, 2, 28), (0, 26, 0), (0, 26, 1)] 2 56980817839102894629061344398959122135436355674238711399421799991689084929 (.h [] 179) (.e [(0, 2, 17), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 23), (0, 2, 24), (0, 17, 0), (0, 19, 1), (0, 20, 1), (0, 21, 1), (0, 23, 0), (0, 24, 0), (0, 0, 25), (0, 1, 25)] 25))

theorem run178 : run d ents 178 (ents.getD 178 []) pf178 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
