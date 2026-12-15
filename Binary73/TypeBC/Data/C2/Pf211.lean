import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf211 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 21, 2), (0, 24, 2)] 2 1237940039285389071025701888 (.h [] 212) (.h [] 216))

theorem run211 : run d ents 211 (ents.getD 211 []) pf211 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
