import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf140 : Pf := (.s [(0, 1, 16), (0, 16, 2), (0, 2, 18), (0, 2, 21), (0, 2, 25), (0, 18, 1)] 1 51422017416287688817342786954927344485512321636261930618322944 (.e [(0, 1, 22), (0, 1, 25), (0, 22, 2), (0, 25, 2)] 2) (.h [] 141))

theorem run140 : run d ents 140 (ents.getD 140 []) pf140 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
