import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf277 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 51422017416287688817342786954927344485512321636261930618322944 (.e [(0, 1, 22), (0, 1, 26), (0, 22, 2), (0, 26, 2), (0, 2, 19), (0, 2, 23), (0, 2, 26), (0, 19, 1), (0, 23, 1), (0, 26, 1)] 1) (.h [] 278))

theorem run277 : run d ents 277 (ents.getD 277 []) pf277 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
