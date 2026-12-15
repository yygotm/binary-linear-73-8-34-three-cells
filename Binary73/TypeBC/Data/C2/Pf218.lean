import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf218 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 51422017416287688817342786954927344485512321636261930618322944 (.e [(0, 1, 22), (0, 1, 24), (0, 22, 2), (0, 24, 2)] 2) (.h [] 219))

theorem run218 : run d ents 218 (ents.getD 218 []) pf218 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
