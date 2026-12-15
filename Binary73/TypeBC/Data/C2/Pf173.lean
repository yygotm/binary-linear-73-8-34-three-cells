import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf173 : Pf := (.s [(0, 1, 18), (0, 1, 21), (0, 1, 22), (0, 21, 2), (0, 22, 2)] 1 1208925819614629174706176 (.h [] 174) (.s [(0, 1, 19), (0, 1, 20), (0, 1, 25), (0, 1, 26), (0, 19, 2), (0, 20, 2), (0, 25, 2), (0, 26, 2)] 1 19342813113834066795298816 (.e [(0, 1, 18), (0, 1, 25), (0, 18, 2), (0, 25, 2)] 2) (.e [(0, 1, 19), (0, 1, 20), (0, 1, 25), (0, 1, 26), (0, 19, 2), (0, 20, 2), (0, 25, 2), (0, 26, 2)] 2)))

theorem run173 : run d ents 173 (ents.getD 173 []) pf173 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
