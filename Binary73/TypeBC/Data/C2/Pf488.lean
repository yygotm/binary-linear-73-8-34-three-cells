import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf488 : Pf := (.s [(0, 1, 16)] 1 200867255532373784453676832579980473454036292775341904166945 (.h [] 489) (.s [(0, 1, 18), (0, 18, 2)] 1 93536818413705036785817181592721813172176481681408 (.e [(0, 1, 23), (0, 1, 26), (0, 23, 2), (0, 26, 2)] 2) (.e [(0, 1, 19), (0, 1, 26), (0, 26, 2), (0, 2, 22), (0, 22, 1), (0, 1, 17), (0, 1, 19), (0, 17, 2), (0, 19, 2)] 2)))

theorem run488 : run d ents 488 (ents.getD 488 []) pf488 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
