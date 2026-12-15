import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf411 : Pf := (.s [(0, 1, 26), (0, 1, 27), (0, 26, 2), (0, 27, 2)] 1 258515395745154106776406174286007041409548470422732488523149725076096851633560879905 (.h [] 412) (.h [] 421))

theorem run411 : run d ents 411 (ents.getD 411 []) pf411 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
