import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf29 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 3369993333393829974698752295380320749830562855735946247656806809732 (.h [] 30) (.h [] 59))

theorem run29 : run d ents 29 (ents.getD 29 []) pf29 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
