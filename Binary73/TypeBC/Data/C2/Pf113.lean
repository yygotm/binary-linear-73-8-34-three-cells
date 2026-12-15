import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf113 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 3369993333393829974698752295380320749830562855735946247656806809732 (.h [] 114) (.h [] 124))

theorem run113 : run d ents 113 (ents.getD 113 []) pf113 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
