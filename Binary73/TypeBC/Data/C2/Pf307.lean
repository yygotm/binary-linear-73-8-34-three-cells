import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf307 : Pf := (.s [(0, 1, 18), (0, 18, 2)] 1 3369993333393829974698752295380320749830562855735946247656806809732 (.h [] 308) (.h [] 355))

theorem run307 : run d ents 307 (ents.getD 307 []) pf307 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
