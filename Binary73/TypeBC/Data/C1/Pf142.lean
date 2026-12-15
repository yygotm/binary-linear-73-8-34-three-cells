import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf142 : Pf := (.s [(0, 1, 21)] 1 145765044617061550169797731043423514780627115394394193722724864265364177922 (.h [] 143) (.h [] 151))

theorem run142 : run d ents 142 (ents.getD 142 []) pf142 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
