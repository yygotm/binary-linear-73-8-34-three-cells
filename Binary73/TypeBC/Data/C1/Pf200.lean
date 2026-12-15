import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf200 : Pf := (.s [] 0 21267647932558653966460912964485513216 (.h [] 201) (.h [] 203))

theorem run200 : run d ents 200 (ents.getD 200 []) pf200 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
