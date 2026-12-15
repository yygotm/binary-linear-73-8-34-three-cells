import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf180 : Pf := (.s [] 0 21267647932558653966460912964485513216 (.h [] 181) (.h [] 182))

theorem run180 : run d ents 180 (ents.getD 180 []) pf180 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
