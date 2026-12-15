import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf220 : Pf := (.s [] 0 21267647932558653966460912964485513216 (.h [] 221) (.h [] 222))

theorem run220 : run d ents 220 (ents.getD 220 []) pf220 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
