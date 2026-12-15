import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf172 : Pf := (.s [] 0 21267647932558653966460912964485513216 (.h [] 173) (.h [] 174))

theorem run172 : run d ents 172 (ents.getD 172 []) pf172 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
