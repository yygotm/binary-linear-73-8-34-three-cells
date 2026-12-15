import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf33 : Pf := (.s [] 1 21267647932558653966460912964485513216 (.h [] 34) (.h [] 35))

theorem run33 : run d ents 33 (ents.getD 33 []) pf33 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
