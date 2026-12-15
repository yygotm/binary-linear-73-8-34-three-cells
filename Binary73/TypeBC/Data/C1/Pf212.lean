import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf212 : Pf := (.s [] 0 21267647932558653966460912964485513216 (.h [] 213) (.h [] 214))

theorem run212 : run d ents 212 (ents.getD 212 []) pf212 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
