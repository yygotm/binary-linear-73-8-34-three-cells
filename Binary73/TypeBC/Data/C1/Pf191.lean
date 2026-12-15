import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf191 : Pf := (.s [] 0 21267647932558653966460912964485513216 (.h [] 192) (.h [] 194))

theorem run191 : run d ents 191 (ents.getD 191 []) pf191 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
