import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf141 : Pf := (.s [(0, 1, 27), (0, 27, 2)] 1 1554111422788672982571249355678252284651019483382944127832411342887439154042540969158 (.h [] 142) (.h [] 159))

theorem run141 : run d ents 141 (ents.getD 141 []) pf141 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
