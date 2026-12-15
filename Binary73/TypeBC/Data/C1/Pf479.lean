import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf479 : Pf := (.s [(0, 0, 17)] 0 1554111422628662733389099388448096646629451988267909072314334112526153231771818311872 (.h [] 480) (.h [] 485))

theorem run479 : run d ents 479 (ents.getD 479 []) pf479 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
