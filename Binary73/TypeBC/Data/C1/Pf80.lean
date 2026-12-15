import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf80 : Pf := (.s [(0, 0, 19)] 0 1725436586697640946864534972118579974785591982373462059099632011575296 (.h [] 81) (.h [] 84))

theorem run80 : run d ents 80 (ents.getD 80 []) pf80 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
