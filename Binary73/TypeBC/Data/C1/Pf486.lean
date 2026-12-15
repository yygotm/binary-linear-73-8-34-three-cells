import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf486 : Pf := (.s [(0, 1, 23), (0, 23, 2)] 1 457091676494933992172030347123590855588664790826100445603183397041046107273599920949 (.h [] 487) (.h [] 504))

theorem run486 : run d ents 486 (ents.getD 486 []) pf486 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
