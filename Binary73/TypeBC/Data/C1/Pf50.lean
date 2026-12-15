import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf50 : Pf := (.s [(0, 1, 25)] 1 14245204565088417060357906978143980334407940123683036643776226811940177924 (.h [] 51) (.h [] 59))

theorem run50 : run d ents 50 (ents.getD 50 []) pf50 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
