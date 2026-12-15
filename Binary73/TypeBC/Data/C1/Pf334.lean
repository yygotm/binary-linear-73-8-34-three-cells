import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf334 : Pf := (.s [(0, 1, 25), (0, 25, 2)] 1 14245204565088417060357906978143980334407940123683036643776226811940177924 (.h [] 335) (.h [] 343))

theorem run334 : run d ents 334 (ents.getD 334 []) pf334 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
