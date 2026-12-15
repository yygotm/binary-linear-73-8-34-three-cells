import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf407 : Pf := (.s [(0, 0, 25)] 0 14245204565088417060357906978143980334407940123683036643776226811940177924 (.h [] 408) (.h [] 479))

theorem run407 : run d ents 407 (ents.getD 407 []) pf407 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
