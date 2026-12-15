import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf306 : Pf := (.s [(0, 1, 25), (0, 25, 2)] 1 14245204565088417060357906978143980334407940123683036643776226811940177924 (.h [] 307) (.h [] 317))

theorem run306 : run d ents 306 (ents.getD 306 []) pf306 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
