import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf279 : Pf := (.s [(0, 1, 15), (0, 1, 16), (0, 1, 17), (0, 1, 19), (0, 1, 20), (0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 25), (0, 1, 26), (0, 1, 28)] 2 687878347601080935422290249469428126991593645275105156230750154746652826727467272099 (.h [] 280) (.h [] 283))

theorem run279 : run d ents 279 (ents.getD 279 []) pf279 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
