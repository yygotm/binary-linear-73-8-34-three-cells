import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf464 : Pf := (.s [(0, 1, 18), (0, 1, 26)] 1 26328072917139296674485082107217240735509157779705439903954239488 (.e [(0, 1, 18), (0, 1, 19), (0, 1, 20), (0, 1, 25), (0, 1, 27), (0, 1, 28), (0, 18, 2), (0, 19, 2), (0, 20, 2), (0, 25, 2), (0, 27, 2), (0, 28, 2)] 2) (.h [] 465))

theorem run464 : run d ents 464 (ents.getD 464 []) pf464 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
