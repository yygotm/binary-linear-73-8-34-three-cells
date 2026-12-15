import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf237 : Pf := (.s [(0, 1, 18), (0, 1, 24), (0, 18, 2), (0, 24, 2)] 1 15206747170841867844153627235520376535387623999841500874566208108560436261566808865 (.h [] 238) (.h [] 248))

theorem run237 : run d ents 237 (ents.getD 237 []) pf237 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
