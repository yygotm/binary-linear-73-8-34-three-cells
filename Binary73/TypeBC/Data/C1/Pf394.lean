import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf394 : Pf := (.s [(0, 0, 22), (0, 0, 26)] 0 6130028931515950022326770626515883655531585478575783936 (.h [] 395) (.h [] 396))

theorem run394 : run d ents 394 (ents.getD 394 []) pf394 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
