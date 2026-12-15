import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf239 : Pf := (.s [(0, 1, 20)] 1 365375409332725732086222408635529558062008369280 (.h [] 240) (.h [] 241))

theorem run239 : run d ents 239 (ents.getD 239 []) pf239 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
